//! The Lean side of an inductively defined relation: the `inductive` the declaration is, one
//! constructor per clause, and one theorem per clause — Lean's kernel checks the recursor the
//! elimination cites, at the tuple's arity, which pinning `inductive.autoPromoteIndices` keeps.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Name, Param, Relation, SortName, Term};
use kernel::env::{Env, Recorded};
use kernel::sort::{Scope, Sort, Sorts};

use super::{DATATYPES, Signatures};
use crate::translate::{self, Collected, Ctx};

/// One clause as the constructor's telescope, its fields, its goal, and its introduction's statement.
struct Clause {
    name: String,
    /// The clause's variables, at the sorts its columns or binders give them.
    binders: Vec<(String, String)>,
    fields: Vec<String>,
    goal: String,
    stated: String,
    /// The premises, which the introduction theorem `intro`s.
    premises: Vec<String>,
}

/// One relation as Lean's `inductive … : … → Prop`, and one theorem per clause.
pub(super) fn relation_text(
    env: &mut Env,
    sorts: &mut Sorts,
    relation: &Relation,
    named: &BTreeMap<Name, String>,
    signatures: &mut Signatures,
) -> Result<String, String> {
    env.declare_relation(relation, sorts)?;
    // The relation parameters stay open while the clauses are translated, so `R(a, c)` is a statement.
    env.open_parameters(&relation.params);
    let emitted = clauses_text(env, sorts, relation, named, signatures);
    env.close_parameters();
    emitted
}

fn clauses_text(
    env: &Env,
    sorts: &mut Sorts,
    relation: &Relation,
    named: &BTreeMap<Name, String>,
    signatures: &mut Signatures,
) -> Result<String, String> {
    let name = relation.name.as_str().to_owned();
    let written_columns: Vec<(Name, SortName)> = relation
        .columns()
        .into_iter()
        .map(|(column, sort)| {
            let sort = sort.ok_or_else(|| format!("{name}'s column has no sort"))?;
            Ok((column.clone(), sort.clone()))
        })
        .collect::<Result<_, String>>()?;
    let columns: Vec<(Name, Sort)> = written_columns
        .iter()
        .map(|(column, sort)| Ok((column.clone(), translate::sort_name(sort)?)))
        .collect::<Result<_, String>>()?;
    let mut collected = Collected::default();
    let mut clauses = Vec::new();
    for (index, clause) in relation.clauses.iter().enumerate() {
        let Some((parameters, given, prove)) = env.relations().clause_fact(&name, index) else {
            return Err(format!("{name} declares no clause {}", clause.name));
        };
        let mut scope = Scope::default();
        let mut binders = Vec::new();
        for param in &parameters {
            let Param::Value {
                name: var,
                sort: Some(sort),
            } = param
            else {
                continue;
            };
            let sort = translate::sort_name(sort)?;
            scope.bind(var.clone(), sort.clone());
            let recorded = Recorded::default();
            let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
            ctx.qualify(named);
            binders.push((var.clone(), ctx.sort(&sort)?));
        }
        let mut fields = Vec::new();
        for premise in &given {
            fields.push(render(env, sorts, &mut collected, named, &scope, premise)?);
        }
        let goal = render(env, sorts, &mut collected, named, &scope, &prove)?;
        let mut stated = goal.clone();
        for field in fields.iter().rev() {
            stated = format!("{} → {stated}", premise_text(field));
        }
        let assumed: Vec<String> = (0..fields.len()).map(|at| format!("h{at}")).collect();
        clauses.push(Clause {
            name: clause.name.clone(),
            binders,
            fields,
            goal,
            stated,
            premises: assumed,
        });
    }
    // Every clause is translated first: a parameter's sorts are the ones the clauses apply it at.
    for (index, clause) in relation.clauses.iter().enumerate() {
        let Some((parameters, _, _)) = env.relations().clause_fact(&name, index) else {
            return Err(format!("{name} declares no clause {}", clause.name));
        };
        let mut rec_scope = Scope::default();
        kernel::env::bind_params(&mut rec_scope, &parameters, env, sorts);
        signatures.record(
            &format!("{name}_{}", clause.name),
            &parameters,
            &rec_scope,
            &collected,
            sorts,
        );
    }
    // The relation parameters' types: the sorts each is applied at, which the clause walk recorded.
    let mut parameters: Vec<String> = Vec::new();
    for (predicate, arity) in relation.predicates() {
        let held = collected
            .parameter_sorts(predicate)
            .map(<[Option<Sort>]>::to_vec);
        let mut types = Vec::new();
        for position in 0..arity {
            let recorded = Recorded::default();
            let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
            ctx.qualify(named);
            match held
                .as_ref()
                .and_then(|held| held.get(position).cloned().flatten())
            {
                Some(sort) => types.push(ctx.sort(&sort)?),
                None => types.push(ctx.fresh_sort()?),
            }
        }
        parameters.push(format!(
            "({predicate} : {})",
            if arity == 0 {
                "Prop".to_owned()
            } else {
                format!("{} → Prop", types.join(" → "))
            }
        ));
    }
    let types: Vec<String> = collected
        .types()
        .iter()
        .map(|index| format!("{{α{index} : Type}}"))
        .collect();
    let mut codomain = String::new();
    for (position, (column, sort)) in columns.iter().enumerate() {
        let recorded = Recorded::default();
        let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
        ctx.qualify(named);
        let text = ctx.sort(sort)?;
        let dependent = written_columns[position + 1..].iter().any(|(_, sort)| {
            let mut variables = BTreeSet::new();
            index_variables_in_sort(sort, &mut variables);
            variables.contains(column)
        });
        if dependent {
            codomain.push_str(&format!("({column} : {text}) → "));
        } else {
            codomain.push_str(&format!("{text} → "));
        }
    }
    codomain.push_str("Prop");
    let mut text = format!(
        "namespace {DATATYPES}\n\nset_option inductive.autoPromoteIndices false in\ninductive {name}"
    );
    for held in &types {
        text.push_str(&format!(" {held}"));
    }
    for parameter in &parameters {
        text.push_str(&format!(" {parameter}"));
    }
    text.push_str(&format!(" : {codomain} where\n"));
    for clause in &clauses {
        text.push_str(&format!("  | {} : ", clause.name));
        if !clause.binders.is_empty() {
            let written: Vec<String> = clause
                .binders
                .iter()
                .map(|(var, sort)| format!("({var} : {sort})"))
                .collect();
            text.push_str(&format!("∀ {}, ", written.join(" ")));
        }
        for field in &clause.fields {
            text.push_str(&format!("{} → ", premise_text(field)));
        }
        text.push_str(&format!("{}\n", clause.goal));
    }
    text.push('\n');
    // One theorem per clause: its constructor applied, which is the introduction a proof cites.
    for clause in &clauses {
        let fact = format!("{name}_{}", clause.name);
        let mut bound = parameters.clone();
        for (var, sort) in &clause.binders {
            bound.push(format!("({var} : {sort})"));
        }
        let mut applied: Vec<String> = clause.binders.iter().map(|(var, _)| var.clone()).collect();
        applied.extend(clause.premises.iter().cloned());
        let mut proof = String::from(" := by\n");
        if !clause.premises.is_empty() {
            proof.push_str(&format!("  intro {}\n", clause.premises.join(" ")));
        }
        proof.push_str(&format!(
            "  exact {name}.{}{}\n",
            clause.name,
            if applied.is_empty() {
                String::new()
            } else {
                format!(" {}", applied.join(" "))
            }
        ));
        text.push_str(&format!(
            "theorem {fact}{} : {}{proof}\n",
            if bound.is_empty() {
                String::new()
            } else {
                format!(" {}", bound.join(" "))
            },
            clause.stated
        ));
    }
    text.push_str(&format!("end {DATATYPES}\n"));
    Ok(text)
}

/// The value index variables a written sort mentions, so a relation's codomain binds the column an
/// indexed column's index names.
fn index_variables_in_sort(sort: &SortName, into: &mut BTreeSet<Name>) {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => index_variables_in_sort(inner, into),
        SortName::Product(left, right) => {
            index_variables_in_sort(left, into);
            index_variables_in_sort(right, into);
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                index_variables_in_sort(argument, into);
            }
        }
        SortName::Indexed(_, arguments, terms) => {
            for argument in arguments {
                index_variables_in_sort(argument, into);
            }
            for term in terms {
                index_variables_in_term(term, into);
            }
        }
        _ => {}
    }
}

fn index_variables_in_term(term: &Term, into: &mut BTreeSet<Name>) {
    match term {
        Term::Var(name) => {
            into.insert(name.clone());
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            index_variables_in_term(a, into);
            index_variables_in_term(b, into);
        }
        Term::Call(_, arguments) | Term::Apply(_, arguments) => {
            for argument in arguments {
                index_variables_in_term(argument, into);
            }
        }
        _ => {}
    }
}

/// A premise field as Lean reads it in an arrow telescope: a quantifier or an implication is one
/// premise, so it stands in parentheses before the arrow.
fn premise_text(field: &str) -> String {
    if field.contains('→') || field.starts_with('∃') || field.starts_with('∀') {
        format!("({field})")
    } else {
        field.to_owned()
    }
}

/// One statement as Lean reads it: elaborated first, so every term's sort is the one the emission
/// writes it at, then translated.
fn render(
    env: &Env,
    sorts: &mut Sorts,
    collected: &mut Collected,
    named: &BTreeMap<Name, String>,
    scope: &Scope,
    formula: &ast::Formula,
) -> Result<String, String> {
    let mut recorded = Recorded::default();
    translate::elaborate(env, sorts, &mut recorded, formula, scope)?;
    let mut ctx = Ctx::new(env, sorts, &recorded, collected);
    ctx.qualify(named);
    ctx.formula(formula)
}

/// One relation prepared for emission beside its mutual peers: its clauses, columns and codomain.
struct PreparedRelation {
    name: String,
    clauses: Vec<Clause>,
    parameters: Vec<String>,
    parameter_types: Vec<(String, String)>,
    codomain: String,
}

/// Prepare one relation against the shared collected sorts of its block.
fn prepare_relation(
    env: &Env,
    sorts: &mut Sorts,
    relation: &Relation,
    named: &BTreeMap<Name, String>,
    collected: &mut Collected,
    signatures: &mut Signatures,
) -> Result<PreparedRelation, String> {
    let name = relation.name.as_str().to_owned();
    let written_columns: Vec<(Name, SortName)> = relation
        .columns()
        .into_iter()
        .map(|(column, sort)| {
            let sort = sort.ok_or_else(|| format!("{name}'s column has no sort"))?;
            Ok((column.clone(), sort.clone()))
        })
        .collect::<Result<_, String>>()?;
    let columns: Vec<(Name, Sort)> = written_columns
        .iter()
        .map(|(column, sort)| Ok((column.clone(), translate::sort_name(sort)?)))
        .collect::<Result<_, String>>()?;
    let mut clauses = Vec::new();
    for (index, clause) in relation.clauses.iter().enumerate() {
        let Some((parameters, given, prove)) = env.relations().clause_fact(&name, index) else {
            return Err(format!("{name} declares no clause {}", clause.name));
        };
        let mut scope = Scope::default();
        let mut binders = Vec::new();
        for param in &parameters {
            let Param::Value {
                name: var,
                sort: Some(sort),
            } = param
            else {
                continue;
            };
            let sort = translate::sort_name(sort)?;
            scope.bind(var.clone(), sort.clone());
            let recorded = Recorded::default();
            let mut ctx = Ctx::new(env, sorts, &recorded, collected);
            ctx.qualify(named);
            binders.push((var.clone(), ctx.sort(&sort)?));
        }
        let mut fields = Vec::new();
        for premise in &given {
            fields.push(render(env, sorts, collected, named, &scope, premise)?);
        }
        let goal = render(env, sorts, collected, named, &scope, &prove)?;
        let mut stated = goal.clone();
        for field in fields.iter().rev() {
            stated = format!("{} → {stated}", premise_text(field));
        }
        let assumed: Vec<String> = (0..fields.len()).map(|at| format!("h{at}")).collect();
        clauses.push(Clause {
            name: clause.name.clone(),
            binders,
            fields,
            goal,
            stated,
            premises: assumed,
        });
    }
    for (index, clause) in relation.clauses.iter().enumerate() {
        let Some((parameters, _, _)) = env.relations().clause_fact(&name, index) else {
            return Err(format!("{name} declares no clause {}", clause.name));
        };
        let mut rec_scope = Scope::default();
        kernel::env::bind_params(&mut rec_scope, &parameters, env, sorts);
        signatures.record(
            &format!("{name}_{}", clause.name),
            &parameters,
            &rec_scope,
            collected,
            sorts,
        );
    }
    let mut parameters: Vec<String> = Vec::new();
    let mut parameter_types: Vec<(String, String)> = Vec::new();
    for (predicate, arity) in relation.predicates() {
        let held = collected
            .parameter_sorts(predicate)
            .map(<[Option<Sort>]>::to_vec);
        let mut types = Vec::new();
        for position in 0..arity {
            let recorded = Recorded::default();
            let mut ctx = Ctx::new(env, sorts, &recorded, collected);
            ctx.qualify(named);
            match held
                .as_ref()
                .and_then(|held| held.get(position).cloned().flatten())
            {
                Some(sort) => types.push(ctx.sort(&sort)?),
                None => types.push(ctx.fresh_sort()?),
            }
        }
        let held_type = if arity == 0 {
            "Prop".to_owned()
        } else {
            format!("{} → Prop", types.join(" → "))
        };
        parameters.push(format!("({predicate} : {held_type})"));
        parameter_types.push((predicate.to_string(), held_type));
    }
    let mut codomain = String::new();
    for (position, (column, sort)) in columns.iter().enumerate() {
        let recorded = Recorded::default();
        let mut ctx = Ctx::new(env, sorts, &recorded, collected);
        ctx.qualify(named);
        let text = ctx.sort(sort)?;
        let dependent = written_columns[position + 1..].iter().any(|(_, sort)| {
            let mut variables = BTreeSet::new();
            index_variables_in_sort(sort, &mut variables);
            variables.contains(column)
        });
        if dependent {
            codomain.push_str(&format!("({column} : {text}) → "));
        } else {
            codomain.push_str(&format!("{text} → "));
        }
    }
    codomain.push_str("Prop");
    let _ = (columns, written_columns);
    Ok(PreparedRelation {
        name,
        clauses,
        parameters,
        parameter_types,
        codomain,
    })
}

/// A mutual block of relations as Lean's `mutual inductive` block and one theorem per clause.
pub(super) fn mutual_relation_text(
    env: &mut Env,
    sorts: &mut Sorts,
    relations: &[Relation],
    named: &BTreeMap<Name, String>,
    signatures: &mut Signatures,
) -> Result<String, String> {
    env.declare_relation_group(relations, sorts)?;
    let block_signatures: Vec<Vec<(Name, usize)>> = relations
        .iter()
        .map(|relation| {
            relation
                .predicates()
                .map(|(name, arity)| (name.clone(), arity))
                .collect()
        })
        .collect();
    let indexed_predicates = block_signatures.windows(2).any(|pair| pair[0] != pair[1]);
    let mut parameters = Vec::new();
    for relation in relations {
        parameters.extend(
            relation
                .params
                .iter()
                .filter(|param| matches!(param, ast::Param::Predicate { .. }))
                .cloned(),
        );
    }
    env.open_parameters(&parameters);
    let emitted = (|| -> Result<String, String> {
        let mut collected = Collected::default();
        let mut prepared = Vec::with_capacity(relations.len());
        for relation in relations {
            prepared.push(prepare_relation(
                env,
                sorts,
                relation,
                named,
                &mut collected,
                signatures,
            )?);
        }
        let types: Vec<String> = collected
            .types()
            .iter()
            .map(|index| format!("{{α{index} : Type}}"))
            .collect();
        let mut text = format!(
            "namespace {DATATYPES}\n\nset_option inductive.autoPromoteIndices false in\nmutual\n"
        );
        for relation in &prepared {
            text.push_str(&format!("inductive {}", relation.name));
            for held in &types {
                text.push_str(&format!(" {held}"));
            }
            if !indexed_predicates {
                for parameter in &relation.parameters {
                    text.push_str(&format!(" {parameter}"));
                }
            }
            let mut codomain = String::new();
            if indexed_predicates {
                for (name, held_type) in &relation.parameter_types {
                    codomain.push_str(&format!("({name} : {held_type}) → "));
                }
            }
            codomain.push_str(&relation.codomain);
            text.push_str(&format!(" : {codomain} where\n"));
            for clause in &relation.clauses {
                text.push_str(&format!("  | {} : ", clause.name));
                let mut written: Vec<String> = Vec::new();
                if indexed_predicates {
                    for (name, held_type) in &relation.parameter_types {
                        written.push(format!("{{{name} : {held_type}}}"));
                    }
                }
                for (var, sort) in &clause.binders {
                    written.push(format!("({var} : {sort})"));
                }
                if !written.is_empty() {
                    text.push_str(&format!("∀ {}, ", written.join(" ")));
                }
                for field in &clause.fields {
                    text.push_str(&format!("{} → ", premise_text(field)));
                }
                text.push_str(&format!("{}\n", clause.goal));
            }
            text.push('\n');
        }
        text.push_str("end\n\n");
        for relation in &prepared {
            for clause in &relation.clauses {
                let fact = format!("{}_{}", relation.name, clause.name);
                let mut bound = relation.parameters.clone();
                for (var, sort) in &clause.binders {
                    bound.push(format!("({var} : {sort})"));
                }
                let mut applied: Vec<String> =
                    clause.binders.iter().map(|(var, _)| var.clone()).collect();
                applied.extend(clause.premises.iter().cloned());
                let mut proof = String::from(" := by\n");
                if !clause.premises.is_empty() {
                    proof.push_str(&format!("  intro {}\n", clause.premises.join(" ")));
                }
                proof.push_str(&format!(
                    "  exact {}.{}{}\n",
                    relation.name,
                    clause.name,
                    if applied.is_empty() {
                        String::new()
                    } else {
                        format!(" {}", applied.join(" "))
                    }
                ));
                text.push_str(&format!(
                    "theorem {fact}{} : {}{proof}\n",
                    if bound.is_empty() {
                        String::new()
                    } else {
                        format!(" {}", bound.join(" "))
                    },
                    clause.stated
                ));
            }
        }
        text.push_str(&format!("end {DATATYPES}\n"));
        Ok(text)
    })();
    env.close_parameters();
    emitted
}
