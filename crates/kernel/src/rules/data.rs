//! The three rules a declared inductive sort is decided by: each reads the declaration a `data` line
//! wrote, and each reads the citation as the line wrote it. `docs/shape.md` §2.4 state what they
//! trust.

use ast::decl::Nest;
use ast::{Atom, Bind, Data, FBind, Formula, Name, SortName, Term};

use super::{Facts, same};
use crate::datatype::{Datatypes, at, constructor_term, field_set};
use crate::sort::normalize_index;
use crate::subst::{Fresh, Holes, at_site, free_vars, predicate_holes, substitute};

/// A written term as a constructor application: the declaration it constructs, the clause that writes
/// it, and the fields it carries. A constructor of no fields is the name alone, which the surface
/// writes as a bare variable.
fn application<'a>(
    facts: &'a Facts<'_>,
    term: &'a Term,
) -> Result<(&'a Data, usize, Vec<Term>), String> {
    let Some((data, index, fields)) = facts.application(term) else {
        return Err(match term {
            Term::Call(name, _) | Term::Var(name) => format!(
                "{name} is no declared constructor, so `{term}` is no constructor application"
            ),
            other => format!(
                "`{other}` is no constructor application, and a declared sort's constructors are \
                 the only terms an equality decides of itself"
            ),
        });
    };
    Ok((data, index, fields))
}

/// The written premise's two sides as constructor applications.
struct Pairing<'a> {
    data: &'a Data,
    before: usize,
    before_fields: Vec<Term>,
    after: usize,
    after_fields: Vec<Term>,
}

/// The premise as a pairing, or the refusal naming what the rule reads.
fn equation<'a>(facts: &'a Facts<'_>, premise: &'a Formula) -> Result<Pairing<'a>, String> {
    let Formula::Atom(Atom::Eq(left, right)) = premise else {
        return Err(format!(
            "the premise is an equality of two constructor applications, and this line cites \
             `{premise}`"
        ));
    };
    let (data, before, before_fields) = application(facts, left)?;
    let (other, after, after_fields) = application(facts, right)?;
    if data.name != other.name {
        return Err(format!(
            "{left} constructs {} and {right} constructs {}, and two declared sorts hold no common \
             term",
            data.name, other.name
        ));
    }
    Ok(Pairing {
        data,
        before,
        before_fields,
        after,
        after_fields,
    })
}

/// A clause's fields, refusing an application that does not carry them all: `Tree_node(a, b)` is no
/// term of the sort, since the declaration writes three fields for that constructor.
fn fields_of<'a>(
    data: &Data,
    index: usize,
    fields: &'a [Term],
    name: &str,
) -> Result<&'a [Term], String> {
    let declared = &data.constructors[index];
    if fields.len() != declared.fields.len() {
        return Err(format!(
            "{name} carries {} field(s), and this application supplies {}",
            declared.fields.len(),
            fields.len()
        ));
    }
    Ok(fields)
}
/// `c(t…) = c(u…)` yields `t₀ = u₀ && … && tₙ = uₙ`. A constructor is its fields, so two
/// applications of one constructor are one term exactly where every field is: the conclusion is what
/// the premise states, and the rule assumes no lemma about the sort.
pub fn data_inj(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premise = facts.written_reference(0)?;
    if let Formula::Atom(Atom::Eq(left, right)) = premise
        && let (Term::Pair(a, b), Term::Pair(c, d)) = (left, right)
    {
        let fields = Formula::And(
            Formula::Atom(Atom::Eq((**a).clone(), (**c).clone())).boxed(),
            Formula::Atom(Atom::Eq((**b).clone(), (**d).clone())).boxed(),
        );
        return same(facts, &fields, statement, "the constructor's fields");
    }
    let pairing = equation(facts, premise)?;
    let Pairing {
        data,
        before,
        before_fields,
        after,
        after_fields,
    } = pairing;
    let (before_name, after_name) = (
        data.term_name(&data.constructors[before]),
        data.term_name(&data.constructors[after]),
    );
    if before != after {
        return Err(format!(
            "{before_name} and {after_name} are two constructors of {}, and `data_disjoint` is the \
             rule that reads two",
            data.name
        ));
    }
    let before_fields = fields_of(data, before, &before_fields, &before_name)?;
    let after_fields = fields_of(data, after, &after_fields, &after_name)?;
    let mut halves = before_fields
        .iter()
        .zip(after_fields)
        .map(|(left, right)| Formula::Atom(Atom::Eq(left.clone(), right.clone())));
    let Some(first) = halves.next() else {
        return Err(format!(
            "{before_name} carries no field, so two applications of it are one term and this \
             equality concludes nothing"
        ));
    };
    let fields = halves.fold(first, |held, half| Formula::And(held.boxed(), half.boxed()));
    same(facts, &fields, statement, "the constructor's fields")
}

/// `c(t…) = d(u…)` for two constructors yields `false`. Two constructors are two terms, so an
/// equality of them states nothing that holds, and the rule reads the declaration rather than an
/// address arithmetic.
pub fn data_disjoint(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premise = facts.written_reference(0)?;
    let pairing = equation(facts, premise)?;
    let Pairing {
        data,
        before,
        before_fields,
        after,
        after_fields,
    } = pairing;
    let (before_name, after_name) = (
        data.term_name(&data.constructors[before]),
        data.term_name(&data.constructors[after]),
    );
    if before == after {
        return Err(format!(
            "{before_name} and {after_name} are one constructor of {}, and `data_inj` is the rule \
             that reads one",
            data.name
        ));
    }
    fields_of(data, before, &before_fields, &before_name)?;
    fields_of(data, after, &after_fields, &after_name)?;
    same(facts, &Formula::falsum(), statement, "false")
}

/// One clause's given: a binder per field in the declaration's order, a premise per recursive field —
/// or, for a field carrying the declared sort under `Seq` steps, the container's own induction — then
/// `P` at the constructor applied to them.
fn given(
    data: &Data,
    index: usize,
    names: &[Name],
    body: &Formula,
    holes: &Holes,
    fresh: &mut Fresh,
    datatypes: &Datatypes,
) -> Result<Formula, String> {
    let constructor = &data.constructors[index];
    let applied: Vec<Term> = names.iter().cloned().map(Term::Var).collect();
    let mut stated = at_site("P", body, holes, &[constructor_term(data, index, applied)])?;
    for (position, field) in constructor.fields.iter().enumerate().rev() {
        if field.recurs(data) {
            let assumed = at_site("P", body, holes, &[Term::Var(names[position].clone())])?;
            stated = Formula::Imply(assumed.boxed(), stated.boxed());
        } else if let Some(nesting) = field
            .recursion_with(data, datatypes.all())
            .filter(|nesting| nesting.has_container())
        {
            let assumed = entries(
                &nesting.root,
                &names[position],
                body,
                holes,
                fresh,
                datatypes,
                &std::collections::BTreeMap::new(),
            )?;
            stated = Formula::Imply(assumed.boxed(), stated.boxed());
        }
    }
    for (field, name) in constructor.fields.iter().zip(names).rev() {
        stated = Formula::All(Bind {
            var: name.clone(),
            set: field_set(field),
            body: stated.boxed(),
        });
    }
    Ok(stated)
}

/// Every local index variable a constructor's constraint mentions: the declaration's variables
/// (`k` in `at n = k + 1`), which the given binds over the index sort. A declared-sort index's
/// constructor terms are constructors, not local variables.
fn constraint_vars(
    term: &Term,
    index_sort: Option<&Data>,
    into: &mut std::collections::BTreeSet<Name>,
) {
    match term {
        Term::Var(name) => {
            let constructor = index_sort.is_some_and(|sort| {
                sort.constructors
                    .iter()
                    .any(|constructor| sort.term_name(constructor) == *name)
            });
            if !constructor {
                into.insert(name.clone());
            }
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            constraint_vars(a, index_sort, into);
            constraint_vars(b, index_sort, into);
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for argument in args {
                constraint_vars(argument, index_sort, into);
            }
        }
        _ => {}
    }
}

/// An index term with the declaration's local index variables renamed to the names the given binds.
fn rename_index(term: &Term, names: &std::collections::BTreeMap<Name, Name>) -> Term {
    match term {
        Term::Var(name) => names
            .get(name)
            .map(|held| Term::Var(held.clone()))
            .unwrap_or_else(|| term.clone()),
        Term::Add(a, b) => Term::Add(
            rename_index(a, names).boxed(),
            rename_index(b, names).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            rename_index(a, names).boxed(),
            rename_index(b, names).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            rename_index(a, names).boxed(),
            rename_index(b, names).boxed(),
        ),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter().map(|arg| rename_index(arg, names)).collect(),
        ),
        Term::Seq(sort) => Term::Seq(Box::new(rename_sort(sort, names))),
        other => other.clone(),
    }
}

/// A sort with its indexed terms renamed, so a field's binder set `Seq(Tree(A, k))` renames k.
fn rename_sort(sort: &SortName, names: &std::collections::BTreeMap<Name, Name>) -> SortName {
    match sort {
        SortName::Seq(inner) => SortName::Seq(Box::new(rename_sort(inner, names))),
        SortName::Set(inner) => SortName::Set(Box::new(rename_sort(inner, names))),
        SortName::Product(left, right) => SortName::Product(
            Box::new(rename_sort(left, names)),
            Box::new(rename_sort(right, names)),
        ),
        SortName::Applied(name, arguments) => SortName::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|arg| rename_sort(arg, names))
                .collect(),
        ),
        SortName::Indexed(name, arguments, terms) => SortName::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|arg| rename_sort(arg, names))
                .collect(),
            terms.iter().map(|term| rename_index(term, names)).collect(),
        ),
        other => other.clone(),
    }
}

/// One clause's given at a fibre: index variables bind over their sorts, the motive sits at the
/// constraint tuple and recursive field tuple, and an implicit index field is not bound twice.
#[allow(clippy::too_many_arguments)]
fn fibre_given(
    data: &Data,
    index: usize,
    names: &[Name],
    body: &Formula,
    holes: &Holes,
    index_vars: &[Name],
    fresh: &mut Fresh,
    datatypes: &Datatypes,
) -> Result<Formula, String> {
    let constructor = &data.constructors[index];
    if constructor.constraints.len() != data.indices.len() {
        return Err(format!(
            "{} writes {} index constraint(s), and {} declares {} index component(s)",
            constructor.name,
            constructor.constraints.len(),
            data.name,
            data.indices.len()
        ));
    }
    let mut renamed = std::collections::BTreeMap::new();
    for (position, field) in constructor.fields.iter().enumerate() {
        if let Some(variable) = &field.index_var {
            renamed.insert(variable.clone(), names[position].clone());
        }
        if let Some(name) = &field.name {
            renamed.insert(name.clone(), names[position].clone());
        }
    }
    let mut extra: Vec<(Name, SortName)> = Vec::new();
    for (position, constraint) in constructor.constraints.iter().enumerate() {
        let index_sort = &data.indices[position].sort;
        let index_data = data.index_data(&data.indices[position], datatypes.all());
        let _ = datatypes;
        let mut local = std::collections::BTreeSet::new();
        constraint_vars(&constraint.value, index_data, &mut local);
        for variable in local {
            if renamed.contains_key(&variable) {
                continue;
            }
            let name = fresh.next("i");
            renamed.insert(variable, name.clone());
            extra.push((name, index_sort.clone()));
        }
    }
    let renamed_component = |term: &Term| normalize_index(&rename_index(term, &renamed));
    let result_index: Vec<Term> = constructor
        .constraints
        .iter()
        .map(|constraint| renamed_component(&constraint.value))
        .collect();
    let conclusion_body = substitute_tuple(body, index_vars, &result_index);
    let applied: Vec<Term> = names.iter().cloned().map(Term::Var).collect();
    let mut stated = at_site(
        "P",
        &conclusion_body,
        holes,
        &[constructor_term(data, index, applied)],
    )?;
    for (position, field) in constructor.fields.iter().enumerate().rev() {
        if field.recurs(data) {
            let tail_index: Vec<Term> = match &field.sort {
                SortName::Indexed(_, _, terms) if terms.len() > data.value_params.len() => terms
                    [data.value_params.len()..]
                    .iter()
                    .map(renamed_component)
                    .collect(),
                _ => {
                    return Err(format!(
                        "{}'s recursive field writes no index to induct at",
                        constructor.name
                    ));
                }
            };
            let assumed_body = substitute_tuple(body, index_vars, &tail_index);
            let assumed = at_site(
                "P",
                &assumed_body,
                holes,
                &[Term::Var(names[position].clone())],
            )?;
            stated = Formula::Imply(assumed.boxed(), stated.boxed());
        } else if let Some(nesting) = field
            .recursion_with(data, datatypes.all())
            .filter(|nesting| nesting.has_container())
        {
            let field_index: Vec<Term> = if nesting.terms.len() > data.value_params.len() {
                nesting.terms[data.value_params.len()..]
                    .iter()
                    .map(renamed_component)
                    .collect()
            } else {
                Vec::new()
            };
            let entry_body = if field_index.is_empty() {
                body.clone()
            } else {
                substitute_tuple(body, index_vars, &field_index)
            };
            let assumed = entries(
                &nesting.root,
                &names[position],
                &entry_body,
                holes,
                fresh,
                datatypes,
                &renamed,
            )?;
            stated = Formula::Imply(assumed.boxed(), stated.boxed());
        }
    }
    for (field, name) in constructor.fields.iter().zip(names).rev() {
        let set = rename_index(&field_set(field), &renamed);
        stated = Formula::All(Bind {
            var: name.clone(),
            set,
            body: stated.boxed(),
        });
    }
    for (name, sort) in extra.iter().rev() {
        let index_set = match sort {
            SortName::Int => Term::Ints,
            SortName::Applied(..) => ast::sort::constant(sort),
            other => Term::Var(other.to_string()),
        };
        stated = Formula::All(Bind {
            var: name.clone(),
            set: index_set,
            body: stated.boxed(),
        });
    }
    Ok(stated)
}

/// Substitute each fibre index variable with its component of the constructor's index tuple.
fn substitute_tuple(body: &Formula, vars: &[Name], values: &[Term]) -> Formula {
    let mut held = body.clone();
    for (variable, value) in vars.iter().zip(values) {
        held = substitute(&held, variable, value, &mut Fresh::default());
    }
    held
}

/// "Every entry of the container satisfies `P`": a sequence's is its filter; a declared container's
/// is the least set its constructors generate under that predicate, the container's own induction.
fn entries(
    node: &Nest,
    value: &Name,
    body: &Formula,
    holes: &Holes,
    fresh: &mut Fresh,
    datatypes: &Datatypes,
    renamed: &std::collections::BTreeMap<Name, Name>,
) -> Result<Formula, String> {
    match node {
        Nest::Leaf { .. } => at_site("P", body, holes, &[Term::Var(value.clone())]),
        Nest::Seq { inner, .. } => {
            let entry = fresh.next("x");
            let inner = entries(inner, &entry, body, holes, fresh, datatypes, renamed)?;
            let filtered = Term::Filter(
                Box::new(Term::Var(value.clone())),
                Box::new(FBind {
                    var: entry,
                    body: inner.boxed(),
                }),
            );
            Ok(Formula::Atom(Atom::Eq(filtered, Term::Var(value.clone()))))
        }
        Nest::Container {
            sort: SortName::Applied(name, arguments),
            positions,
        } => {
            let declaration = datatypes
                .sort(name)
                .ok_or_else(|| format!("{name} is no declared container"))?;
            let renamed_arguments: Vec<SortName> = arguments
                .iter()
                .map(|argument| rename_sort(argument, renamed))
                .collect();
            let instance = at(declaration, &renamed_arguments);
            let set = fresh.next("S");
            let mut clauses = Vec::new();
            for (index, constructor) in declaration.constructors.iter().enumerate() {
                let names: Vec<Name> = constructor.fields.iter().map(|_| fresh.next("b")).collect();
                let mut conditions = Vec::new();
                for (position, field) in constructor.fields.iter().enumerate() {
                    if let Some((_, child)) = field
                        .payload(declaration)
                        .and_then(|param| positions.iter().find(|(held, _)| *held == param))
                    {
                        conditions.push(entries(
                            child,
                            &names[position],
                            body,
                            holes,
                            fresh,
                            datatypes,
                            renamed,
                        )?);
                    } else if field.recurs(declaration) {
                        conditions.push(Formula::Atom(Atom::In(
                            Term::Var(names[position].clone()),
                            Term::Var(set.clone()),
                        )));
                    }
                }
                let applied =
                    instance.applied(index, names.iter().cloned().map(Term::Var).collect());
                let conclusion = Formula::Atom(Atom::In(applied, Term::Var(set.clone())));
                let mut clause = conditions
                    .into_iter()
                    .rev()
                    .fold(conclusion, |held, condition| {
                        Formula::Imply(condition.boxed(), held.boxed())
                    });
                for (field, name) in instance.constructors[index].fields.iter().zip(&names).rev() {
                    clause = Formula::All(Bind {
                        var: name.clone(),
                        set: field_set(field),
                        body: clause.boxed(),
                    });
                }
                clauses.push(clause);
            }
            let closed = clauses
                .into_iter()
                .rev()
                .reduce(|held, clause| Formula::And(clause.boxed(), held.boxed()))
                .expect("a declared container has at least one constructor");
            let member = Formula::Imply(
                closed.boxed(),
                Formula::Atom(Atom::In(Term::Var(value.clone()), Term::Var(set.clone()))).boxed(),
            );
            Ok(Formula::All(Bind {
                var: set,
                set: Term::Power(Box::new(Term::Var(name.clone()))),
                body: member.boxed(),
            }))
        }
        Nest::Container { sort, .. } => Err(format!(
            "{sort} is no container the elimination descends into"
        )),
    }
}

/// The `P/1` argument's one hole, read once per citation.
fn holes<'a>(facts: &'a Facts<'a>) -> Result<Holes, String> {
    predicate_holes(
        "P",
        1,
        facts.predicate("P")?,
        &facts.bound(),
        &|name| facts.defines(name),
        &facts.holes("P"),
    )?
    .ok_or_else(|| {
        "the argument for P must have one free variable the scope does not bind, and this one is a \
         statement"
            .to_owned()
    })
}

/// `X_induction(P/1)`: one given per constructor, each `P` at the constructor under its own field
/// binders and its recursive fields' `P`s assumed, yields `all u in X: P(u)`. A declared inductive
/// sort is its initial algebra, and a parameter is the set its elements belong to.
pub fn data_induction(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    let written = facts.stated()?;
    let Formula::All(bind) = written else {
        return Err(format!(
            "data_induction concludes `all u in X: P(u)` for a declared sort X, and this line \
             concludes `{written}`"
        ));
    };
    let set = facts.normalize_term(&bind.set)?;
    if let Some((left, right)) = facts.product_set_constant(&set)? {
        return product_induction(facts, bind, &left, &right);
    }
    let Some((data, _)) = facts.datatypes().instance(&set) else {
        return Err(format!(
            "data_induction concludes over a declared sort, and `{}` names none",
            bind.set
        ));
    };
    let name = &data.name;
    let premises = facts.premises();
    if premises.len() != data.constructors.len() {
        return Err(format!(
            "{name} declares {} constructor(s), so its principle reads one given each, and this \
             line cites {}",
            data.constructors.len(),
            premises.len()
        ));
    }
    let body = facts.predicate("P")?.clone();
    let holes = holes(facts)?;
    let fibre_index = if data.indexed() {
        let (_, all_terms) = facts.datatypes().indexed_instance(&set).ok_or_else(|| {
            format!(
                "data_induction over {name} binds a fibre `{name}(…, n)`, and `{}` is no fibre",
                bind.set
            )
        })?;
        let leading = data.value_params.len();
        let index_terms = all_terms[leading.min(all_terms.len())..].to_vec();
        let mut vars = Vec::new();
        for index_term in index_terms {
            match normalize_index(&index_term) {
                Term::Var(variable) => vars.push(variable),
                other => {
                    return Err(format!(
                        "data_induction over {name} concludes at a variable index tuple, and \
                         `{other}` is no variable"
                    ));
                }
            }
        }
        Some(vars)
    } else {
        None
    };
    let mut fresh = Fresh::default();
    fresh.seed(free_vars(&body));
    fresh.seed(free_vars(written));
    for premise in premises {
        fresh.seed(free_vars(premise));
    }
    for (index, constructor) in data.constructors.iter().enumerate() {
        let names: Vec<Name> = (0..constructor.fields.len())
            .map(|position| fresh.next(&format!("f{position}")))
            .collect();
        let expected = match &fibre_index {
            Some(index_vars) => fibre_given(
                &data,
                index,
                &names,
                &body,
                &holes,
                index_vars,
                &mut fresh,
                facts.datatypes(),
            )?,
            None => given(
                &data,
                index,
                &names,
                &body,
                &holes,
                &mut fresh,
                facts.datatypes(),
            )?,
        };
        same(
            facts,
            &expected,
            &premises[index],
            &format!("the given for {}", data.term_name(constructor)),
        )?;
    }
    let at = at_site("P", &body, &holes, &[Term::Var(bind.var.clone())])?;
    same(facts, &at, &bind.body, "the conclusion")
}

/// The product sort's one-constructor principle: one given `all a in A: all b in B: P(pair(a, b))`
/// yields `all p in pair_set(A, B): P(p)`.
fn product_induction(
    facts: &Facts<'_>,
    bind: &Bind,
    left: &Term,
    right: &Term,
) -> Result<(), String> {
    let premises = facts.premises();
    if premises.len() != 1 {
        return Err(format!(
            "the product sort has one constructor pair, so its principle reads one given, and this \
             line cites {}",
            premises.len()
        ));
    }
    let body = facts.predicate("P")?.clone();
    let holes = holes(facts)?;
    let mut fresh = Fresh::default();
    fresh.seed(free_vars(&body));
    fresh.seed(free_vars(facts.stated()?));
    for premise in premises {
        fresh.seed(free_vars(premise));
    }
    let first = fresh.next("f0");
    let second = fresh.next("f1");
    let applied = Term::Pair(
        Term::Var(first.clone()).boxed(),
        Term::Var(second.clone()).boxed(),
    );
    let at = at_site("P", &body, &holes, &[applied])?;
    let expected = Formula::All(Bind {
        var: first,
        set: left.clone(),
        body: Formula::All(Bind {
            var: second,
            set: right.clone(),
            body: at.boxed(),
        })
        .boxed(),
    });
    same(facts, &expected, &premises[0], "the given for pair")?;
    let at = at_site("P", &body, &holes, &[Term::Var(bind.var.clone())])?;
    same(facts, &at, &bind.body, "the conclusion")
}

#[cfg(test)]
mod tests {
    use ast::{Argument, Decl, Formula, Rule, Term, Value};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sorts};

    /// A declaration's text, parsed: a declared sort of three fields, one of no field, and the
    /// carrier the sort name is a set constant of. The constructors are symbols here, which is what
    /// the elaboration makes of a constructor term; a declared sort's are its constructors.
    const TRI: &str = "\
opaque Tri : Type

symbol Tri_a : Tri

symbol Tri_b : Tri -> Tri -> Tri -> Tri

data Tri = a | b(Tri, Tri, Tri)
";

    fn env(text: &str) -> Env {
        let declarations = parse::parse_file(text).expect("the test text parses");
        let mut env = Env::default();
        let refused: Vec<Option<String>> = crate::check::gate(&declarations, &mut env);
        assert!(refused.iter().all(Option::is_none), "{refused:?}");
        for declaration in &declarations {
            if let Decl::Data(data) = declaration {
                env.declare_datatype(data).expect("the sort is declared");
            }
        }
        env
    }

    fn formula(text: &str) -> Formula {
        let text = format!("lemma L:\n  prove: {text}\n  proof:\n");
        let mut declarations = parse::parse_file(&text).expect("the test formula parses");
        match declarations.pop() {
            Some(Decl::Lemma(lemma)) => lemma.prove,
            _ => unreachable!("the text writes a lemma"),
        }
    }

    /// The rule's check on the citation as written: the premises and the statement before anything
    /// elaborates them, which is the form the three rules read.
    fn proves(env: &Env, rule: Rule, premises: &[&str], statement: &str) -> Result<(), String> {
        let written: Vec<Formula> = premises.iter().map(|text| formula(text)).collect();
        let statement = formula(statement);
        let (scope, sorts) = (Scope::default(), Sorts::default());
        let facts =
            Facts::new(rule, &written, &[], &[], env, &scope, &sorts).written(&written, &statement);
        check(&facts, &statement)
    }

    /// The same, with the `P` the principle is instantiated at: a citation that supplies one formula
    /// and no hole name, so the hole is the free variable the statement has.
    fn derives(
        env: &Env,
        premises: &[&str],
        predicate: &str,
        statement: &str,
    ) -> Result<(), String> {
        let written: Vec<Formula> = premises.iter().map(|text| formula(text)).collect();
        let statement = formula(statement);
        let arguments = [Argument {
            param: "P".to_owned(),
            value: Value::Formula(formula(predicate)),
        }];
        let (scope, sorts) = (Scope::default(), Sorts::default());
        let facts = Facts::new(
            Rule::DataInduction,
            &written,
            &[],
            &arguments,
            env,
            &scope,
            &sorts,
        )
        .written(&written, &statement);
        check(&facts, &statement)
    }

    /// Three applications of one three-field constructor are one term exactly where all three fields
    /// are, so `data_inj` yields the conjunction and refuses a conclusion that drops one.
    #[test]
    fn a_three_field_constructor_is_injective() {
        let env = env(TRI);
        let all = "a = d && b = e && c = f";
        proves(
            &env,
            Rule::DataInj,
            &["Tri_b(a, b, c) = Tri_b(d, e, f)"],
            all,
        )
        .expect("three fields are three equalities");
        let dropped = proves(
            &env,
            Rule::DataInj,
            &["Tri_b(a, b, c) = Tri_b(d, e, f)"],
            "a = d && b = e",
        );
        assert!(
            dropped.is_err(),
            "a conclusion dropping the third field was accepted"
        );
    }

    /// Two constructors are two terms: `data_disjoint` yields `false` from their equality, and each
    /// of the two other pairings is the other rule's reading and not this one's.
    #[test]
    fn two_constructors_are_disjoint() {
        let env = env(TRI);
        proves(
            &env,
            Rule::DataDisjoint,
            &["Tri_b(a, b, c) = Tri_a"],
            "false",
        )
        .expect("two constructors are apart");
        assert!(
            proves(
                &env,
                Rule::DataDisjoint,
                &["Tri_b(a, b, c) = Tri_b(d, e, f)"],
                "false"
            )
            .is_err(),
            "disjointness of one constructor was accepted"
        );
        assert!(
            proves(
                &env,
                Rule::DataInj,
                &["Tri_b(a, b, c) = Tri_a"],
                "a = d && b = e && c = f"
            )
            .is_err(),
            "injectivity of two constructors was accepted"
        );
        assert!(
            proves(&env, Rule::DataInj, &["Tri_a = Tri_a"], "false").is_err(),
            "a constructor of no field concluded something"
        );
    }

    /// The principle reads one given per constructor, at every field the clause writes: the base is `P`
    /// at the nullary one, the step binds three fields and assumes `P` at each.
    #[test]
    fn the_principle_reads_one_given_per_constructor() {
        let env = env(TRI);
        let base = "Tri_a = Tri_a";
        let step = "all f0 in Tri: all f1 in Tri: all f2 in Tri: f0 = f0 => f1 = f1 => f2 = f2 \
                    => Tri_b(f0, f1, f2) = Tri_b(f0, f1, f2)";
        derives(&env, &[base, step], "u = u", "all u in Tri: u = u")
            .expect("two givens are the two constructors");
        let short = derives(&env, &[base], "u = u", "all u in Tri: u = u");
        assert!(
            short
                .as_ref()
                .is_err_and(|reason| reason.contains("declares 2 constructor(s)")),
            "{short:?}"
        );
    }

    /// The principle at a parameter: the given binds the payload over `A`, the recursive fields over
    /// the sort, and the conclusion is at `Tree(A)`.
    #[test]
    fn the_principle_states_at_a_declaration_parameter() {
        let env = env("data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n");
        let base = "Tree_leaf = Tree_leaf";
        let step = "all f0 in Tree(A): all f1 in A: all f2 in Tree(A): f0 = f0 => f2 = f2 => \
                    Tree_node(f0, f1, f2) = Tree_node(f0, f1, f2)";
        derives(&env, &[base, step], "u = u", "all u in Tree(A): u = u")
            .expect("a parameter is the set its elements belong to");
        // A given that writes the payload over another set is not the given the declaration states.
        let elsewhere = "all f0 in Tree(A): all f1 in Tree: all f2 in Tree(A): f0 = f0 => f2 = f2 => \
                         Tree_node(f0, f1, f2) = Tree_node(f0, f1, f2)";
        let refused = derives(&env, &[base, elsewhere], "u = u", "all u in Tree(A): u = u");
        assert!(
            refused
                .as_ref()
                .is_err_and(|reason| reason.contains("Tree_node's field is written A")),
            "{refused:?}"
        );
    }

    /// The principle's argument is a statement: a term written for `P` is refused, not read.
    #[test]
    fn the_principle_takes_a_formula() {
        let env = env(TRI);
        let written: Vec<Formula> = [
            "Tri_a = Tri_a",
            "all f0 in Tri: all f1 in Tri: all f2 in Tri: f0 = f0 => f1 = f1 => f2 = f2 => Tri_b(f0, \
             f1, f2) = Tri_b(f0, f1, f2)",
        ]
        .map(formula)
        .to_vec();
        let statement = formula("all u in Tri: u = u");
        let arguments = [Argument {
            param: "P".to_owned(),
            value: Value::Term(Term::Int(1)),
        }];
        let (scope, sorts) = (Scope::default(), Sorts::default());
        let facts = Facts::new(
            Rule::DataInduction,
            &written,
            &[],
            &arguments,
            &env,
            &scope,
            &sorts,
        )
        .written(&written, &statement);
        let refused = check(&facts, &statement);
        assert!(
            refused
                .as_ref()
                .is_err_and(|reason| reason.contains("takes a statement for P")),
            "{refused:?}"
        );
    }
}
