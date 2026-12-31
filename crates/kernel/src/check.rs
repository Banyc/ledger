use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use ast::{
    Argument, Atom, Bind, Body, Decl, Def, Formula, Function, Justification, Lemma, LemmaBody,
    Name, Opaque, Param, Predicate, PrimitiveId, Proof, Ref, Rule, SortName, Step, Symbol, Term,
    Value,
};

use crate::block::{self, Expectation, Frame, Opened};
use crate::env::{Env, Quiet, Recorded, Signature, bind_params, elaborate, sort_of, well_sorted};
use crate::quotient::{CANON_HOLE, CanonInfo, QuotientInfo, canon_obligation, obligation};
use crate::rules;
use crate::schedule::{self, Order};
use crate::site::{Refusal, Site};
use crate::sort::{Nils, Scope, Sort, Sorts};
use crate::subst::{
    Fresh, Instantiation, canonical_formula, free_vars, free_vars_term, instantiate,
    predicate_holes,
};

pub use crate::schedule::Kind;

/// One declaration, checked or refused.
pub struct Report {
    pub name: String,
    pub kind: Kind,
    pub result: Result<(), Refusal>,
    /// What the elaboration resolved for a lemma's parameters, in the order it declares them; empty
    /// for every other kind and for a lemma it refused.
    pub parameters: Vec<Parameter>,
}

/// The sort the elaboration resolved for one lemma parameter: a value's sort, `?n` when nothing
/// pinned it, and a predicate's sorts, one tuple per distinct application.
pub enum Resolved {
    Value(Sort),
    Predicate(Vec<Vec<Sort>>),
    /// A predicate parameter the lemma never applied, so it has no sort of its own.
    Unapplied,
}

/// One lemma parameter and what the elaboration resolved for it.
pub struct Parameter {
    pub name: String,
    pub resolved: Resolved,
}

/// A file replayed: the declarations the replay read, one report for each.
pub struct Replayed {
    pub declarations: Vec<Decl>,
    pub reports: Vec<Report>,
}

/// Replay every declaration in dependency order: a use site may come before what it uses, and only a
/// declaration that reaches itself is refused for the order. `origin` is the file, where a symbol,
/// being trusted, may be declared; `mod` and `use` are not replayed, so the loop skips them.
pub fn check_file(declarations: &[Decl], origin: &Path) -> Vec<Report> {
    check_file_with(declarations, origin, &[])
}

/// Replay the declarations of one file with what its `use` lines name already bound, so a citation
/// reaches the file the module tree gives it and no other. `imported` holds the declarations the
/// caller resolved, so a name no `use` reaches is as absent here as it is in the file.
pub fn check_file_with(declarations: &[Decl], origin: &Path, imported: &[&Decl]) -> Vec<Report> {
    replayed(declarations, origin, imported).reports
}

/// The replay with the declarations it read: a caller that prints one line per declaration reads the
/// spliced list, since a `data` declaration is one block and not one line.
pub fn replayed(declarations: &[Decl], _origin: &Path, imported: &[&Decl]) -> Replayed {
    crate::function::memo::clear();
    let mut checker = Checker {
        env: Env::default(),
        sorts: Sorts::default(),
        nils: Nils::default(),
        resolved: BTreeMap::new(),
    };
    let ordered = schedule::build_with(declarations, imported);
    let gated = match checker.import(imported) {
        Ok(()) => match checker.declare_sorts(&ordered) {
            Ok(()) => gate(&ordered.declarations, &mut checker.env),
            Err(reason) => vec![Some(reason); ordered.declarations.len()],
        },
        Err(reason) => vec![Some(reason); ordered.declarations.len()],
    };
    let Order {
        declarations: checked,
        names,
        kinds,
        uses,
        mut refused,
        sequence,
        function_groups,
        relation_groups,
        ..
    } = ordered;
    for (position, gateway) in gated.iter().enumerate() {
        if refused[position].is_none() {
            refused[position] = gateway.clone();
        }
    }
    let mut results: Vec<Option<Result<(), Refusal>>> = refused
        .iter()
        .map(|reason| {
            reason.clone().map(|reason| {
                Err(Refusal {
                    site: Site {
                        unit: String::new(),
                        path: Vec::new(),
                    },
                    reason,
                })
            })
        })
        .collect();
    for (index, result) in results.iter_mut().enumerate() {
        if let Some(Err(refusal)) = result {
            *result = Some(Err(Refusal {
                site: Site {
                    unit: names[index].clone(),
                    path: Vec::new(),
                },
                reason: refusal.reason.clone(),
            }));
        }
    }

    let group_of = |position: usize| -> Option<&Vec<usize>> {
        function_groups
            .iter()
            .find(|group| group.contains(&position))
    };
    let relation_group_of = |position: usize| -> Option<&Vec<usize>> {
        relation_groups
            .iter()
            .find(|group| group.contains(&position))
    };
    let mut handled: BTreeSet<usize> = BTreeSet::new();
    for index in sequence {
        if handled.contains(&index) || results[index].is_some() {
            continue;
        }
        if let Some(group) = group_of(index) {
            let broken = group.iter().find_map(|member| {
                uses[*member]
                    .iter()
                    .find(|used| matches!(results[**used], Some(Err(_))))
                    .copied()
            });
            if let Some(used) = broken {
                for position in group {
                    results[*position] = Some(Err(Refusal {
                        site: Site {
                            unit: names[*position].clone(),
                            path: Vec::new(),
                        },
                        reason: format!("depends on {}, which was refused", names[used]),
                    }));
                    handled.insert(*position);
                }
                continue;
            }
            let functions: Vec<Function> = group
                .iter()
                .filter_map(|position| match &checked[*position] {
                    Decl::Function(function) => Some(function.clone()),
                    _ => None,
                })
                .collect();
            let site = Site {
                unit: names[index].clone(),
                path: Vec::new(),
            };
            let outcome = checker.function_group(&functions, &site);
            for position in group {
                match &outcome {
                    Err(refusal) => {
                        results[*position] = Some(Err(Refusal {
                            site: Site {
                                unit: names[*position].clone(),
                                path: Vec::new(),
                            },
                            reason: refusal.reason.clone(),
                        }));
                    }
                    Ok(()) => results[*position] = Some(Ok(())),
                }
                handled.insert(*position);
            }
            continue;
        }
        if let Some(group) = relation_group_of(index) {
            let broken = group.iter().find_map(|member| {
                uses[*member]
                    .iter()
                    .find(|used| matches!(results[**used], Some(Err(_))))
                    .copied()
            });
            if let Some(used) = broken {
                for position in group {
                    results[*position] = Some(Err(Refusal {
                        site: Site {
                            unit: names[*position].clone(),
                            path: Vec::new(),
                        },
                        reason: format!("depends on {}, which was refused", names[used]),
                    }));
                    handled.insert(*position);
                }
                continue;
            }
            let relations: Vec<ast::Relation> = group
                .iter()
                .filter_map(|position| match &checked[*position] {
                    Decl::Relation(relation) => Some(relation.clone()),
                    _ => None,
                })
                .collect();
            let site = Site {
                unit: names[index].clone(),
                path: Vec::new(),
            };
            let outcome = checker.relation_group(&relations, &site);
            for position in group {
                match &outcome {
                    Err(refusal) => {
                        results[*position] = Some(Err(Refusal {
                            site: Site {
                                unit: names[*position].clone(),
                                path: Vec::new(),
                            },
                            reason: refusal.reason.clone(),
                        }));
                    }
                    Ok(()) => results[*position] = Some(Ok(())),
                }
                handled.insert(*position);
            }
            continue;
        }
        let broken = uses[index]
            .iter()
            .find(|used| matches!(results[**used], Some(Err(_))));
        if let Some(used) = broken {
            results[index] = Some(Err(Refusal {
                site: Site {
                    unit: names[index].clone(),
                    path: Vec::new(),
                },
                reason: format!("depends on {}, which was refused", names[*used]),
            }));
            continue;
        }
        let site = Site {
            unit: names[index].clone(),
            path: Vec::new(),
        };
        results[index] = Some(checker.declaration(index, &checked[index], &site));
    }

    let reports = (0..checked.len())
        .map(|position| Report {
            name: names[position].clone(),
            kind: kinds[position],
            result: results[position].clone().unwrap_or(Ok(())),
            parameters: checker.resolved.remove(&position).unwrap_or_default(),
        })
        .collect();
    Replayed {
        declarations: checked,
        reports,
    }
}

/// The declaration gate: every symbol and predicate declared, every lemma registered, so a use
/// site may come before what it uses. It is the same gate in both backends, so a declaration the
/// replay refuses is a declaration `certify` refuses. Trust is the declaration's kind, not a path.
pub fn gate(declarations: &[Decl], env: &mut Env) -> Vec<Option<String>> {
    let mut refused = vec![None; declarations.len()];
    for (index, declaration) in declarations.iter().enumerate() {
        match declaration {
            Decl::Symbol(symbol) => refused[index] = declare(env, symbol).err(),
            Decl::Predicate(predicate) => {
                refused[index] = declare_predicate(env, predicate).err();
            }
            Decl::Opaque(opaque) => {
                refused[index] = declare_opaque(env, opaque).err();
            }
            Decl::Carrier(carrier) => {
                refused[index] = env.declare_carrier(carrier).err();
            }
            Decl::Lemma(_)
            | Decl::Def(_)
            | Decl::Data(_)
            | Decl::Alias(_)
            | Decl::Function(_)
            | Decl::Relation(_)
            | Decl::Quotient(_)
            | Decl::Module(_)
            | Decl::Use(_) => {}
        }
    }
    for (index, declaration) in declarations.iter().enumerate() {
        if let Decl::Lemma(lemma) = declaration
            && let Err(reason) = env.register_lemma(lemma)
        {
            refused[index] = Some(reason);
        }
    }
    refused
}

/// The gate a `def` passes: its parameters bound, its body elaborated, its name owned.
pub fn define(
    env: &mut Env,
    def: &Def,
    outer: &Scope,
    sorts: &mut Sorts,
    recorded: &mut dyn crate::env::Recording,
) -> Result<(), String> {
    let mut scope = outer.clone();
    for param in &def.params {
        if let Param::Value { name, .. } = param
            && let Some(reason) = block::claimed(env, name)
        {
            return Err(reason);
        }
    }
    bind_params(&mut scope, &def.params, env, sorts);
    env.open_parameters(&def.params);
    let checked: Result<(), String> = (|| {
        let body = env.read_as_declared(&def.body);
        match &body {
            Body::Formula(body) => {
                let body = env.normalize_shallow(body)?;
                well_sorted(&body, &scope, env, sorts, recorded)?;
                if def.result.is_some() {
                    return Err(format!(
                        "def {} is a statement and writes a result sort",
                        def.name
                    ));
                }
            }
            Body::Term(body) => {
                let body = env.normalize_term_shallow(body)?;
                let found = sort_of(&body, &scope, env, sorts, recorded)?;
                if let Some(result) = &def.result {
                    let resolved = sorts.find(&found);
                    let found = env.normalize_sort_indices(sorts, &resolved);
                    let wanted = env.normalize_sort_indices(sorts, &env.sort_of_name(result));
                    sorts.unify(&found, &wanted).map_err(|_| {
                        format!(
                            "def {} writes result {}, and its body is {resolved}",
                            def.name, result
                        )
                    })?;
                }
            }
        }
        Ok(())
    })();
    env.close_parameters();
    checked?;
    env.define(def, &outer.names().into_iter().collect::<Vec<_>>())
}

/// The gate a definition passes: distinct parameters, arms at the result sort, calls on a field.
pub fn declare_function(
    env: &mut Env,
    function: &Function,
    sorts: &mut Sorts,
    recorded: &mut dyn crate::env::Recording,
) -> Result<Function, String> {
    let name = function.name.clone();
    let mut declared = BTreeSet::new();
    for param in &function.params {
        let held = param.name();
        if !declared.insert(held.to_owned()) {
            return Err(format!(
                "{held} is a parameter twice, and a name is one thing"
            ));
        }
        if let Some(reason) = block::claimed(env, held) {
            return Err(reason);
        }
    }
    let mut held = function.clone();
    env.open_parameters(&function.params);
    let declared = declare_opened(env, &mut held, sorts, recorded, &name);
    env.close_parameters();
    declared
}

/// Record a mutual block of definitions together: signatures checked, arms normalized, peers
/// registered beside one another so a peer call is recursive, and arms sorted once all peers are in
/// scope; a failure forgets the whole block.
pub fn declare_function_group(
    env: &mut Env,
    functions: &[Function],
    sorts: &mut Sorts,
    recorded: &mut dyn crate::env::Recording,
) -> Result<Vec<Function>, String> {
    if functions.len() > 1 {
        let stated = functions.iter().find_map(|function| {
            function
                .decreasing
                .as_ref()
                .map(|decreasing| (function, decreasing))
        });
        if let Some((first, shared)) = stated {
            for function in functions {
                match &function.decreasing {
                    None => {
                        return Err(format!(
                            "{} states no decreasing measure in a mutual block whose {} states `{shared}`, \
                             and a mutual block states one shared measure",
                            function.name, first.name
                        ));
                    }
                    Some(decreasing) if decreasing != shared => {
                        return Err(format!(
                            "{} states the decreasing measure `{decreasing}` in a mutual block whose {} \
                             states `{shared}`, and a mutual block states one shared measure",
                            function.name, first.name
                        ));
                    }
                    Some(ast::Decreasing::Relation(relation)) => {
                        return Err(format!(
                            "{} descends the relation `{}` in a mutual block, and a mutual block descends \
                             one shared Z measure",
                            function.name, relation.relation
                        ));
                    }
                    Some(_) => {}
                }
            }
        }
    }
    for function in functions {
        let mut declared = BTreeSet::new();
        for param in &function.params {
            let held = param.name();
            if !declared.insert(held.to_owned()) {
                return Err(format!(
                    "{held} is a parameter twice, and a name is one thing"
                ));
            }
            if let Some(reason) = block::claimed(env, held) {
                return Err(reason);
            }
        }
    }
    let peers: BTreeMap<Name, Function> = functions
        .iter()
        .map(|function| (function.name.clone(), function.clone()))
        .collect();
    let mut normalized = Vec::with_capacity(functions.len());
    for function in functions {
        let mut held = function.clone();
        env.open_parameters(&function.params);
        env.defining_many(peers.keys().cloned());
        let result: Result<(), String> = held.arms.iter_mut().try_for_each(|arm| {
            let body = match &arm.body {
                Body::Term(term) => Body::Term(env.normalize_term_shallow(term)?),
                Body::Formula(formula) => Body::Formula(env.normalize_shallow(formula)?),
            };
            arm.set_body(body);
            Ok(())
        });
        env.defining(None);
        env.close_parameters();
        result?;
        normalized.push(held);
    }
    let mut registered: Vec<Name> = Vec::new();
    let outcome = (|| -> Result<(), String> {
        for function in &normalized {
            let sorted = function
                .params
                .iter()
                .all(|param| matches!(param, Param::Value { sort: Some(_), .. }));
            if let Some(clauses) =
                function
                    .matched_position()
                    .filter(|_| sorted)
                    .and_then(|position| {
                        let Param::Value {
                            sort: Some(sort), ..
                        } = &function.params[position]
                        else {
                            return None;
                        };
                        env.clauses(sort)
                    })
                && clauses.integer()
                && function.decreasing.is_none()
            {
                return Err(format!(
                    "{} matches on the integer and states no `decreasing` measure, and the order's \
                     two clauses are no constructor's fields to descend on",
                    function.name
                ));
            }
            env.declare_function_with(function, &peers)?;
            registered.push(function.name.clone());
        }
        let recursive: BTreeSet<Name> = normalized
            .iter()
            .map(|function| function.name.clone())
            .collect();
        for function in &normalized {
            let sorted = function
                .params
                .iter()
                .all(|param| matches!(param, Param::Value { sort: Some(_), .. }));
            if function.decreasing.is_some()
                && let Some(position) = function.matched_position().filter(|_| sorted)
                && let Param::Value {
                    sort: Some(sort), ..
                } = &function.params[position]
                && let Some(clauses) = env.clauses(sort)
            {
                env.defining(Some(&function.name));
                let checked = crate::function::decrease(
                    function,
                    &clauses,
                    env,
                    &|term| env.normalize_term(term),
                    &recursive,
                );
                env.defining(None);
                checked?;
            }
        }
        for function in &normalized {
            arms_at_the_result(env, function, sorts, recorded)?;
        }
        Ok(())
    })();
    if let Err(reason) = outcome {
        for name in registered {
            env.forget_function(&name);
        }
        return Err(reason);
    }
    Ok(normalized)
}

/// The rest of `declare_function`, with the declaration's predicate parameters open.
fn declare_opened(
    env: &mut Env,
    held: &mut Function,
    sorts: &mut Sorts,
    recorded: &mut dyn crate::env::Recording,
    name: &str,
) -> Result<Function, String> {
    env.defining(Some(name));
    let normalized: Result<(), String> = held.arms.iter_mut().try_for_each(|arm| {
        let body = match &arm.body {
            Body::Term(term) => Body::Term(env.normalize_term_shallow(term)?),
            Body::Formula(formula) => Body::Formula(env.normalize_shallow(formula)?),
        };
        arm.set_body(body);
        Ok(())
    });
    env.defining(None);
    normalized?;
    // A parameter with no sort is the declaration's own refusal, and reading the clauses here would
    // refuse it for a reason that is not the one it earns.
    let sorted = held
        .params
        .iter()
        .all(|param| matches!(param, Param::Value { sort: Some(_), .. }));
    let measured = match held.matched_position().filter(|_| sorted) {
        Some(position) => {
            let Param::Value {
                sort: Some(sort), ..
            } = &held.params[position]
            else {
                return Err(format!(
                    "{} matches on {}, whose sort is no declared inductive sort",
                    held.name, held.matched
                ));
            };
            env.clauses(sort)
        }
        None => None,
    };
    if let Some(clauses) = &measured {
        if clauses.integer() && held.decreasing.is_none() {
            return Err(format!(
                "{} matches on the integer and states no `decreasing` measure, and the order's two \
                 clauses are no constructor's fields to descend on",
                held.name
            ));
        }
        if held.decreasing.is_some() {
            env.defining(Some(&held.name));
            let checked = crate::function::decrease(
                held,
                clauses,
                env,
                &|term| env.normalize_term(term),
                &BTreeSet::new(),
            );
            env.defining(None);
            checked?;
        }
    }
    env.declare_function(held)?;
    if let Err(reason) = arms_at_the_result(env, held, sorts, recorded) {
        env.forget_function(name);
        return Err(reason);
    }
    Ok(held.clone())
}

/// Enter an arm's refinement at an indexed matched sort, returning its apartness, constraint and
/// expected fibre index; `None` when the matched sort is not indexed.
pub fn enter_arm_refinement(
    env: &Env,
    sorts: &mut Sorts,
    matched: &ast::SortName,
    clause: usize,
    patterns: &[ast::decl::Pattern],
) -> Option<(Option<crate::datatype::Apartness>, Vec<Term>, Vec<Term>)> {
    let matched_sort = sorts.find(&env.sort_of_name(matched));
    let crate::sort::Sort::Indexed(family, _, index) = &matched_sort else {
        return None;
    };
    let data = env.datatype(family)?;
    let clause_fields = &data.constructors[clause].fields;
    let mut bindings = BTreeMap::new();
    for (pattern, field) in patterns.iter().zip(clause_fields) {
        let term =
            crate::env::pattern::term_with_sort(env.datatypes(), &field.sort, pattern).ok()?;
        if let Some(variable) = &field.index_var {
            bindings.insert(variable.clone(), term.clone());
        }
        if let Some(name) = &field.name {
            bindings.insert(name.clone(), term);
        }
    }
    let value: Vec<Term> = data.constructors[clause]
        .constraints
        .iter()
        .map(|constraint| {
            let term = crate::sort::normalize_index(&constraint.value);
            crate::datatype::substitute_index(&term, &bindings)
                .map(|term| crate::sort::normalize_index(&term))
        })
        .collect::<Result<_, _>>()
        .ok()?;
    let (apartness, refined) =
        crate::datatype::refine_index_arm(env.datatypes(), family, sorts, index, &value);
    Some((apartness, refined, value))
}

/// Every arm's term at the sort the definition returns, or — for a defined predicate — every arm's
/// statement well sorted, under the parameters and the arm's own field binders.
fn arms_at_the_result(
    env: &mut Env,
    function: &Function,
    sorts: &mut Sorts,
    recorded: &mut dyn crate::env::Recording,
) -> Result<(), String> {
    let Some(position) = function.matched_position() else {
        return Ok(());
    };
    let Param::Value {
        sort: Some(matched),
        ..
    } = &function.params[position]
    else {
        return Ok(());
    };
    let Some(clauses) = env.clauses(matched) else {
        return Ok(());
    };
    let result = function.result.as_ref().map(|sort| env.sort_of_name(sort));
    let matched_sort = sorts.find(&env.sort_of_name(matched));
    let indexed = match &matched_sort {
        crate::sort::Sort::Indexed(name, arguments, index) => {
            Some((name.clone(), arguments.clone(), index.clone()))
        }
        _ => None,
    };
    let mut parameters = Scope::default();
    bind_params(&mut parameters, &function.params, env, sorts);
    for arm in &function.arms {
        let Some(clause) = clauses.position(&arm.constructor) else {
            continue;
        };
        let saved = sorts.refinements().to_vec();
        let (apartness, refined, constraint) =
            match enter_arm_refinement(env, sorts, matched, clause, &arm.patterns) {
                Some((apartness, refined, constraint)) => {
                    (apartness, Some(refined), Some(constraint))
                }
                None => (
                    None,
                    indexed.as_ref().map(|(_, _, index)| {
                        index
                            .iter()
                            .map(|term| sorts.refine_index(term))
                            .collect::<Vec<_>>()
                    }),
                    None,
                ),
            };
        let mut scope = parameters.clone();
        for (binder, sort_name) in crate::env::pattern::bindings_of_arm(
            env.datatypes(),
            &clauses,
            &arm.constructor,
            &arm.patterns,
        )? {
            scope.bind(binder, env.sort_of_name(&sort_name));
        }
        if !arm.binders.contains(&function.matched) {
            let pattern = crate::env::pattern::arm_term(
                env.datatypes(),
                &clauses,
                &arm.constructor,
                &arm.patterns,
            )?;
            sorts.refine(function.matched.clone(), pattern);
        }
        let checked = (|| -> Result<(), String> {
            match (&arm.body, &result) {
                (Body::Formula(body), None) => {
                    env.open_parameters(&function.params);
                    let checked = well_sorted(body, &scope, env, sorts, recorded);
                    env.close_parameters();
                    checked
                }
                (Body::Formula(_), Some(_)) => Err(format!(
                    "{}'s arm is a statement, and {}'s result is a sort",
                    arm.constructor, function.name
                )),
                (Body::Term(_), None) => Err(format!(
                    "{} is a defined predicate, and its arm {} is a term",
                    function.name, arm.constructor
                )),
                (Body::Term(Term::Absurd), Some(_)) => {
                    if apartness.is_some() {
                        Ok(())
                    } else if let Some((family, _, index)) = &indexed {
                        let constraint = constraint
                            .as_ref()
                            .map(|values| {
                                values
                                    .iter()
                                    .map(ToString::to_string)
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            })
                            .unwrap_or_else(|| "0".to_owned());
                        Err(crate::datatype::non_absurd_arm(
                            &arm.constructor,
                            family,
                            &constraint,
                            &refined
                                .clone()
                                .unwrap_or_else(|| {
                                    index.iter().map(|term| sorts.refine_index(term)).collect()
                                })
                                .iter()
                                .map(ToString::to_string)
                                .collect::<Vec<_>>()
                                .join(", "),
                        ))
                    } else {
                        Err(crate::datatype::unindexed_absurd_arm(
                            &arm.constructor,
                            &matched_sort.to_string(),
                        ))
                    }
                }
                (Body::Term(body), Some(result)) => {
                    let found = sort_of(body, &scope, env, sorts, recorded)?;
                    let raw_found = sorts.find(&found);
                    let raw_wanted = sorts.find(result);
                    let found = env.normalize_sort_indices(sorts, &raw_found);
                    let wanted = env.normalize_sort_indices(sorts, &raw_wanted);
                    sorts.unify(&found, &wanted).map_err(|_| {
                        if let Some((family, _, _)) = &indexed {
                            let constraint = constraint
                                .as_ref()
                                .map(|values| {
                                    values
                                        .iter()
                                        .map(ToString::to_string)
                                        .collect::<Vec<_>>()
                                        .join(", ")
                                })
                                .unwrap_or_else(|| "0".to_owned());
                            format!(
                                "the {} arm of match on {family} has sort {raw_found}, and {}'s \
                                 result is {raw_wanted}: the constructor's index constraint is \
                                 {constraint}, so the arm does not refine the fibre index",
                                arm.constructor, function.name
                            )
                        } else {
                            format!(
                                "{}'s arm is a {raw_found}, and {}'s result is {raw_wanted}",
                                arm.constructor, function.name
                            )
                        }
                    })?;
                    Ok(())
                }
            }
        })();
        sorts.restore_refinements(saved);
        checked?;
    }
    Ok(())
}

/// What the enclosing step fixes about a nested proof: what it must assume, the fact it eliminates,
/// and where it must end.
struct Opening<'a> {
    expectation: &'a Expectation,
    cited: Option<Formula>,
    conclusion: Formula,
}

/// Bind what a file's `use` lines name: a symbol stays trusted, an import stays attributed, and a
/// definition stays a macro, since the gate that admits it ran in its own file. Definitions bind in
/// the order their citations decide, not the order their names sort in.
pub fn import(env: &mut Env, sorts: &mut Sorts, imported: &[&Decl]) -> Result<(), String> {
    let mut definitions: Vec<&Def> = Vec::new();
    let mut functions: Vec<&Function> = Vec::new();
    let mut relations: Vec<&ast::Relation> = Vec::new();
    let mut quotients: Vec<&ast::Quotient> = Vec::new();
    let mut datas: Vec<ast::Data> = imported
        .iter()
        .filter_map(|declaration| match declaration {
            Decl::Data(data) => Some(data.clone()),
            _ => None,
        })
        .collect();
    schedule::normalize_imported_data(&mut datas, imported);
    env.declare_datatypes(&datas)?;
    for declaration in imported {
        match declaration {
            Decl::Def(def) => definitions.push(def),
            Decl::Function(function) => functions.push(function),
            Decl::Relation(relation) => relations.push(relation),
            Decl::Quotient(quotient) => quotients.push(quotient),
            Decl::Lemma(lemma) => {
                env.register_lemma(lemma)?;
                if matches!(lemma.body, ast::LemmaBody::Proof(_)) {
                    env.mark_proved(&lemma.name);
                }
            }
            Decl::Symbol(symbol) => env.declare_symbol(symbol)?,
            Decl::Predicate(predicate) => env.declare_predicate(predicate)?,
            Decl::Opaque(opaque) => env.declare_opaque(opaque)?,
            Decl::Carrier(carrier) => env.declare_carrier(carrier)?,
            Decl::Data(_) => {}
            Decl::Alias(_) | Decl::Module(_) | Decl::Use(_) => {}
        }
    }
    loop {
        let mut progress = false;
        let mut first = None;
        let mut deferred_defs = Vec::new();
        for def in definitions.drain(..) {
            match define(env, def, &Scope::default(), sorts, &mut Quiet) {
                Ok(()) => progress = true,
                Err(reason) => {
                    first.get_or_insert(reason);
                    deferred_defs.push(def);
                }
            }
        }
        definitions = deferred_defs;
        let mut deferred_functions = Vec::new();
        for function in functions.drain(..) {
            match declare_function(env, function, sorts, &mut Quiet) {
                Ok(_) => progress = true,
                Err(reason) => {
                    first.get_or_insert(reason);
                    deferred_functions.push(function);
                }
            }
        }
        functions = deferred_functions;
        let mut deferred_relations = Vec::new();
        for relation in relations.drain(..) {
            match env.declare_relation(relation, sorts) {
                Ok(()) => progress = true,
                Err(reason) => {
                    first.get_or_insert(reason);
                    deferred_relations.push(relation);
                }
            }
        }
        relations = deferred_relations;
        let mut deferred_quotients = Vec::new();
        for quotient in quotients.drain(..) {
            let canon = quotient.canon.as_ref().map(|stated| CanonInfo {
                predicate: stated.predicate.clone(),
                exists: stated.exists.lemma.clone(),
                unique: stated.unique.lemma.clone(),
                value_params: quotient
                    .value_params
                    .iter()
                    .map(|parameter| parameter.name.clone())
                    .collect(),
            });
            match env.declare_quotient(
                &QuotientInfo {
                    name: quotient.name.clone(),
                    params: quotient.params.clone(),
                    value_params: quotient.value_params.clone(),
                    base: quotient.base.clone(),
                    relation: quotient.relation.clone(),
                    map: quotient.map.clone(),
                },
                canon.as_ref(),
            ) {
                Ok(()) => progress = true,
                Err(reason) => {
                    first.get_or_insert(reason);
                    deferred_quotients.push(quotient);
                }
            }
        }
        quotients = deferred_quotients;
        if definitions.is_empty()
            && functions.is_empty()
            && relations.is_empty()
            && quotients.is_empty()
        {
            return Ok(());
        }
        if !progress {
            if let Some(reason) = first {
                return Err(reason);
            }
            return Err("imported declarations could not be bound".to_owned());
        }
    }
}

/// The sorts a formula's relations sit at, filtered to the ones a narrowed argument fills: the
/// relations whose own names are the argument's, since a coercion there is a coercion the emitted
/// step writes. A literal fills every relation, and an empty argument asks for all of them.
#[derive(Default)]
struct Filled {
    argument: BTreeSet<Name>,
    at: Vec<Sort>,
}

impl crate::env::Recording for Filled {
    fn term(&mut self, _: &Term, _: &Sort) {}

    fn relation(&mut self, _: &Atom, sort: &Sort, reads: &BTreeSet<Name>) {
        if self.argument.is_empty() || !reads.is_disjoint(&self.argument) {
            self.at.push(sort.clone());
        }
    }
}

struct Checker {
    env: Env,
    sorts: Sorts,
    /// The `nil`s of the declaration being replayed, at the one element sort they are one
    /// instantiation of: an open one is refused at the end of the declaration, once every statement
    /// that could pin it has been read.
    nils: Nils,
    resolved: BTreeMap<usize, Vec<Parameter>>,
}

/// A parameter cited at a narrower sort than it declares: the emitter reads the argument at the
/// declared sort, so every relation the argument fills has to be at that sort too.
struct Narrowed {
    lemma: String,
    name: String,
    declared: Sort,
    found: Sort,
    argument: BTreeSet<Name>,
}

impl Checker {
    /// The file's own `data` lines, registered before anything is gated: a declared sort is a
    /// declaration and not a dependency, so nothing it names has to stand above it. A declaration
    /// the schedule already refused is not registered, so its reason is not every other line's.
    fn declare_sorts(&mut self, ordered: &Order) -> Result<(), String> {
        for (position, declaration) in ordered.declarations.iter().enumerate() {
            if ordered.refused[position].is_some() {
                continue;
            }
            match declaration {
                Decl::Carrier(carrier) => self.env.reserve_carrier_sort(&carrier.name),
                Decl::Opaque(opaque) => self.env.reserve_carrier_sort(&opaque.name),
                Decl::Quotient(quotient) => self.env.reserve_carrier_sort(&quotient.name),
                _ => {}
            }
        }
        let datas: Vec<ast::Data> = ordered
            .declarations
            .iter()
            .enumerate()
            .filter_map(|(position, declaration)| match declaration {
                Decl::Data(data) if ordered.refused[position].is_none() => Some(data.clone()),
                _ => None,
            })
            .collect();
        self.env.declare_datatypes(&datas)
    }

    fn import(&mut self, imported: &[&Decl]) -> Result<(), String> {
        import(&mut self.env, &mut self.sorts, imported)
    }

    fn declaration(
        &mut self,
        position: usize,
        declaration: &Decl,
        site: &Site,
    ) -> Result<(), Refusal> {
        match declaration {
            Decl::Def(def) => {
                let scope = Scope::default();
                self.definition(def, &scope, site)
            }
            Decl::Function(function) => self.function(function, site),
            Decl::Relation(relation) => self.relation(relation, site),
            Decl::Quotient(quotient) => self.quotient(quotient, site),
            Decl::Lemma(lemma) => self.lemma(position, lemma),
            Decl::Symbol(_) | Decl::Predicate(_) | Decl::Opaque(_) | Decl::Carrier(_) => Ok(()),
            Decl::Data(_) | Decl::Alias(_) | Decl::Module(_) | Decl::Use(_) => Ok(()),
        }
    }

    /// An inductively defined relation: its clauses, each read at the sorts its columns give them,
    /// and the introduction fact each of them states.
    fn relation(&mut self, relation: &ast::Relation, site: &Site) -> Result<(), Refusal> {
        self.env
            .declare_relation(relation, &mut self.sorts)
            .map_err(|reason| Refusal {
                site: site.clone(),
                reason,
            })
    }

    /// A mutual block of relations: every relation read together against the block's skeletons.
    fn relation_group(&mut self, relations: &[ast::Relation], site: &Site) -> Result<(), Refusal> {
        self.env
            .declare_relation_group(relations, &mut self.sorts)
            .map_err(|reason| Refusal {
                site: site.clone(),
                reason,
            })
    }

    /// A definition by structural recursion: its parameters, the equations its arms state, and the
    /// sort every arm's term has.
    fn function(&mut self, function: &Function, site: &Site) -> Result<(), Refusal> {
        let mut recorded = Recorded::default();
        declare_function(&mut self.env, function, &mut self.sorts, &mut recorded)
            .map(|_| ())
            .map_err(|reason| Refusal {
                site: site.clone(),
                reason,
            })
    }

    fn function_group(&mut self, functions: &[Function], site: &Site) -> Result<(), Refusal> {
        let mut recorded = Recorded::default();
        declare_function_group(&mut self.env, functions, &mut self.sorts, &mut recorded)
            .map(|_| ())
            .map_err(|reason| Refusal {
                site: site.clone(),
                reason,
            })
    }

    /// A quotient declaration: its base sort, its relation on that sort, and its three stated
    /// obligations, each discharged by a proved lemma whose statement is exactly the law.
    fn quotient(&mut self, quotient: &ast::Quotient, site: &Site) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let mut parameters = BTreeSet::new();
        for parameter in &quotient.params {
            if !parameters.insert(parameter.clone()) {
                return Err(refused(format!(
                    "{parameter} is a parameter twice, and a name is one thing"
                )));
            }
        }
        for parameter in &quotient.value_params {
            if !parameters.insert(parameter.name.clone()) {
                return Err(refused(format!(
                    "{} is a parameter twice, and a name is one thing",
                    parameter.name
                )));
            }
            if parameter.name == quotient.name
                || parameter.name == quotient.map
                || parameter.name == quotient.relation
            {
                return Err(refused(format!(
                    "{} is already a name, so it cannot be a value parameter of {}",
                    parameter.name, quotient.name
                )));
            }
        }
        validate_quotient_base(
            &quotient.name,
            &quotient.base,
            &quotient.params,
            &quotient.value_params,
            &self.env,
            &mut self.sorts,
        )
        .map_err(&refused)?;
        let Some(shape) = self.env.relation(&quotient.relation) else {
            return Err(refused(format!(
                "{} names {} as its relation, and {} is no declared relation",
                quotient.name, quotient.relation, quotient.relation
            )));
        };
        if !shape.predicates.is_empty() {
            return Err(refused(format!(
                "{} is a relation with predicate parameters, and a quotient relation relates elements of {} alone",
                quotient.relation, quotient.base
            )));
        }
        let leading = quotient.value_params.len();
        if shape.columns.len() != 2 + leading {
            return Err(refused(format!(
                "{} states {} column(s), and a quotient relation is a relation of two columns{}",
                quotient.relation,
                shape.columns.len(),
                if leading == 0 {
                    String::new()
                } else {
                    format!(" after the {leading} value parameter column(s)")
                }
            )));
        }
        for (index, parameter) in quotient.value_params.iter().enumerate() {
            let (column, sort) = &shape.columns[index];
            if column != &parameter.name {
                return Err(refused(format!(
                    "{}'s column {column} is the value parameter column {}, and the quotient value parameter is {}",
                    quotient.relation,
                    index + 1,
                    parameter.name
                )));
            }
            if *sort != parameter.sort {
                return Err(refused(format!(
                    "{}'s column {column} is {sort}, and the quotient value parameter {} is written at {}",
                    quotient.relation, parameter.name, parameter.sort
                )));
            }
        }
        for (offset, (column, sort)) in shape.columns[leading..].iter().enumerate() {
            if *sort != quotient.base {
                return Err(refused(format!(
                    "{}'s column {column} is {sort}, and a quotient relation's column {} is written at {}",
                    quotient.relation,
                    leading + offset + 1,
                    quotient.base
                )));
            }
        }
        for (kind, held) in [
            ("refl", &quotient.refl),
            ("symm", &quotient.symm),
            ("trans", &quotient.trans),
        ] {
            let canonical = obligation(
                kind,
                &quotient.base,
                &quotient.value_params,
                &quotient.relation,
            );
            self.holds(quotient, kind, held, &canonical)?;
        }
        let mut canon = None;
        if let Some(stated) = &quotient.canon {
            let predicate = self.canon_predicate(quotient, stated)?;
            canon = Some(predicate.clone());
            for (kind, held) in [
                ("canon_exists", &stated.exists),
                ("canon_unique", &stated.unique),
            ] {
                let canonical = canon_obligation(
                    kind,
                    &quotient.base,
                    &quotient.value_params,
                    &quotient.relation,
                    &predicate,
                );
                self.holds(quotient, kind, held, &canonical)?;
            }
        }
        let info = QuotientInfo {
            name: quotient.name.clone(),
            params: quotient.params.clone(),
            value_params: quotient.value_params.clone(),
            base: quotient.base.clone(),
            relation: quotient.relation.clone(),
            map: quotient.map.clone(),
        };
        self.env
            .declare_quotient(&info, canon.as_ref())
            .map_err(&refused)
    }

    /// The canonical-form predicate a quotient declaration states: a definition of one variable at the
    /// base sort. A name that is no definition would be an assumption, so it is refused here.
    fn canon_predicate(
        &mut self,
        quotient: &ast::Quotient,
        stated: &ast::QuotientCanon,
    ) -> Result<CanonInfo, Refusal> {
        let refused = |reason: String| Refusal {
            site: Site {
                unit: quotient.name.clone(),
                path: Vec::new(),
            },
            reason,
        };
        let predicate = CanonInfo {
            predicate: stated.predicate.clone(),
            exists: stated.exists.lemma.clone(),
            unique: stated.unique.lemma.clone(),
            value_params: quotient
                .value_params
                .iter()
                .map(|parameter| parameter.name.clone())
                .collect(),
        };
        if !self.env.defines(&stated.predicate) {
            return Err(refused(format!(
                "{}'s canonical form is {}, which is no definition, and a canonical form is stated rather than assumed",
                quotient.name, stated.predicate
            )));
        }
        let body = self.env.normalize(&predicate.at_hole()).map_err(&refused)?;
        let mut scope = Scope::default();
        for parameter in &quotient.value_params {
            scope.bind(
                parameter.name.clone(),
                self.env.sort_of_name(&parameter.sort),
            );
        }
        scope.bind(CANON_HOLE.to_owned(), self.env.sort_of_name(&quotient.base));
        let mut recorded = Recorded::default();
        well_sorted(&body, &scope, &self.env, &mut self.sorts, &mut recorded).map_err(
            |reason| {
                refused(format!(
                    "{}'s canonical form {} is no statement of one variable over {}: {reason}",
                    quotient.name, stated.predicate, quotient.base
                ))
            },
        )?;
        Ok(predicate)
    }

    /// One stated obligation, checked against its canonical form and its proved lemma: the statement
    /// is the law, the lemma takes no parameters, it proves the law, and the tree proved it.
    fn holds(
        &mut self,
        quotient: &ast::Quotient,
        kind: &str,
        held: &ast::QuotientObligation,
        canonical: &Formula,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: Site {
                unit: quotient.name.clone(),
                path: Vec::new(),
            },
            reason,
        };
        let normalized = quotient_rows(&self.env.normalize(canonical).map_err(&refused)?);
        let stated = quotient_rows(&self.env.normalize(&held.statement).map_err(&refused)?);
        if canonical_formula(&stated) != canonical_formula(&normalized) {
            return Err(refused(format!(
                "{}'s {kind} obligation is `{canonical}`, and the declaration states `{}`",
                quotient.name, held.statement
            )));
        }
        let Some(signature) = self.env.lemma(&held.lemma) else {
            return Err(refused(format!(
                "{}'s {kind} obligation cites {}, which is no lemma",
                quotient.name, held.lemma
            )));
        };
        if !signature.params.is_empty() || !signature.given.is_empty() {
            return Err(refused(format!(
                "{}'s {kind} obligation cites {}, which takes parameters or premises, and an obligation is a closed statement",
                quotient.name, held.lemma
            )));
        }
        let proved = quotient_rows(&self.env.normalize(&signature.prove).map_err(&refused)?);
        if canonical_formula(&proved) != canonical_formula(&normalized) {
            return Err(refused(format!(
                "{}'s {kind} obligation is `{canonical}`, and {} proves `{}`",
                quotient.name, held.lemma, signature.prove
            )));
        }
        if !self.env.is_proved(&held.lemma) {
            return Err(refused(format!(
                "{}'s {kind} obligation cites {}, which is not proved here, so the obligation is assumed rather than checked",
                quotient.name, held.lemma
            )));
        }
        Ok(())
    }

    fn lemma(&mut self, position: usize, lemma: &Lemma) -> Result<(), Refusal> {
        let site = Site {
            unit: lemma.name.clone(),
            path: Vec::new(),
        };
        let mut declared = BTreeSet::new();
        for param in &lemma.params {
            let name = param.name();
            if !declared.insert(name.to_owned()) {
                return Err(Refusal {
                    site: site.clone(),
                    reason: format!("{name} is a parameter twice, and a name is one thing"),
                });
            }
            if let Some(reason) = block::claimed(&self.env, name) {
                return Err(Refusal {
                    site: site.clone(),
                    reason,
                });
            }
        }
        let mut scope = Scope::default();
        bind_params(&mut scope, &lemma.params, &self.env, &mut self.sorts);
        self.env.open_parameters(&lemma.params);
        self.sorts.forget_applications();
        self.nils = Nils::default();
        let checked = self.lemma_body(lemma, scope.clone(), site.clone());
        self.env.close_parameters();
        // A `nil` is emitted as `[]` at a `List α` the declaration writes, so its element sort has to
        // be pinned by the declaration by the time its last statement is read.
        let checked = checked.and_then(|()| {
            self.nils.demand(&mut self.sorts).map_err(|reason| Refusal {
                site: site.clone(),
                reason,
            })
        });
        if checked.is_ok() {
            let parameters = self.parameters(lemma, &scope);
            self.resolved.insert(position, parameters);
            if matches!(lemma.body, LemmaBody::Proof(_)) {
                self.env.mark_proved(&lemma.name);
            }
        }
        checked
    }

    /// What the walk resolved for each parameter, read once the body is replayed: a value's sort is
    /// the one the parameters were bound to, and a predicate's is the sorts it was applied at.
    fn parameters(&mut self, lemma: &Lemma, scope: &Scope) -> Vec<Parameter> {
        let applied = self.sorts.applications().to_vec();
        let mut parameters = Vec::new();
        for param in &lemma.params {
            let resolved = match param {
                Param::Value { name, .. } => {
                    let bound = scope
                        .sort(name)
                        .cloned()
                        .expect("bind_params binds every value parameter");
                    Resolved::Value(self.sorts.settle(&bound))
                }
                Param::Predicate { name, .. } => {
                    let mut sorts: Vec<Vec<Sort>> = Vec::new();
                    for (at, arguments) in &applied {
                        if at != name {
                            continue;
                        }
                        let arguments: Vec<Sort> = arguments
                            .iter()
                            .map(|sort| self.sorts.settle(sort))
                            .collect();
                        if !sorts.contains(&arguments) {
                            sorts.push(arguments);
                        }
                    }
                    if sorts.is_empty() {
                        Resolved::Unapplied
                    } else {
                        Resolved::Predicate(sorts)
                    }
                }
            };
            parameters.push(Parameter {
                name: param.name().to_owned(),
                resolved,
            });
        }
        parameters
    }

    fn lemma_body(&mut self, lemma: &Lemma, scope: Scope, site: Site) -> Result<(), Refusal> {
        let mut visible = BTreeMap::new();
        let mut premises = Vec::new();
        for (index, given) in lemma.given.iter().enumerate() {
            if given.number as usize != index + 1 {
                return Err(Refusal {
                    site: site.clone(),
                    reason: format!("premise {} comes before premise {}", index, given.number),
                });
            }
            let formula = self.statement(&given.formula, &scope, &site)?;
            premises.push(formula.clone());
            visible.insert(given.number, (formula, given.formula.clone()));
        }
        // A premise is a fact the body holds, so a clause whose guard is a formula — the integer's
        // `succ` — is decided by it wherever the body is read.
        self.env.presume(&premises);
        let played = self.lemma_steps(lemma, scope, &site, visible);
        self.env.unpresume();
        played
    }

    fn lemma_steps(
        &mut self,
        lemma: &Lemma,
        scope: Scope,
        site: &Site,
        visible: BTreeMap<u32, (Formula, Formula)>,
    ) -> Result<(), Refusal> {
        let site = site.clone();
        let mut next = lemma.given.len() as u32 + 1;
        let goal = self.statement(&lemma.prove, &scope, &site)?;
        let proof = match &lemma.body {
            // An import is attributed, not asserted: the kernel settles the shape and never that the
            // statement is the one the source names, so fidelity is the author's claim.
            LemmaBody::Import(_) => return Ok(()),
            // An axiom is taken as true: its statement is settled above and nothing is replayed.
            LemmaBody::Axiom => return Ok(()),
            LemmaBody::Both { .. } => {
                return Err(Refusal {
                    site,
                    reason: format!(
                        "{} carries both a proof and a source, and a lemma is one or the other",
                        lemma.name
                    ),
                });
            }
            LemmaBody::Proof(proof) => proof,
        };
        let mut frame = Frame::new(scope, visible);
        self.replay(proof, &mut frame, &mut next, &site)?;
        let reached = frame.reached().cloned().ok_or_else(|| Refusal {
            site: site.clone(),
            reason: "the proof has no steps".to_owned(),
        })?;
        if crate::subst::canonical_formula(&reached) != crate::subst::canonical_formula(&goal) {
            return Err(Refusal {
                site,
                reason: format!("the proof ends at `{reached}`, and the lemma states `{goal}`"),
            });
        }
        Ok(())
    }

    /// A declaration's own statement: a `given:` line, or the `prove:` line. Nothing outside the
    /// declaration decides what it says, so a binder that repeats a name the declaration already binds
    /// there captures it silently, and the line reads other than it means.
    fn statement(
        &mut self,
        formula: &Formula,
        scope: &Scope,
        site: &Site,
    ) -> Result<Formula, Refusal> {
        self.settled(formula, scope, site, Some(scope))
    }

    /// A step's statement names its binders after the statement it instantiates: a citation of a
    /// quantified lemma must spell that lemma's binders, since one renamed from an argument's name
    /// freshens to a name no surface writes. So only the statement's own binders are read here.
    fn step_statement(
        &mut self,
        formula: &Formula,
        scope: &Scope,
        site: &Site,
    ) -> Result<Formula, Refusal> {
        self.settled(formula, scope, site, None)
    }

    /// The statement, refused when a binder shadows a name it may not, with the scope `declared` reads
    /// (see `shadowing`) and elaborated in `scope`.
    fn settled(
        &mut self,
        formula: &Formula,
        scope: &Scope,
        site: &Site,
        declared: Option<&Scope>,
    ) -> Result<Formula, Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        if let Some(reason) = shadowing(formula, &self.env, declared) {
            return Err(refused(reason));
        }
        self.elaborate(formula, scope).map_err(refused)
    }

    /// The formula unfolded, sort-checked, its keywords written, its `nil`s taken at the one
    /// element sort the declaration writes, and reduced.
    fn elaborate(&mut self, formula: &Formula, scope: &Scope) -> Result<Formula, String> {
        let Self {
            env, sorts, nils, ..
        } = self;
        elaborate(formula, scope, env, sorts, nils)
    }

    /// The term unfolded, sort-checked, its keywords elaborated, and reduced, as `elaborate`.
    fn elaborate_term(&mut self, term: &Term, scope: &Scope) -> Result<Term, String> {
        Ok(self.elaborated_term(term, scope)?.0)
    }

    /// The same term, with the sort the elaboration resolved for it.
    fn elaborated_term(&mut self, term: &Term, scope: &Scope) -> Result<(Term, Sort), String> {
        let term = crate::reduce::collapse_nth_nil_term(term);
        let shallow = self.env.normalize_term_shallow(&term)?;
        let mut recorded = Recorded::default();
        let sort = sort_of(&shallow, scope, &self.env, &mut self.sorts, &mut recorded)?;
        let written = if self.env.notated() {
            crate::notations::term(&shallow, &self.env, &mut self.sorts, &recorded)?
        } else {
            shallow
        };
        Ok((self.env.normalize_term(&written)?, sort))
    }

    fn replay(
        &mut self,
        proof: &Proof,
        frame: &mut Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        self.env.open_scope();
        let played = self
            .definition_list(&proof.locals, frame, site)
            .and_then(|()| self.play(&proof.steps, frame, next, site));
        self.env.close_scope();
        played
    }

    /// A proof's local names: macros, scoped to the block that declares them.
    fn definition_list(
        &mut self,
        locals: &[Def],
        frame: &Frame,
        site: &Site,
    ) -> Result<(), Refusal> {
        for local in locals {
            self.definition(local, &frame.scope, site)?;
        }
        Ok(())
    }

    fn definition(&mut self, def: &Def, outer: &Scope, site: &Site) -> Result<(), Refusal> {
        define(&mut self.env, def, outer, &mut self.sorts, &mut Quiet).map_err(|reason| Refusal {
            site: site.clone(),
            reason,
        })
    }

    fn play(
        &mut self,
        steps: &[Step],
        frame: &mut Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        for step in steps {
            let here = Site {
                unit: site.unit.clone(),
                path: {
                    let mut path = site.path.clone();
                    path.push(step.number);
                    path
                },
            };
            if step.number != *next {
                return Err(Refusal {
                    site: here,
                    reason: format!(
                        "step {number} comes where step {} belongs",
                        *next,
                        number = step.number
                    ),
                });
            }
            *next += 1;
            // The clause a definition's equation picks is decided by the hypotheses in force, which
            // are the declaration's premises and the assumptions of the blocks around this step.
            self.env.presume(frame.assumed());
            let statement = self.step_statement(&step.statement, &frame.scope, &here)?;
            self.justify(step, &statement, frame, next, &here)?;
            frame.see(step.number, statement.clone(), step.statement.clone());
            frame.hold(statement);
        }
        Ok(())
    }

    fn justify(
        &mut self,
        step: &Step,
        statement: &Formula,
        frame: &Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let gated = match &step.justification {
            Justification::Cite { .. } | Justification::Invoked { .. } => None,
            Justification::Rule {
                rule, refs, terms, ..
            } => Some((*rule, terms.as_slice(), refs.as_slice())),
            Justification::Block { rule, refs, .. } => {
                Some((*rule, &[] as &[Term], refs.as_slice()))
            }
        };
        if let Some((rule, terms, refs)) = gated {
            self.read_by_primitive(rule, terms, refs, statement, frame)
                .map_err(refused)?;
        }
        if let (
            Justification::Rule {
                rule: Rule::DataInduction,
                ..
            },
            Formula::All(bind),
        ) = (&step.justification, statement)
        {
            // The rule is stated at the element sort its conclusion names, so every `nil` is one
            // instantiation of that sort; a conclusion over any other sort is refused and notes nothing.
            let Self {
                env, sorts, nils, ..
            } = self;
            if let Ok(element) = crate::env::induction_element(&bind.set, &frame.scope, env, sorts)
            {
                nils.note(sorts, &element);
            }
        }
        match &step.justification {
            Justification::Cite {
                lemma,
                refs,
                arguments,
            } => self.cite(lemma, refs, arguments, statement, frame, site),
            Justification::Block { rule, .. } => {
                self.block_rule(*rule, step, statement, frame, next, site)
            }
            Justification::Invoked { primitive, refs } => {
                self.invoked(primitive, refs, statement, frame, site)
            }
            Justification::Rule { rule, .. } => self
                .plain_rule(*rule, step, statement, frame)
                .map_err(refused),
        }
    }

    /// A step that names the primitive it reads instead of a rule: the sorts it may read are gated as
    /// a rule's are, and the fragment the primitive declares decides the rest.
    fn invoked(
        &mut self,
        primitive: &PrimitiveId,
        refs: &[Ref],
        statement: &Formula,
        frame: &Frame,
        site: &Site,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let found = crate::primitives::Primitive::of_id(primitive)
            .ok_or_else(|| refused(format!("no primitive is invoked as `{primitive}`")))?;
        let name = primitive.to_string();
        self.read_by(found, &name, &[], refs, statement, frame)
            .map_err(refused)?;
        let premises: Vec<Formula> = refs
            .iter()
            .map(|reference| frame.fact(reference).cloned())
            .collect::<Result<_, _>>()
            .map_err(refused)?;
        let decided = match found {
            crate::primitives::Primitive::Nlinarith => {
                let mut filled = Filled::default();
                for formula in premises.iter().chain(std::iter::once(statement)) {
                    well_sorted(
                        formula,
                        &frame.scope,
                        &self.env,
                        &mut self.sorts,
                        &mut filled,
                    )
                    .map_err(refused)?;
                }
                crate::nlinarith::read(&premises, statement)
                    .and_then(|step| crate::nlinarith::gate(&step, &filled.at))
            }
            other => Err(format!(
                "`{primitive}` is no primitive this kernel invokes: {other:?}"
            )),
        };
        decided.map_err(refused)
    }
    /// Every plain rule reads resolved premises, unfolded terms and unfolded arguments, and the
    /// citation as the step wrote it; a hole and a name stand as written, since neither is a term.
    fn plain_rule(
        &mut self,
        rule: Rule,
        step: &Step,
        statement: &Formula,
        frame: &Frame,
    ) -> Result<(), String> {
        let Justification::Rule {
            refs,
            terms,
            arguments,
            ..
        } = &step.justification
        else {
            return Err(format!(
                "{rule} is no plain rule, and this step carries another"
            ));
        };
        let written: Vec<Formula> = refs
            .iter()
            .map(|reference| frame.written(reference).cloned())
            .collect::<Result<_, _>>()?;
        let premises: Vec<Formula> = refs
            .iter()
            .map(|reference| frame.fact(reference).cloned())
            .collect::<Result<_, _>>()?;
        let terms: Vec<Term> = terms
            .iter()
            .map(|term| self.elaborate_term(term, &frame.scope))
            .collect::<Result<_, _>>()?;
        let arguments: Vec<Argument> = arguments
            .iter()
            .map(|argument| {
                // A name is what the line wrote, not a term: the kernel looks the declaration up.
                if argument.hole().is_some() || rule.takes_names() {
                    return Ok(argument.clone());
                }
                let value = match &argument.value {
                    Value::Term(term) => Value::Term(self.elaborate_term(term, &frame.scope)?),
                    Value::Formula(formula) => Value::Formula(self.env.normalize(formula)?),
                };
                Ok(Argument {
                    param: argument.param.clone(),
                    value,
                })
            })
            .collect::<Result<_, String>>()?;
        let facts = rules::Facts::new(
            rule,
            &premises,
            &terms,
            &arguments,
            &self.env,
            &frame.scope,
            &self.sorts,
        )
        .written(&written, &step.statement);
        rules::check(&facts, statement)
    }

    /// No primitive reads a sort its declaration does not name. The registry is the authority: a rule
    /// naming a primitive's id is gated by the sorts that primitive declares, whichever dispatcher
    /// runs it, so a rule added with a primitive is gated without anything here naming it.
    fn read_by_primitive(
        &mut self,
        rule: Rule,
        terms: &[Term],
        refs: &[Ref],
        statement: &Formula,
        frame: &Frame,
    ) -> Result<(), String> {
        let Some(primitive) = crate::primitives::Primitive::reads(rule) else {
            return Ok(());
        };
        self.read_by(primitive, rule.spelling(), terms, refs, statement, frame)
    }

    /// The gate one primitive reads, named as the step spelled it: a rule's spelling, or the id a step
    /// invokes.
    fn read_by(
        &mut self,
        primitive: crate::primitives::Primitive,
        name: &str,
        terms: &[Term],
        refs: &[Ref],
        statement: &Formula,
        frame: &Frame,
    ) -> Result<(), String> {
        let declared = primitive.sorts();
        for term in terms {
            let term = self.env.normalize_term(term)?;
            self.read_term(name, &declared, &term, &frame.scope)?;
        }
        for reference in refs {
            let premise = frame.fact(reference)?.clone();
            self.read_formula(name, &declared, &premise, &frame.scope)?;
        }
        self.read_formula(name, &declared, statement, &frame.scope)
    }

    /// A term is one the primitive reads when its sort is what the declaration names, or a sort the
    /// tower embeds into it, or the element sort of a declared set; a sort that walks `Real` only
    /// where the declaration names it.
    fn read_sort(
        &mut self,
        name: &str,
        declared: &[Sort],
        term: &Term,
        scope: &Scope,
    ) -> Result<(), String> {
        let found = sort_of(term, scope, &self.env, &mut self.sorts, &mut Quiet)?;
        let found = self.sorts.find(&found);
        if reads(&mut self.sorts, &found, declared) {
            return Ok(());
        }
        if found == Sort::Real {
            return Err(format!(
                "{name} does not read Real: a real is the ring oracle's to decide"
            ));
        }
        if found == Sort::Any {
            return Err(format!(
                "{name} does not read Any: an opaque sort is for stating, not deciding"
            ));
        }
        if let Sort::Opaque(carrier) = &found {
            return Err(format!(
                "{name} does not read {carrier}: an opaque sort is for stating, not deciding"
            ));
        }
        let names: Vec<String> = declared.iter().map(ToString::to_string).collect();
        Err(format!(
            "{name} reads {}, and {term} is a {found}",
            names.join(", ")
        ))
    }

    fn read_term(
        &mut self,
        name: &str,
        declared: &[Sort],
        term: &Term,
        scope: &Scope,
    ) -> Result<(), String> {
        self.read_sort(name, declared, term, scope)?;
        match term {
            Term::Add(a, b)
            | Term::Sub(a, b)
            | Term::Mul(a, b)
            | Term::Union(a, b)
            | Term::Inter(a, b) => {
                self.read_term(name, declared, a, scope)?;
                self.read_term(name, declared, b, scope)
            }
            Term::Power(inner) => self.read_term(name, declared, inner, scope),
            Term::Universe(inner) => self.read_term(name, declared, inner, scope),
            Term::SUnion(inner) => self.read_term(name, declared, inner, scope),
            Term::PairSet(left, right) => {
                self.read_term(name, declared, left, scope)?;
                self.read_term(name, declared, right, scope)
            }
            Term::Pair(left, right) => {
                self.read_term(name, declared, left, scope)?;
                self.read_term(name, declared, right, scope)
            }
            Term::Call(_, args) | Term::Apply(_, args) => {
                for argument in args {
                    self.read_term(name, declared, argument, scope)?;
                }
                Ok(())
            }
            Term::Comprehend(bind) => {
                self.read_term(name, declared, &bind.set, scope)?;
                let element = self.element_sort(&bind.set, scope)?;
                let mut inner = scope.clone();
                inner.bind(bind.var.clone(), element);
                self.read_formula(name, declared, &bind.body, &inner)
            }
            Term::Var(_)
            | Term::Int(_)
            | Term::Rat(_)
            | Term::Imag(_)
            | Term::Ints
            | Term::Rats
            | Term::Reals
            | Term::Complexes
            | Term::Any
            | Term::Opaque(_)
            | Term::Empty
            | Term::Seq(_)
            | Term::Nil => Ok(()),
            Term::Cons(head, tail) | Term::Append(head, tail) => {
                self.read_term(name, declared, head, scope)?;
                self.read_term(name, declared, tail, scope)
            }
            Term::Nth(list, index, fallback) => {
                self.read_term(name, declared, list, scope)?;
                self.read_term(name, declared, index, scope)?;
                self.read_term(name, declared, fallback, scope)
            }
            Term::Repeat(head, count) => {
                self.read_term(name, declared, head, scope)?;
                self.read_term(name, declared, count, scope)
            }
            Term::Gfold(carrier, op, identity, sequence) => {
                self.read_term(name, declared, carrier, scope)?;
                self.read_term(name, declared, op, scope)?;
                self.read_term(name, declared, identity, scope)?;
                self.read_term(name, declared, sequence, scope)
            }
            Term::Powers(carrier, op, identity, head, count) => {
                self.read_term(name, declared, carrier, scope)?;
                self.read_term(name, declared, op, scope)?;
                self.read_term(name, declared, identity, scope)?;
                self.read_term(name, declared, head, scope)?;
                self.read_term(name, declared, count, scope)
            }
            Term::OfFn(count, index) => {
                self.read_term(name, declared, count, scope)?;
                let mut inner = scope.clone();
                inner.bind(index.var.clone(), Sort::Int);
                self.read_term(name, declared, &index.body, &inner)
            }
            Term::Filter(sequence, entry) => {
                self.read_term(name, declared, sequence, scope)?;
                let sort = sort_of(sequence, scope, &self.env, &mut self.sorts, &mut Quiet)?;
                let element = self.sorts.as_seq(&sort)?;
                let mut inner = scope.clone();
                inner.bind(entry.var.clone(), self.sorts.find(&element));
                self.read_formula(name, declared, &entry.body, &inner)
            }
            Term::The(described, fallback) => {
                let mut inner = scope.clone();
                let sort = self.sorts.fresh();
                inner.bind(described.var.clone(), sort);
                self.read_formula(name, declared, &described.body, &inner)?;
                self.read_term(name, declared, fallback, scope)
            }
            Term::Cond(condition, first, second) => {
                self.read_formula(name, declared, condition, scope)?;
                self.read_term(name, declared, first, scope)?;
                self.read_term(name, declared, second, scope)
            }
            Term::Fold(sequence, identity, bind) => {
                self.read_term(name, declared, sequence, scope)?;
                self.read_term(name, declared, identity, scope)?;
                let container = sort_of(sequence, scope, &self.env, &mut self.sorts, &mut Quiet)?;
                let element = match self.sorts.find(&container) {
                    Sort::Seq(element) => self.sorts.find(&element),
                    Sort::Opaque(sort)
                        if self
                            .env
                            .datatype(&sort)
                            .and_then(ast::Data::fold_shape)
                            .is_some() =>
                    {
                        self.sorts.fresh()
                    }
                    Sort::Indexed(sort, _, _)
                        if self
                            .env
                            .datatype(&sort)
                            .and_then(ast::Data::fold_shape)
                            .is_some() =>
                    {
                        let parameter = self
                            .env
                            .datatype(&sort)
                            .and_then(ast::Data::fold_shape)
                            .expect("the branch read the shape")
                            .parameter;
                        Sort::Opaque(parameter)
                    }
                    found => {
                        return Err(format!(
                            "fold reads {found}, and {found} is no declared container"
                        ));
                    }
                };
                let result = sort_of(identity, scope, &self.env, &mut self.sorts, &mut Quiet)?;
                let mut inner = scope.clone();
                inner.bind(bind.entry.clone(), element);
                inner.bind(bind.acc.clone(), result);
                self.read_term(name, declared, &bind.body, &inner)
            }
            Term::Product(inner) | Term::Length(inner) => {
                self.read_term(name, declared, inner, scope)
            }
            Term::Match(scrutinee, arms) => {
                self.read_term(name, declared, scrutinee, scope)?;
                let sort = sort_of(scrutinee, scope, &self.env, &mut self.sorts, &mut Quiet)?;
                let clauses = self.env.match_clauses(&sort, &mut self.sorts)?;
                for arm in arms {
                    if clauses.position(&arm.constructor).is_none() {
                        continue;
                    }
                    let mut inner = scope.clone();
                    for (binder, sort_name) in crate::env::pattern::bindings_of_arm(
                        self.env.datatypes(),
                        &clauses,
                        &arm.constructor,
                        &arm.patterns,
                    )? {
                        inner.bind(binder, self.env.sort_of_name(&sort_name));
                    }
                    self.read_term(name, declared, &arm.term, &inner)?;
                }
                Ok(())
            }
            Term::Let(bind) => {
                let value = sort_of(&bind.value, scope, &self.env, &mut self.sorts, &mut Quiet)?;
                let value = self.sorts.find(&value);
                let bindings =
                    self.env
                        .let_pattern_bindings(&value, &bind.pattern, &mut self.sorts)?;
                let mut inner = scope.clone();
                for (binder, sort) in bindings {
                    inner.bind(binder, sort);
                }
                self.read_term(name, declared, &bind.body, &inner)
            }
            Term::Absurd => Ok(()),
        }
    }

    fn read_formula(
        &mut self,
        name: &str,
        declared: &[Sort],
        formula: &Formula,
        scope: &Scope,
    ) -> Result<(), String> {
        match formula {
            Formula::Atom(atom) => match atom {
                Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
                    self.read_term(name, declared, a, scope)?;
                    self.read_term(name, declared, b, scope)
                }
                Atom::Call(_, args) => {
                    for argument in args {
                        self.read_term(name, declared, argument, scope)?;
                    }
                    Ok(())
                }
                Atom::Falsum => Ok(()),
            },
            Formula::Not(inner) => self.read_formula(name, declared, inner, scope),
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
                self.read_formula(name, declared, a, scope)?;
                self.read_formula(name, declared, b, scope)
            }
            Formula::All(bind) | Formula::Some(bind) => {
                self.read_term(name, declared, &bind.set, scope)?;
                let element = self.element_sort(&bind.set, scope)?;
                let mut inner = scope.clone();
                inner.bind(bind.var.clone(), element);
                self.read_formula(name, declared, &bind.body, &inner)
            }
            Formula::Let(bind) => {
                let value = sort_of(&bind.value, scope, &self.env, &mut self.sorts, &mut Quiet)?;
                let value = self.sorts.find(&value);
                let bindings =
                    self.env
                        .let_pattern_bindings(&value, &bind.pattern, &mut self.sorts)?;
                let mut inner = scope.clone();
                for (binder, sort) in bindings {
                    inner.bind(binder, sort);
                }
                self.read_formula(name, declared, &bind.body, &inner)
            }
        }
    }

    /// The element sort of a set term, for the variable a quantifier or a comprehension binds.
    fn element_sort(&mut self, set: &Term, scope: &Scope) -> Result<Sort, String> {
        let sort = sort_of(set, scope, &self.env, &mut self.sorts, &mut Quiet)?;
        self.sorts.as_set(&sort)
    }

    /// A block rule fixes what each nested proof opens with and where it ends.
    fn block_rule(
        &mut self,
        rule: Rule,
        step: &Step,
        statement: &Formula,
        frame: &Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        let (refs, blocks, arguments) = match &step.justification {
            Justification::Block {
                refs,
                blocks,
                arguments,
                ..
            } => (refs.as_slice(), blocks.as_slice(), arguments.as_slice()),
            _ => {
                return Err(Refusal {
                    site: site.clone(),
                    reason: format!("{rule} reads a nested proof"),
                });
            }
        };
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        if !arguments.is_empty() && !rule.takes_arguments() {
            return Err(refused(rules::arguments_refused(rule, arguments.len())));
        }
        let cited = match (rule.cites(), refs) {
            (false, []) => None,
            (false, _) => {
                return Err(refused(format!(
                    "{rule} takes nothing but a block, and this line names {}",
                    refs.len()
                )));
            }
            (true, [one]) => Some(frame.fact(one).map_err(refused)?.clone()),
            (true, _) => {
                return Err(refused(format!(
                    "{rule} names the fact it eliminates, and this line names {}",
                    refs.len()
                )));
            }
        };
        let openings = block::expectations(rule, statement).map_err(refused)?;
        let conclusion = block::conclusion(rule, statement).map_err(refused)?;
        if openings.len() != blocks.len() {
            return Err(refused(format!(
                "{rule} reads {count} nested proof(s), and {here} are here",
                count = openings.len(),
                here = blocks.len()
            )));
        }
        for (block, expectation) in blocks.iter().zip(openings) {
            self.nested(
                block,
                frame,
                &Opening {
                    expectation: &expectation,
                    cited: cited.clone(),
                    conclusion: conclusion.clone(),
                },
                next,
                site,
            )?;
        }
        Ok(())
    }

    /// Replay a block: its first line states what the block assumes, and its last line states what
    /// the block concludes.
    fn nested(
        &mut self,
        block: &Proof,
        frame: &Frame,
        opening: &Opening,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        self.env.open_scope();
        let nested = self.nested_scoped(block, frame, opening, next, site);
        self.env.close_scope();
        nested
    }

    fn nested_scoped(
        &mut self,
        block: &Proof,
        frame: &Frame,
        opening: &Opening,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        let Opening {
            expectation,
            cited: parent,
            conclusion,
        } = opening;
        self.definition_list(&block.locals, frame, site)?;
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let Some(first) = block.steps.first() else {
            return Err(refused("the nested proof has no steps".to_owned()));
        };
        if first.number != *next {
            return Err(refused(format!(
                "the block opens at {number}, where {next} belongs",
                number = first.number
            )));
        }
        let (rule, refs, arguments) = match &first.justification {
            Justification::Rule {
                rule,
                refs,
                arguments,
                ..
            } => (*rule, refs.as_slice(), arguments.as_slice()),
            _ => {
                return Err(refused(format!(
                    "the block opens with `{}`, which takes no nested proof",
                    expectation.rule()
                )));
            }
        };
        if !arguments.is_empty() && !rule.takes_arguments() {
            return Err(refused(rules::arguments_refused(rule, arguments.len())));
        }
        if rule != expectation.rule() {
            return Err(refused(format!(
                "the block opens on `{}`, and this line says `{rule}`",
                expectation.rule()
            )));
        }
        let named = match (expectation.cites(), refs) {
            (false, []) => None,
            (false, _) => {
                return Err(refused(format!(
                    "`{}` takes the assumption from the enclosing step, and this line names {}",
                    expectation.rule(),
                    refs.len()
                )));
            }
            (true, [one]) => Some(frame.fact(one).map_err(refused)?.clone()),
            (true, _) => {
                return Err(refused(format!(
                    "`{}` names the fact it eliminates, and this line names {}",
                    expectation.rule(),
                    refs.len()
                )));
            }
        };
        if let (Some(held), Some(opening)) = (parent.as_ref(), &named)
            && held != opening
        {
            return Err(refused(format!(
                "the step eliminates `{held}`, and this line names `{opening}`"
            )));
        }
        let Opened { scope, assumption } = block::open(
            expectation,
            named.as_ref(),
            conclusion,
            &first.statement,
            frame.outer(),
            &self.env,
            &mut self.sorts,
        )
        .map_err(refused)?;
        let statement = self.step_statement(&first.statement, &scope, site)?;
        self.same(&assumption, &statement, "what the block assumes")
            .map_err(refused)?;
        *next += 1;
        let mut child = frame.branch(scope, first.number, statement, first.statement.clone());
        self.play(&block.steps[1..], &mut child, next, site)?;
        let reached = child.reached().cloned().ok_or_else(|| Refusal {
            site: site.clone(),
            reason: "the nested proof has no steps".to_owned(),
        })?;
        self.same(&reached, conclusion, "what the block concludes")
            .map_err(refused)
    }

    /// A narrowed argument read at the declared sort in one formula, or nothing when the formula
    /// does not name it: the elaboration recorded each relation's sort with the names that sort is
    /// the sort of, so the sorts the argument fills are the ones it recorded for it.
    fn read_at(
        &mut self,
        narrowed: &Narrowed,
        formula: &Formula,
        scope: &Scope,
        place: &str,
        refused: &impl Fn(String) -> Refusal,
    ) -> Result<(), Refusal> {
        let shallow = self.env.normalize_shallow(formula).map_err(refused)?;
        let argument = &narrowed.argument;
        if !argument.is_empty() && free_vars(&shallow).is_disjoint(argument) {
            return Ok(());
        }
        let mut filled = Filled {
            argument: argument.clone(),
            at: Vec::new(),
        };
        well_sorted(&shallow, scope, &self.env, &mut self.sorts, &mut filled).map_err(refused)?;
        let at: Vec<Sort> = filled.at.iter().map(|sort| self.sorts.find(sort)).collect();
        let Narrowed {
            lemma,
            name,
            declared,
            found,
            ..
        } = narrowed;
        let narrowed = |tail: String| {
            refused(format!(
                "{lemma}'s parameter {name} is declared {declared}, and the argument is {found}: a \
                 narrowed argument is read at {declared}, so {place} has to be at that sort, and \
                 {tail}"
            ))
        };
        let one = at.len() == 1;
        match at.first() {
            None => Err(narrowed("it names no comparison".to_owned())),
            Some(_) => {
                for sort in &at {
                    self.sorts.unify(declared, sort).map_err(|_| {
                        narrowed(if one {
                            format!("it is {sort}")
                        } else {
                            format!("one it fills is {sort}")
                        })
                    })?;
                }
                Ok(())
            }
        }
    }

    /// The premises the narrowed argument fills, each read at the declared sort where it is.
    fn premises_at(
        &mut self,
        narrowed: &Narrowed,
        given: &[Formula],
        scope: &Scope,
        refused: &impl Fn(String) -> Refusal,
    ) -> Result<(), Refusal> {
        for (index, premise) in given.iter().enumerate() {
            self.read_at(
                narrowed,
                premise,
                scope,
                &format!("premise {}", index + 1),
                refused,
            )?;
        }
        Ok(())
    }

    /// A declared sort unifies with the argument's or refuses it; a scheme binds what it supplies.
    fn cite(
        &mut self,
        lemma: &str,
        refs: &[Ref],
        arguments: &[ast::Argument],
        statement: &Formula,
        frame: &Frame,
        site: &Site,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let Some(signature) = self.env.lemma(lemma).cloned() else {
            return Err(refused(format!("{lemma} is not a lemma")));
        };
        let Signature {
            given,
            prove,
            params,
            parameters,
        } = signature;
        let mut values = Vec::with_capacity(arguments.len());
        let mut sort_bindings: BTreeMap<Name, Sort> = BTreeMap::new();
        // A parameter cited narrower than it declares, for `premises_at` once the premises elaborate.
        let mut narrowed: Vec<Narrowed> = Vec::new();
        for supplied in ast::supplied(lemma, &params, arguments).map_err(refused)? {
            let argument = supplied.argument;
            let param = supplied.param;
            let value = match param {
                ast::Param::Value { .. } => match self.env.value_as_term(&argument.value) {
                    Some(term) => ast::Value::Term(term),
                    None => argument.value.clone(),
                },
                ast::Param::Predicate { .. } => argument.value.clone(),
            };
            match (param, value) {
                (ast::Param::Value { name, sort }, ast::Value::Term(term)) => {
                    if let Some(declared) = sort {
                        let declared = self.env.sort_of_name(declared);
                        let (written, found) =
                            self.elaborated_term(&term, &frame.scope).map_err(refused)?;
                        let found = self.sorts.find(&found);
                        if !parameters.is_empty() {
                            crate::function::match_formal(
                                &declared,
                                &found,
                                &parameters,
                                &mut sort_bindings,
                                &mut self.sorts,
                            )
                            .map_err(|_| {
                                refused(format!(
                                    "{lemma}'s parameter {name} is declared {declared}, and the \
                                     argument is {found}"
                                ))
                            })?;
                        } else if !found.at_most(&declared) {
                            self.sorts.unify(&declared, &found).map_err(|_| {
                                refused(format!(
                                    "{lemma}'s parameter {name} is declared {declared}, and the \
                                     argument is {found}"
                                ))
                            })?;
                        } else if self.sorts.find(&declared) != found {
                            let binding = Narrowed {
                                lemma: lemma.to_owned(),
                                name: name.clone(),
                                declared: declared.clone(),
                                found: found.clone(),
                                argument: free_vars_term(&written),
                            };
                            self.read_at(&binding, statement, &frame.scope, "the step", &refused)?;
                            narrowed.push(binding);
                        }
                    }
                    values.push((name.as_str(), Instantiation::Value(term)));
                }
                (ast::Param::Predicate { name, arity }, ast::Value::Formula(body)) => {
                    let defined = |nom: &str| self.env.declares(nom);
                    let holes = predicate_holes(
                        name,
                        *arity,
                        &body,
                        &frame.scope.names(),
                        &defined,
                        &supplied.holes,
                    )
                    .map_err(refused)?;
                    values.push((name.as_str(), Instantiation::Predicate { holes, body }));
                }
                _ => return Err(refused(format!("{} has the wrong kind", argument.param))),
            }
        }
        for parameter in &parameters {
            let determined = sort_bindings
                .get(parameter)
                .map(|sort| !matches!(self.sorts.find(sort), Sort::Var(_)))
                .unwrap_or(false);
            if !determined {
                return Err(refused(format!(
                    "{lemma} is declared over `{parameter}`, and no argument of this citation \
                     fixes it: write the argument whose sort is {parameter}'s"
                )));
            }
        }
        let mut fresh = Fresh::default();
        let declared = self.env.datatypes().declared_parameters();
        let given = given
            .iter()
            .map(|formula| instantiate(formula, &values, &mut fresh))
            .map(|formula| {
                formula.map(|formula| {
                    crate::scheme::read_formula(&formula, &parameters, &sort_bindings, &declared)
                })
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(refused)?;
        let prove = instantiate(&prove, &values, &mut fresh)
            .map(|formula| {
                crate::scheme::read_formula(&formula, &parameters, &sort_bindings, &declared)
            })
            .map_err(refused)?;
        let scope = frame.scope.clone();
        let given = given
            .iter()
            .map(|formula| self.elaborate(formula, &scope))
            .collect::<Result<Vec<_>, _>>()
            .map_err(refused)?;
        let prove = self.elaborate(&prove, &scope).map_err(refused)?;
        for narrowed in &narrowed {
            self.premises_at(narrowed, &given, &scope, &refused)?;
        }
        for (reference, expected) in refs.iter().zip(&given) {
            let fact = frame.fact(reference).map_err(refused)?.clone();
            self.same(expected, &fact, "the premise the citation needs")
                .map_err(refused)?;
        }
        if refs.len() != given.len() {
            return Err(refused(format!(
                "{lemma} needs {} premises, and {} were cited",
                given.len(),
                refs.len()
            )));
        }
        self.same(&prove, statement, "the lemma's conclusion")
            .map_err(refused)
    }

    /// Whether two statements are one: after unfolding and reduction, and up to the names they bind
    /// as `rules::same` compares them, since an unfolding freshens a binder it would be captured by.
    /// The sorts are not read back, since each side carries the ones its own context fixed.
    fn same(&self, left: &Formula, right: &Formula, what: &str) -> Result<(), String> {
        let left = self.env.normalize(left)?;
        let right = self.env.normalize(right)?;
        if canonical_formula(&left) == canonical_formula(&right) {
            return Ok(());
        }
        Err(format!("{what} is `{left}`, and the step says `{right}`"))
    }
}

/// Whether a primitive declaring `declared` reads a term of this sort: one the tower embeds into a
/// declared sort, or an element of a declared set; and one that walks `Real` only when the
/// declaration names that sort, since only `ring` reads one.
fn reads(sorts: &mut Sorts, found: &Sort, declared: &[Sort]) -> bool {
    if found.has_real() && !declared.contains(found) {
        return false;
    }
    declared.iter().any(|one| {
        sorts.compatible(found, one)
            || found.at_most(one)
            || matches!(one, Sort::Set(element) if sorts.compatible(found, element))
    })
}

/// Declare a symbol: its kind is the whole of what makes it trusted, and its signature is the
/// contract a use must match.
fn declare(env: &mut Env, symbol: &Symbol) -> Result<(), String> {
    env.declare_symbol(symbol)
}

/// Declare a predicate, by the same rule: its kind says *trusted to denote*, its signature says what.
fn declare_predicate(env: &mut Env, predicate: &Predicate) -> Result<(), String> {
    env.declare_predicate(predicate)
}

/// Declare a carrier, by the same rule: ledger never unfolds it, and the `from:` clause names the
/// Lean type that is what it means.
fn declare_opaque(env: &mut Env, opaque: &Opaque) -> Result<(), String> {
    env.declare_opaque(opaque)
}

/// Why a statement may not take a name it already holds, or `None`: `block::claimed` for the names a
/// declaration owns, then a repeat of an enclosing binder's name, and, when `declared` is the scope the
/// line is written in, a repeat of a name that scope binds already. The certificate reads the same check.
pub fn shadowing(formula: &Formula, env: &Env, declared: Option<&Scope>) -> Option<String> {
    walk_shadowing(formula, env, declared, &mut Bound::default()).err()
}

/// The binders a statement has taken on the way to the leaf being walked, each with the binding that
/// took it, so a repeat is refused and told where the name already lives.
#[derive(Default)]
struct Bound(Vec<(String, String)>);

impl Bound {
    /// Whether the binder may take `name`, and why not: a binder above it in this statement already
    /// holds the name, or the scope `declared` reads already binds it. Otherwise the binder keeps the
    /// name for its body alone.
    fn claim(
        &mut self,
        name: &str,
        binding: String,
        declared: Option<&Scope>,
    ) -> Result<(), String> {
        if let Some((_, outer)) = self.0.iter().rev().find(|(bound, _)| bound == name) {
            return Err(format!(
                "{name} is bound by `{outer}`, and cannot also be bound"
            ));
        }
        if declared.is_some_and(|scope| scope.sort(name).is_some()) {
            return Err(format!("{name} is in scope, and cannot also be bound"));
        }
        self.0.push((name.to_owned(), binding));
        Ok(())
    }
}

fn walk_shadowing(
    formula: &Formula,
    env: &Env,
    declared: Option<&Scope>,
    bound: &mut Bound,
) -> Result<(), String> {
    match formula {
        Formula::Atom(Atom::Eq(a, b))
        | Formula::Atom(Atom::Lt(a, b))
        | Formula::Atom(Atom::In(a, b)) => {
            walk_term(a, env, declared, bound)?;
            walk_term(b, env, declared, bound)
        }
        Formula::Atom(Atom::Call(_, args)) => {
            for arg in args {
                walk_term(arg, env, declared, bound)?;
            }
            Ok(())
        }
        Formula::Atom(Atom::Falsum) => Ok(()),
        Formula::Not(inner) => walk_shadowing(inner, env, declared, bound),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            walk_shadowing(a, env, declared, bound)?;
            walk_shadowing(b, env, declared, bound)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            let keyword = match formula {
                Formula::All(_) => "all",
                _ => "some",
            };
            let binding = format!("{keyword} {} in {}", bind.var, bind.set);
            walk_binder(bind, binding, env, declared, bound)
        }
        Formula::Let(bind) => {
            walk_term(&bind.value, env, declared, bound)?;
            let binding = format!("let {} = {}", bind.pattern.text(), bind.value);
            let mut claimed = 0;
            for binder in bind.pattern.binders() {
                if let Some(reason) = block::claimed(env, &binder) {
                    for _ in 0..claimed {
                        bound.0.pop();
                    }
                    return Err(reason);
                }
                if let Err(reason) = bound.claim(&binder, binding.clone(), declared) {
                    for _ in 0..claimed {
                        bound.0.pop();
                    }
                    return Err(reason);
                }
                claimed += 1;
            }
            let held = walk_shadowing(&bind.body, env, declared, bound);
            for _ in 0..claimed {
                bound.0.pop();
            }
            held
        }
    }
}

/// A binder's set is written outside the binder and its body inside: the claim happens between, and
/// the name holds over the body alone.
fn walk_binder(
    bind: &Bind,
    binding: String,
    env: &Env,
    declared: Option<&Scope>,
    bound: &mut Bound,
) -> Result<(), String> {
    walk_term(&bind.set, env, declared, bound)?;
    if let Some(reason) = block::claimed(env, &bind.var) {
        return Err(reason);
    }
    bound.claim(&bind.var, binding, declared)?;
    let held = walk_shadowing(&bind.body, env, declared, bound);
    bound.0.pop();
    held
}

fn walk_term(
    term: &Term,
    env: &Env,
    declared: Option<&Scope>,
    bound: &mut Bound,
) -> Result<(), String> {
    match term {
        Term::Comprehend(bind) => {
            let binding = format!("{} in {}", bind.var, bind.set);
            walk_binder(bind, binding, env, declared, bound)
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for arg in args {
                walk_term(arg, env, declared, bound)?;
            }
            Ok(())
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => {
            walk_term(a, env, declared, bound)?;
            walk_term(b, env, declared, bound)
        }
        Term::Power(inner) => walk_term(inner, env, declared, bound),
        Term::Universe(inner) => walk_term(inner, env, declared, bound),
        Term::SUnion(inner) => walk_term(inner, env, declared, bound),
        Term::PairSet(left, right) => {
            walk_term(left, env, declared, bound)?;
            walk_term(right, env, declared, bound)
        }
        Term::Pair(left, right) => {
            walk_term(left, env, declared, bound)?;
            walk_term(right, env, declared, bound)
        }
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            walk_term(head, env, declared, bound)?;
            walk_term(tail, env, declared, bound)
        }
        Term::Nth(list, index, fallback) => {
            walk_term(list, env, declared, bound)?;
            walk_term(index, env, declared, bound)?;
            walk_term(fallback, env, declared, bound)
        }
        Term::Repeat(head, count) => {
            walk_term(head, env, declared, bound)?;
            walk_term(count, env, declared, bound)
        }
        Term::Gfold(carrier, op, identity, sequence) => {
            walk_term(carrier, env, declared, bound)?;
            walk_term(op, env, declared, bound)?;
            walk_term(identity, env, declared, bound)?;
            walk_term(sequence, env, declared, bound)
        }
        Term::Powers(carrier, op, identity, head, count) => {
            walk_term(carrier, env, declared, bound)?;
            walk_term(op, env, declared, bound)?;
            walk_term(identity, env, declared, bound)?;
            walk_term(head, env, declared, bound)?;
            walk_term(count, env, declared, bound)
        }
        Term::OfFn(count, index) => {
            walk_term(count, env, declared, bound)?;
            let binding = format!("the index of of_fn({count})");
            if let Some(reason) = block::claimed(env, &index.var) {
                return Err(reason);
            }
            bound.claim(&index.var, binding, declared)?;
            let held = walk_term(&index.body, env, declared, bound);
            bound.0.pop();
            held
        }
        Term::Filter(sequence, entry) => {
            walk_term(sequence, env, declared, bound)?;
            let binding = format!("the entry of filter({sequence})");
            if let Some(reason) = block::claimed(env, &entry.var) {
                return Err(reason);
            }
            bound.claim(&entry.var, binding, declared)?;
            let held = walk_shadowing(&entry.body, env, declared, bound);
            bound.0.pop();
            held
        }
        Term::The(described, fallback) => {
            walk_term(fallback, env, declared, bound)?;
            let binding = format!("the value of the({})", described.var);
            if let Some(reason) = block::claimed(env, &described.var) {
                return Err(reason);
            }
            bound.claim(&described.var, binding, declared)?;
            let held = walk_shadowing(&described.body, env, declared, bound);
            bound.0.pop();
            held
        }
        Term::Cond(condition, first, second) => {
            walk_shadowing(condition, env, declared, bound)?;
            walk_term(first, env, declared, bound)?;
            walk_term(second, env, declared, bound)
        }
        Term::Fold(sequence, identity, bind) => {
            walk_term(sequence, env, declared, bound)?;
            walk_term(identity, env, declared, bound)?;
            let binding = format!("the entry of fold({sequence})");
            if let Some(reason) = block::claimed(env, &bind.entry) {
                return Err(reason);
            }
            bound.claim(&bind.entry, binding, declared)?;
            let binding = format!("the accumulator of fold({sequence})");
            if let Some(reason) = block::claimed(env, &bind.acc) {
                bound.0.pop();
                return Err(reason);
            }
            if let Err(reason) = bound.claim(&bind.acc, binding, declared) {
                bound.0.pop();
                return Err(reason);
            }
            let held = walk_term(&bind.body, env, declared, bound);
            bound.0.pop();
            bound.0.pop();
            held
        }
        Term::Match(scrutinee, arms) => {
            walk_term(scrutinee, env, declared, bound)?;
            for arm in arms {
                let binding = format!("the {} arm of match on {scrutinee}", arm.constructor);
                let mut claimed = 0;
                for binder in &arm.binders {
                    if let Some(reason) = block::claimed(env, binder) {
                        for _ in 0..claimed {
                            bound.0.pop();
                        }
                        return Err(reason);
                    }
                    if let Err(reason) = bound.claim(binder, binding.clone(), declared) {
                        for _ in 0..claimed {
                            bound.0.pop();
                        }
                        return Err(reason);
                    }
                    claimed += 1;
                }
                let held = walk_term(&arm.term, env, declared, bound);
                for _ in 0..claimed {
                    bound.0.pop();
                }
                held?;
            }
            Ok(())
        }
        Term::Let(bind) => {
            walk_term(&bind.value, env, declared, bound)?;
            let binding = format!("let {} = {}", bind.pattern.text(), bind.value);
            let mut claimed = 0;
            for binder in bind.pattern.binders() {
                if let Some(reason) = block::claimed(env, &binder) {
                    for _ in 0..claimed {
                        bound.0.pop();
                    }
                    return Err(reason);
                }
                if let Err(reason) = bound.claim(&binder, binding.clone(), declared) {
                    for _ in 0..claimed {
                        bound.0.pop();
                    }
                    return Err(reason);
                }
                claimed += 1;
            }
            let held = walk_term(&bind.body, env, declared, bound);
            for _ in 0..claimed {
                bound.0.pop();
            }
            held
        }
        Term::Product(inner) | Term::Length(inner) => walk_term(inner, env, declared, bound),
        Term::Absurd => Ok(()),
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Seq(_)
        | Term::Nil => Ok(()),
    }
}

/// Read a quotient base sort: every free sort parameter it names must be one of the quotient's own
/// parameters, and every applied sort is a declared sort at its own parameter count.
fn validate_quotient_base(
    name: &str,
    base: &SortName,
    params: &[Name],
    value_params: &[ast::IndexParam],
    env: &Env,
    sorts: &mut Sorts,
) -> Result<(), String> {
    for parameter in env.sort_parameters(std::iter::once(base)) {
        if !params.contains(&parameter) {
            return Err(format!(
                "{name}'s base {base} writes {parameter}, and {parameter} is no parameter of \
                 {name}: a quotient base's open parameters are written before the semicolon"
            ));
        }
    }
    let mut value_scope = Scope::default();
    for parameter in value_params {
        value_scope.bind(parameter.name.clone(), env.sort_of_name(&parameter.sort));
    }
    fn check(
        name: &str,
        base: &SortName,
        sort: &SortName,
        params: &[Name],
        env: &Env,
        sorts: &mut Sorts,
        value_scope: &Scope,
    ) -> Result<(), String> {
        match sort {
            SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
                Ok(())
            }
            SortName::Seq(inner) | SortName::Set(inner) => {
                check(name, base, inner, params, env, sorts, value_scope)
            }
            SortName::Product(left, right) => {
                check(name, base, left, params, env, sorts, value_scope)?;
                check(name, base, right, params, env, sorts, value_scope)
            }
            SortName::Opaque(held) => {
                if let Some(data) = env.datatype(held)
                    && data.term_arity() > 0
                {
                    return Err(format!(
                        "{held} is applied to 0 argument(s), and it takes {}",
                        data.params.len() + data.term_arity()
                    ));
                }
                if let Some(info) = env.quotient(held) {
                    let expected = info.params.len() + info.value_params.len();
                    if expected > 0 {
                        return Err(format!(
                            "{held} is applied to 0 argument(s), and it takes {expected}"
                        ));
                    }
                    return Ok(());
                }
                if params.contains(held) || env.is_carrier(held) || env.datatype(held).is_some() {
                    Ok(())
                } else {
                    Err(format!(
                        "{name}'s base {base} writes {held}, and no sort is declared by {held}"
                    ))
                }
            }
            SortName::Applied(head, arguments) | SortName::Indexed(head, arguments, _) => {
                if params.contains(head) {
                    return Err(format!(
                        "{name}'s base {base} applies {head}, and {head} is a sort parameter, which \
                         takes no argument"
                    ));
                }
                let written_terms = match sort {
                    SortName::Indexed(_, _, terms) => terms.len(),
                    _ => 0,
                };
                if let Some(info) = env.quotient(head) {
                    if arguments.len() != info.params.len() {
                        return Err(format!(
                            "{name}'s base {base} applies {head} to {} sort argument(s), and {head} \
                             takes {}",
                            arguments.len(),
                            info.params.len()
                        ));
                    }
                    let expected = info.params.len() + info.value_params.len();
                    let supplied = arguments.len() + written_terms;
                    if written_terms != info.value_params.len() || supplied != expected {
                        return Err(format!(
                            "{head} is applied to {supplied} argument(s), and it takes {expected}"
                        ));
                    }
                    for argument in arguments {
                        check(name, base, argument, params, env, sorts, value_scope)?;
                    }
                    if let SortName::Indexed(_, _, terms) = sort {
                        let mut local = sorts.clone();
                        for (position, term) in terms.iter().enumerate() {
                            let found = sort_of(term, value_scope, env, &mut local, &mut Quiet)
                                .map_err(|reason| {
                                    format!("{}'s base {base} writes {term}: {reason}", name)
                                })?;
                            let parameter = &info.value_params[position];
                            let expected = env.sort_of_name(&parameter.sort);
                            local.unify(&found, &expected).map_err(|_| {
                                format!(
                                    "{name}'s base {base} writes {term} at {found}, and {head}'s \
                                     parameter {} is written at {}",
                                    parameter.name, parameter.sort
                                )
                            })?;
                        }
                    }
                    return Ok(());
                }
                let Some(data) = env.datatype(head) else {
                    return Err(format!(
                        "{name}'s base {base} applies {head}, and {head} is no declared sort"
                    ));
                };
                if arguments.len() != data.params.len() {
                    return Err(format!(
                        "{name}'s base {base} applies {head} to {} sort argument(s), and {head} \
                         takes {}",
                        arguments.len(),
                        data.params.len()
                    ));
                }
                let expected = data.params.len() + data.term_arity();
                let supplied = arguments.len() + written_terms;
                if supplied != expected {
                    return Err(format!(
                        "{head} is applied to {supplied} argument(s), and it takes {expected}"
                    ));
                }
                for argument in arguments {
                    check(name, base, argument, params, env, sorts, value_scope)?;
                }
                if let SortName::Indexed(_, _, terms) = sort {
                    if terms.len() != data.term_arity() {
                        return Err(format!(
                            "{name}'s base {base} applies {head} to {} value argument(s), and {head} \
                             takes {}",
                            terms.len(),
                            data.term_arity()
                        ));
                    }
                    let mut local = sorts.clone();
                    for (position, term) in terms.iter().enumerate() {
                        let found = sort_of(term, value_scope, env, &mut local, &mut Quiet)
                            .map_err(|reason| {
                                format!("{}'s base {base} writes {term}: {reason}", name)
                            })?;
                        let parameter = data
                            .value_params
                            .get(position)
                            .or_else(|| data.indices.get(position - data.value_params.len()))
                            .expect("the term count matched the declaration");
                        let expected = env.sort_of_name(&parameter.sort);
                        local.unify(&found, &expected).map_err(|_| {
                            format!(
                                "{name}'s base {base} writes {term} at {found}, and {head}'s \
                                 parameter {} is written at {}",
                                parameter.name, parameter.sort
                            )
                        })?;
                    }
                }
                Ok(())
            }
        }
    }
    check(name, base, base, params, env, sorts, &value_scope)
}

/// Row words inside a quotient obligation: `List2(Int)` and `List2(Z)` name one sort constant.
fn quotient_rows(formula: &Formula) -> Formula {
    crate::subst::substitute(formula, "Int", &Term::Ints, &mut Fresh::default())
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use ast::{
        Atom, Bind, Body, Decl, Def, FBind, Formula, Given, Justification, Lemma, LemmaBody,
        Opaque, Param, PrimitiveId, Proof, Ratio, Ref, Rule, SortName, Step, TBind, Term,
    };

    use super::check_file;
    use crate::env::Env;

    /// The carrier a declared opaque sort names, as the set constant it introduces.
    pub(super) fn carrier() -> Term {
        Term::Opaque("Group".to_owned())
    }

    /// The declaration that introduces the carrier the other tests name.
    pub(super) fn declared() -> Decl {
        Decl::Opaque(Opaque {
            name: "Group".to_owned(),
            from: None,
        })
    }

    pub(super) fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    pub(super) fn equals(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    pub(super) fn inside(element: Term, set: Term) -> Formula {
        Formula::Atom(Atom::In(element, set))
    }

    /// A lemma over `a` and `b`, both members of the carrier, whose one step is the rule at
    /// `statement`.
    fn uses(rule: Rule, statement: Formula) -> Decl {
        Decl::Lemma(Lemma {
            name: format!("Uses_{}", rule.spelling()),
            params: vec![
                Param::Value {
                    name: "a".to_owned(),
                    sort: None,
                },
                Param::Value {
                    name: "b".to_owned(),
                    sort: None,
                },
            ],
            given: vec![
                Given {
                    number: 1,
                    formula: inside(var("a"), carrier()),
                },
                Given {
                    number: 2,
                    formula: inside(var("b"), carrier()),
                },
            ],
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement,
                    justification: Justification::Rule {
                        rule,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        })
    }

    /// A lemma over `a` and `b`, both members of the carrier, whose one step invokes `nlinarith` at
    /// `statement`.
    fn invokes(statement: Formula) -> Decl {
        let Decl::Lemma(mut lemma) = uses(Rule::Hypothesis, statement.clone()) else {
            unreachable!("a lemma")
        };
        lemma.name = "Invokes_nlinarith".to_owned();
        if let LemmaBody::Proof(proof) = &mut lemma.body {
            proof.steps[0].justification = Justification::Invoked {
                primitive: PrimitiveId::nlinarith(),
                refs: Vec::new(),
            };
        }
        Decl::Lemma(lemma)
    }

    pub(super) fn check(declarations: &[Decl]) -> Vec<Result<(), super::Refusal>> {
        check_file(declarations, Path::new("std/trusted/Structural.ledger"))
            .into_iter()
            .map(|report| report.result)
            .collect()
    }

    /// `z_in` concludes membership in the constant of the term's sort, and the power set of the
    /// empty set is not one: `Z in power_set(Nothing)` is well sorted and false, so the rule must
    /// refuse it while the constant of the sort `Set Int` is `power_set(Z)`, which it reaches.
    #[test]
    fn z_in_refuses_a_power_set_that_is_not_the_constant_of_a_sort() {
        let nothing = Decl::Def(Def {
            name: "Nothing".to_owned(),
            params: Vec::new(),
            result: None,
            body: Body::Term(Term::Comprehend(Box::new(Bind {
                var: "x".to_owned(),
                set: Term::Ints,
                body: Formula::falsum().boxed(),
            }))),
        });
        let proper = inside(
            Term::Ints,
            Term::Power(Term::Var("Nothing".to_owned()).boxed()),
        );
        let whole = inside(Term::Ints, Term::Power(Term::Ints.boxed()));
        for (name, statement, expected) in [
            ("The_empty_power_set_is_proper", proper, false),
            ("The_power_set_of_Z_is_whole", whole, true),
        ] {
            let lemma = Decl::Lemma(Lemma {
                name: name.to_owned(),
                params: Vec::new(),
                given: Vec::new(),
                prove: statement.clone(),
                body: LemmaBody::Proof(Proof {
                    locals: Vec::new(),
                    steps: vec![Step {
                        number: 1,
                        statement,
                        justification: Justification::Rule {
                            rule: Rule::ZIn,
                            refs: Vec::new(),
                            terms: Vec::new(),
                            arguments: Vec::new(),
                        },
                    }],
                }),
            });
            let result = check(&[nothing.clone(), lemma]).remove(1);
            assert_eq!(result.is_ok(), expected, "{name}: {result:?}");
        }
    }

    fn refusal(declaration: Decl) -> String {
        match check(&[declaration]).remove(0) {
            Err(refusal) => refusal.reason,
            Ok(()) => panic!("the declaration was accepted"),
        }
    }

    /// `Group` written in a statement is the set constant of the declared carrier, so a term of its
    /// sort reaches it with no premise and the declaration is no assumption the replay unfolds.
    #[test]
    fn a_declared_carrier_is_the_set_constant_of_its_members() {
        let reached = Decl::Lemma(Lemma {
            name: "The_carrier_is_reached".to_owned(),
            params: vec![Param::Value {
                name: "a".to_owned(),
                sort: None,
            }],
            given: vec![],
            prove: inside(var("a"), var("Group")),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement: inside(var("a"), carrier()),
                    justification: Justification::Rule {
                        rule: Rule::ZIn,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        for result in check(&[declared(), reached]) {
            assert!(result.is_ok(), "{result:?}");
        }
    }

    /// A carrier's name is a sort and a set constant, so a binder may not claim it: the declaration
    /// would lose to the binder at every use.
    #[test]
    fn a_binder_may_not_claim_a_declared_carrier() {
        let lemma = Decl::Lemma(Lemma {
            name: "The_carrier_is_bound".to_owned(),
            params: vec![Param::Value {
                name: "Group".to_owned(),
                sort: None,
            }],
            given: vec![],
            prove: equals(var("Group"), var("Group")),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement: equals(var("Group"), var("Group")),
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        let refused = check(&[declared(), lemma]);
        assert_eq!(
            refused[1]
                .as_ref()
                .expect_err("the binder was accepted")
                .reason,
            "Group is a declared carrier, and cannot also be bound"
        );
    }

    /// An axiom is taken as true, so it checks with no proof, and a citation reaches it exactly as
    /// it reaches a lemma's statement.
    #[test]
    fn an_axiom_checks_with_no_proof_and_a_citation_reaches_it() {
        let sequence = Term::Seq(Box::new(SortName::Int));
        let holds = || Atom::Call("Holds".to_owned(), vec![var("xs")]);
        let universal = Formula::All(Bind {
            var: "xs".to_owned(),
            set: sequence,
            body: Formula::Atom(holds()).boxed(),
        });
        let axiom = Decl::Lemma(Lemma {
            name: "Holds_of_any_sequence".to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: universal.clone(),
            body: LemmaBody::Axiom,
        });
        let cited = Decl::Lemma(Lemma {
            name: "Holds_of_nothing".to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: Formula::Atom(Atom::Call("Holds".to_owned(), vec![Term::Nil])),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![
                    Step {
                        number: 1,
                        statement: universal,
                        justification: Justification::Cite {
                            lemma: "Holds_of_any_sequence".to_owned(),
                            refs: Vec::new(),
                            arguments: Vec::new(),
                        },
                    },
                    Step {
                        number: 2,
                        statement: inside(Term::Nil, Term::Seq(Box::new(SortName::Int))),
                        justification: Justification::Rule {
                            rule: Rule::ZIn,
                            refs: Vec::new(),
                            terms: Vec::new(),
                            arguments: Vec::new(),
                        },
                    },
                    Step {
                        number: 3,
                        statement: Formula::Atom(Atom::Call("Holds".to_owned(), vec![Term::Nil])),
                        justification: Justification::Rule {
                            rule: Rule::AllElim,
                            refs: vec![Ref::Step(1), Ref::Step(2)],
                            terms: vec![Term::Nil],
                            arguments: Vec::new(),
                        },
                    },
                ],
            }),
        });
        let declared = Decl::Predicate(ast::Predicate {
            name: "Holds".to_owned(),
            arguments: vec![SortName::Seq(Box::new(SortName::Int))],
            from: None,
        });
        for result in check(&[declared, axiom, cited]) {
            assert!(result.is_ok(), "{result:?}");
        }
    }

    /// A carrier's kind is the whole of what makes it trusted: it may be declared wherever it
    /// stands, and its name cannot also be bound.
    #[test]
    fn an_opaque_sort_is_declared_wherever_it_stands() {
        let reports = check_file(&[declared()], Path::new("std/order.ledger"));
        assert!(reports[0].result.is_ok(), "{:?}", reports[0].result);
    }

    /// The four primitives a rule reads read a numeral and no carrier: a step of each over a term at a
    /// declared opaque sort is refused, naming the sort.
    #[test]
    fn the_four_primitives_a_rule_reads_refuse_an_opaque_sort() {
        for rule in [Rule::Arith, Rule::RatArith, Rule::Ring, Rule::WellOrdering] {
            assert_eq!(
                refusal(uses(rule, equals(var("a"), var("b")))),
                format!(
                    "{} does not read Group: an opaque sort is for stating, not deciding",
                    rule.spelling()
                )
            );
        }
    }

    /// The primitive no rule reads is gated the same way: a step that invokes it over a carrier is
    /// refused, and the refusal names the id the step wrote rather than a rule's spelling.
    #[test]
    fn an_invoked_primitive_refuses_an_opaque_sort() {
        assert_eq!(
            refusal(invokes(equals(var("a"), var("b")))),
            "nlinarith does not read Group: an opaque sort is for stating, not deciding"
        );
    }

    /// A lemma over two parameters of one sort whose one step invokes `nlinarith` on the premises and
    /// the conclusion it is given, so a test varies the sort each formula compares at.
    fn invokes_at(sort: SortName, premises: Vec<Formula>, conclusion: Formula) -> Decl {
        let refs: Vec<Ref> = (1..=premises.len() as u32).map(Ref::Given).collect();
        let number = refs.len() as u32 + 1;
        Decl::Lemma(Lemma {
            name: "Invokes_nlinarith_at".to_owned(),
            params: vec![
                Param::Value {
                    name: "x".to_owned(),
                    sort: Some(sort.clone()),
                },
                Param::Value {
                    name: "y".to_owned(),
                    sort: Some(sort),
                },
            ],
            given: premises
                .into_iter()
                .enumerate()
                .map(|(index, formula)| Given {
                    number: index as u32 + 1,
                    formula,
                })
                .collect(),
            prove: conclusion.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number,
                    statement: conclusion,
                    justification: Justification::Invoked {
                        primitive: PrimitiveId::nlinarith(),
                        refs,
                    },
                }],
            }),
        })
    }

    /// The product law and the sign lemmas Lean decides the certificate with are stated per sort, so
    /// a step whose premise compares at `Rat` and whose conclusion compares at `Int` has no certificate
    /// to write: the gate refuses it, naming both sorts.
    #[test]
    fn an_invoked_primitive_reads_one_sort() {
        let zero = Term::Int(0);
        let product = Term::Mul(var("x").boxed(), var("y").boxed());
        assert_eq!(
            refusal(invokes_at(
                SortName::Int,
                vec![
                    Formula::Not(equals(var("x"), Term::Rat(Ratio::ZERO)).boxed()),
                    equals(product, zero.clone()),
                ],
                equals(var("y"), zero),
            )),
            "nlinarith reads one sort, and the step compares at Rat and Int"
        );
    }

    /// `0/1` embeds an integer comparison into `Rat`, and one embedded step sits at one sort: the gate
    /// reads the sort the comparison unified, so the whole step at `0/1` is read and accepted.
    #[test]
    fn an_invoked_primitive_reads_one_embedded_sort() {
        let zero = Term::Rat(Ratio::ZERO);
        let product = Term::Mul(var("x").boxed(), var("y").boxed());
        let lemma = invokes_at(
            SortName::Int,
            vec![
                Formula::Not(equals(var("x"), zero.clone()).boxed()),
                equals(product, zero.clone()),
            ],
            equals(var("y"), zero),
        );
        assert!(check(&[lemma]).remove(0).is_ok());
    }

    /// A zero product is every integral domain's law, so the step is read at `Complex` as it is at the
    /// ordered sorts: the zero is `0/1 i`, a zero factor before `i`.
    #[test]
    fn an_invoked_primitive_reads_a_complex_zero_product() {
        let zero = Term::Imag(Ratio::ZERO);
        let product = Term::Mul(var("x").boxed(), var("y").boxed());
        let lemma = invokes_at(
            SortName::Complex,
            vec![
                Formula::Not(equals(var("x"), zero.clone()).boxed()),
                equals(product, zero.clone()),
            ],
            equals(var("y"), zero),
        );
        assert!(check(&[lemma]).remove(0).is_ok());
    }

    /// A sign is `<`'s fact and `Complex` is not ordered, so `mul_pos` and its three mirrors state
    /// nothing there: the shape gate refuses the step with `<`'s own words, where the product step at
    /// the same sort is accepted.
    #[test]
    fn an_invoked_primitive_refuses_a_sign_at_complex() {
        let zero = Term::Imag(Ratio::ZERO);
        assert_eq!(
            refusal(invokes_at(
                SortName::Complex,
                vec![
                    equals(var("x"), zero.clone()),
                    equals(var("y"), zero.clone())
                ],
                equals(Term::Mul(var("x").boxed(), var("y").boxed()), zero),
            )),
            "nlinarith reads a sign only where `<` orders the terms, and Complex is not ordered"
        );
    }

    /// `<` reads a number, and a carrier is not one.
    #[test]
    fn an_opaque_sort_is_not_ordered() {
        assert_eq!(
            refusal(uses(
                Rule::Hypothesis,
                Formula::Atom(Atom::Lt(var("a"), var("b")))
            )),
            "Group is not a number"
        );
    }

    /// `=`, `in`, a comprehension over the carrier and the widened `z_in` all hold at an opaque
    /// sort: a term of it is an element of the set constant, and nothing wider is assumed.
    #[test]
    fn a_carrier_is_stated_and_reached() {
        let comprehension = Term::Comprehend(Box::new(Bind {
            var: "x".to_owned(),
            set: carrier(),
            body: equals(var("x"), var("a")).boxed(),
        }));
        let member = Decl::Lemma(Lemma {
            name: "The_condition_is_met".to_owned(),
            params: vec![Param::Value {
                name: "a".to_owned(),
                sort: None,
            }],
            given: vec![
                Given {
                    number: 1,
                    formula: inside(var("a"), carrier()),
                },
                Given {
                    number: 2,
                    formula: equals(var("a"), var("a")),
                },
            ],
            prove: inside(var("a"), comprehension.clone()),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement: inside(var("a"), comprehension),
                    justification: Justification::Rule {
                        rule: Rule::ComprehendIn,
                        refs: vec![Ref::Given(1), Ref::Given(2)],
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        let reached = Decl::Lemma(Lemma {
            name: "The_carrier_is_reached".to_owned(),
            params: vec![Param::Value {
                name: "a".to_owned(),
                sort: None,
            }],
            given: vec![Given {
                number: 1,
                formula: inside(var("a"), carrier()),
            }],
            prove: inside(var("a"), carrier()),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 2,
                    statement: inside(var("a"), carrier()),
                    justification: Justification::Rule {
                        rule: Rule::ZIn,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        for result in check(&[member, reached]) {
            assert!(result.is_ok(), "{result:?}");
        }
    }

    pub(super) fn sequence_of(sort: SortName) -> Term {
        Term::Seq(Box::new(sort))
    }

    /// A lemma over `xs in Seq Int` whose one step states `statement`, so a sequence term the
    /// elaboration refuses is refused where the statement enters the replay.
    fn over_a_sequence(statement: Formula) -> Decl {
        Decl::Lemma(Lemma {
            name: "A_sequence_step".to_owned(),
            params: vec![Param::Value {
                name: "xs".to_owned(),
                sort: None,
            }],
            given: vec![Given {
                number: 1,
                formula: inside(var("xs"), sequence_of(SortName::Int)),
            }],
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 2,
                    statement,
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        })
    }

    fn one_third() -> Term {
        Term::Rat(Ratio::new(1, 3).expect("1/3"))
    }

    /// `product` is `Int` only over a sequence of `Int`.
    #[test]
    fn a_product_needs_an_integer_sequence() {
        let rationals = Term::Cons(one_third().boxed(), Term::Nil.boxed());
        let statement = equals(Term::Product(rationals.boxed()), Term::Int(0));
        let reason = refusal(over_a_sequence(statement));
        assert!(
            reason.contains("product takes a sequence of Int"),
            "{reason}"
        );
    }

    /// `nth`'s index is an `Int`, and a leaf at any other number sort is refused.
    #[test]
    fn an_index_is_an_integer() {
        let statement = equals(
            Term::Nth(var("xs").boxed(), var("i").boxed(), Term::Int(0).boxed()),
            Term::Int(0),
        );
        let lemma = Decl::Lemma(Lemma {
            name: "An_index_is_an_integer".to_owned(),
            params: vec![
                Param::Value {
                    name: "xs".to_owned(),
                    sort: None,
                },
                Param::Value {
                    name: "i".to_owned(),
                    sort: None,
                },
            ],
            given: vec![
                Given {
                    number: 1,
                    formula: inside(var("xs"), sequence_of(SortName::Int)),
                },
                Given {
                    number: 2,
                    formula: inside(var("i"), Term::Rats),
                },
            ],
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement,
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        assert_eq!(refusal(lemma), "nth takes an Int index, and `i` is Rat");
    }

    /// A sequence has one element sort, so `cons` binds its head and its tail's elements together.
    #[test]
    fn cons_needs_matching_element_sorts() {
        let tail = Term::Cons(one_third().boxed(), Term::Nil.boxed());
        let listed = Term::Cons(Term::Int(1).boxed(), tail.boxed());
        let reason = refusal(over_a_sequence(equals(listed, Term::Nil)));
        assert!(
            reason.contains("cons takes a tail of sequence Int"),
            "{reason}"
        );
    }

    /// `append` takes two sequences of one sort, and not of two.
    #[test]
    fn append_needs_one_element_sort() {
        let integers = Term::Cons(Term::Int(1).boxed(), Term::Nil.boxed());
        let rationals = Term::Cons(one_third().boxed(), Term::Nil.boxed());
        let joined = Term::Append(integers.boxed(), rationals.boxed());
        let reason = refusal(over_a_sequence(equals(joined, Term::Nil)));
        assert!(
            reason.contains("append takes two sequences of one sort"),
            "{reason}"
        );
    }

    /// A symbolic index on a `cons` reads its guard: the term is the conditional the `Nth`
    /// definition's cons arm states, and a literal negative index keeps the list it wrote.
    #[test]
    fn an_unmatched_sequence_operation_reduces_to_its_definition() {
        let env = Env::default();
        let list = || Term::Cons(var("x").boxed(), var("xs").boxed());
        let symbolic = [
            var("i"),
            Term::Add(var("k").boxed(), Term::Int(1).boxed()),
            Term::Add(var("k").boxed(), Term::Int(2).boxed()),
        ];
        for index in symbolic {
            let term = Term::Nth(list().boxed(), index.clone().boxed(), Term::Int(0).boxed());
            let expected = Term::Cond(
                Formula::Atom(Atom::Eq(Term::Int(0), index.clone())).boxed(),
                var("x").boxed(),
                Term::Nth(
                    var("xs").boxed(),
                    Term::Sub(index.boxed(), Term::Int(1).boxed()).boxed(),
                    Term::Int(0).boxed(),
                )
                .boxed(),
            );
            assert_eq!(
                env.normalize_term(&term).expect("a term"),
                expected,
                "{term:?}"
            );
        }
        let negative = Term::Nth(list().boxed(), Term::Int(-1).boxed(), Term::Int(0).boxed());
        assert_eq!(
            env.normalize_term(&negative).expect("a term"),
            negative,
            "{negative:?}"
        );
    }

    /// The literal index is the one `nth` consumes: `nth(cons(x, xs), 2, d)` is `nth(xs, 1, d)`, and the
    /// rewrite continues while the tail is a `cons`.
    #[test]
    fn a_literal_index_sheds_the_head() {
        let env = Env::default();
        let list = Term::Cons(var("x").boxed(), var("xs").boxed());
        let two = Term::Nth(list.boxed(), Term::Int(2).boxed(), Term::Int(0).boxed());
        assert_eq!(
            env.normalize_term(&two).expect("a term"),
            Term::Nth(
                var("xs").boxed(),
                Term::Int(1).boxed(),
                Term::Int(0).boxed()
            )
        );
    }

    /// The list `[3, 5]`, whose product and `nth` a rule's instance reduces.
    fn spine() -> Term {
        Term::Cons(
            Term::Int(3).boxed(),
            Term::Cons(Term::Int(5).boxed(), Term::Nil.boxed()).boxed(),
        )
    }

    /// A statement with `xs` under `product` and `nth`: `product(xs) = product(xs)` and
    /// `nth(xs, 0, 0) = 3`.
    fn under_sequence_operations(xs: Term) -> Formula {
        Formula::And(
            equals(
                Term::Product(xs.clone().boxed()),
                Term::Product(xs.clone().boxed()),
            )
            .boxed(),
            equals(
                Term::Nth(xs.boxed(), Term::Int(0).boxed(), Term::Int(0).boxed()),
                Term::Int(3),
            )
            .boxed(),
        )
    }

    /// `all_elim` builds its instance by substitution, and that instance reduces by the same
    /// sequence laws the statement did: a constructor under `product` and `nth` meets the statement
    /// it should. Without the reduction the unreduced instance is refused.
    #[test]
    fn a_substituted_instance_reduces_under_the_sequence_operations() {
        let quantified = Formula::All(Bind {
            var: "xs".to_owned(),
            set: sequence_of(SortName::Int),
            body: under_sequence_operations(var("xs")).boxed(),
        });
        let lemma = Decl::Lemma(Lemma {
            name: "The_instance_reduces".to_owned(),
            params: Vec::new(),
            given: vec![
                Given {
                    number: 1,
                    formula: quantified,
                },
                Given {
                    number: 2,
                    formula: inside(spine(), sequence_of(SortName::Int)),
                },
            ],
            prove: under_sequence_operations(spine()),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement: under_sequence_operations(spine()),
                    justification: Justification::Rule {
                        rule: Rule::AllElim,
                        refs: vec![Ref::Given(1), Ref::Given(2)],
                        terms: vec![spine()],
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        let result = check(&[lemma]).remove(0);
        assert!(result.is_ok(), "{result:?}");
    }

    /// `eq_subst` replaces one side of an equality throughout a statement, and the result it builds
    /// reduces: substituting a `cons` spine into `product(xs) = 6` meets `product(cons(3, ...)) = 6`
    /// at the product of the spine.
    #[test]
    fn a_substituted_instance_reduces_under_eq_subst() {
        let lemma = Decl::Lemma(Lemma {
            name: "The_equality_substitutes".to_owned(),
            params: vec![Param::Value {
                name: "xs".to_owned(),
                sort: None,
            }],
            given: vec![
                Given {
                    number: 1,
                    formula: equals(spine(), var("xs")),
                },
                Given {
                    number: 2,
                    formula: equals(Term::Product(var("xs").boxed()), Term::Int(6)),
                },
            ],
            prove: equals(Term::Product(spine().boxed()), Term::Int(6)),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement: equals(Term::Product(spine().boxed()), Term::Int(6)),
                    justification: Justification::Rule {
                        rule: Rule::EqSubst,
                        refs: vec![Ref::Given(1), Ref::Given(2)],
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        let result = check(&[lemma]).remove(0);
        assert!(result.is_ok(), "{result:?}");
    }

    /// A lemma over `a in Z`, `xs in Seq Int` and `ys in Seq Int`: the equality at 4, the fact the
    /// rewrite is read from at 5, and the step at 6, so a test states only those three.
    fn a_rewrite(equality: Formula, subject: Formula, statement: Formula) -> Decl {
        Decl::Lemma(Lemma {
            name: "The_rewrite".to_owned(),
            params: vec![
                Param::Value {
                    name: "a".to_owned(),
                    sort: None,
                },
                Param::Value {
                    name: "xs".to_owned(),
                    sort: None,
                },
                Param::Value {
                    name: "ys".to_owned(),
                    sort: None,
                },
            ],
            given: vec![
                given(1, inside(var("a"), Term::Ints)),
                given(2, inside(var("xs"), sequence_of(SortName::Int))),
                given(3, inside(var("ys"), sequence_of(SortName::Int))),
                given(4, equality),
                given(5, subject),
            ],
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![step(
                    6,
                    statement,
                    by(
                        Rule::EqSubst,
                        vec![Ref::Given(4), Ref::Given(5)],
                        Vec::new(),
                    ),
                )],
            }),
        })
    }

    /// Whether that lemma checks, with the rule's own refusal when it does not.
    fn rewrites(equality: Formula, subject: Formula, statement: Formula) -> Result<(), String> {
        check(&[a_rewrite(equality, subject, statement)])
            .remove(0)
            .map_err(|refusal| refusal.reason)
    }

    /// The refusal the rule prints, so a step refused for another reason does not pass for it.
    fn refused_with_the_rewrite(result: &Result<(), String>) {
        let Err(reason) = result else {
            panic!("the step is accepted: {result:?}");
        };
        assert!(
            reason.contains("the statement with the equal term replaced"),
            "{reason}"
        );
    }

    /// `xs = cons(a, ys)`.
    fn spine_equality() -> Formula {
        equals(var("xs"), Term::Cons(var("a").boxed(), var("ys").boxed()))
    }

    /// The `cons` spine the equality's right side is.
    fn a_spine() -> Term {
        Term::Cons(var("a").boxed(), var("ys").boxed())
    }

    /// `nth(xs, 0, 0) = a`: stuck at the variable sequence.
    fn the_read(xs: Term) -> Formula {
        equals(
            Term::Nth(xs.boxed(), Term::Int(0).boxed(), Term::Int(0).boxed()),
            var("a"),
        )
    }

    /// `Head_of_a_spine`: the fact the rewrite is read from is `nth(cons(a, ys), 0, 0) = a`, which the
    /// reducer takes to `a = a`, and the statement keeps `nth(xs, 0, 0)` because a variable sequence does
    /// not reduce. The two share the normal form the substitution gives, so the read is the rewrite.
    #[test]
    fn a_stuck_statement_reads_the_rewrite_its_substitution_reduces() {
        let result = rewrites(spine_equality(), the_read(a_spine()), the_read(var("xs")));
        assert!(result.is_ok(), "{result:?}");
    }

    /// The converse: the fact is the stuck read and the step states the substituted one, which is the
    /// comparison the rule already made, since the substitution is the side that reduces.
    #[test]
    fn a_reduced_step_reads_a_stuck_fact() {
        let result = rewrites(spine_equality(), the_read(var("xs")), the_read(a_spine()));
        assert!(result.is_ok(), "{result:?}");
    }

    /// The same rewrite under `length`: `length(cons(a, ys))` is `1 + length(ys)`, so the fact reduces
    /// and `length(xs)` is the stuck side.
    #[test]
    fn a_stuck_length_reads_the_rewrite() {
        let stuck = equals(
            Term::Length(var("xs").boxed()),
            Term::Add(
                Term::Int(1).boxed(),
                Term::Length(var("ys").boxed()).boxed(),
            ),
        );
        let reduced = equals(
            Term::Length(a_spine().boxed()),
            Term::Add(
                Term::Int(1).boxed(),
                Term::Length(var("ys").boxed()).boxed(),
            ),
        );
        let result = rewrites(spine_equality(), reduced, stuck);
        assert!(result.is_ok(), "{result:?}");
    }

    /// Under `product`: `product(cons(a, ys))` is `a * product(ys)`.
    #[test]
    fn a_stuck_product_reads_the_rewrite() {
        let stuck = equals(
            Term::Product(var("xs").boxed()),
            Term::Mul(var("a").boxed(), Term::Product(var("ys").boxed()).boxed()),
        );
        let reduced = equals(
            Term::Product(a_spine().boxed()),
            Term::Mul(var("a").boxed(), Term::Product(var("ys").boxed()).boxed()),
        );
        let result = rewrites(spine_equality(), reduced, stuck);
        assert!(result.is_ok(), "{result:?}");
    }

    /// In a comprehension's condition, which is where a rewrite under a binder lands: the substituted
    /// condition reduces to `a = k` and the stuck one keeps `nth(xs, 0, 0)`.
    #[test]
    fn a_stuck_comprehension_reads_the_rewrite() {
        let inside_a_set = |element: Term| {
            inside(
                var("a"),
                Term::Comprehend(Box::new(Bind {
                    var: "k".to_owned(),
                    set: Term::Ints,
                    body: equals(element, var("k")).boxed(),
                })),
            )
        };
        let stuck = inside_a_set(Term::Nth(
            var("xs").boxed(),
            Term::Int(0).boxed(),
            Term::Int(0).boxed(),
        ));
        let reduced = inside_a_set(Term::Nth(
            a_spine().boxed(),
            Term::Int(0).boxed(),
            Term::Int(0).boxed(),
        ));
        let result = rewrites(spine_equality(), reduced, stuck);
        assert!(result.is_ok(), "{result:?}");
    }

    /// In a `filter`'s predicate: the sequence is the substituted one and the predicate is where the
    /// equal term sits, so the kept entries' condition is the substituted one.
    #[test]
    fn a_stuck_filter_reads_the_rewrite() {
        let filtered = |element: Term| {
            Term::Filter(
                a_spine().boxed(),
                Box::new(FBind {
                    var: "u".to_owned(),
                    body: equals(element, var("u")).boxed(),
                }),
            )
        };
        let statement = equals(
            filtered(Term::Nth(
                var("xs").boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed(),
            )),
            Term::Nil,
        );
        let subject = equals(
            filtered(Term::Nth(
                a_spine().boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed(),
            )),
            Term::Nil,
        );
        let result = rewrites(spine_equality(), subject, statement);
        assert!(result.is_ok(), "{result:?}");
    }

    /// In an `of_fn`'s body: the entry the count opens is the body, so the read reaches through the
    /// `of_fn` and the fact is the `cons` spine's own head.
    #[test]
    fn a_stuck_of_fn_reads_the_rewrite() {
        let opened = |element: Term| {
            Term::Nth(
                Term::OfFn(
                    Term::Int(1).boxed(),
                    Box::new(TBind {
                        var: "x".to_owned(),
                        body: element.boxed(),
                    }),
                )
                .boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed(),
            )
        };
        let statement = equals(
            opened(Term::Nth(
                var("xs").boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed(),
            )),
            var("a"),
        );
        let subject = equals(var("a"), var("a"));
        let result = rewrites(spine_equality(), subject, statement);
        assert!(result.is_ok(), "{result:?}");
    }

    /// The equality states `cons(a, ys) = xs`, so only the backwards direction is the rewrite: the
    /// statement's `xs` is what the left side replaces, and the forwards direction leaves it alone.
    #[test]
    fn the_rewrite_reads_one_direction_only() {
        let equality = equals(Term::Cons(var("a").boxed(), var("ys").boxed()), var("xs"));
        let result = rewrites(equality, equals(var("a"), var("a")), the_read(var("xs")));
        assert!(result.is_ok(), "{result:?}");
    }

    /// A rewrite that changes nothing is not a rewrite: the fact and the statement are two different
    /// statements and no substitution meets them.
    #[test]
    fn a_rewrite_that_changes_nothing_is_refused() {
        let result = rewrites(
            equals(var("a"), var("a")),
            equals(
                Term::Length(var("xs").boxed()),
                Term::Length(var("ys").boxed()),
            ),
            the_read(var("xs")),
        );
        refused_with_the_rewrite(&result);
    }

    /// The equality is about `a` and the statement is about the sequence: no substitution of the two
    /// sides into the statement reaches a fact about a `length`.
    #[test]
    fn a_premise_about_another_term_is_refused() {
        let result = rewrites(
            equals(var("a"), Term::Int(0)),
            equals(Term::Length(var("xs").boxed()), Term::Int(1)),
            equals(Term::Length(var("ys").boxed()), Term::Int(1)),
        );
        refused_with_the_rewrite(&result);
    }

    /// The substituted statement and the fact reduce to different statements: `length(cons(a, ys))` is
    /// `1 + length(ys)` on both sides, and `0` is not `1`.
    #[test]
    fn a_rewrite_whose_normal_forms_differ_is_refused() {
        let statement = equals(Term::Length(var("xs").boxed()), Term::Int(0));
        let subject = equals(Term::Length(a_spine().boxed()), Term::Int(1));
        let result = rewrites(spine_equality(), subject, statement);
        refused_with_the_rewrite(&result);
    }

    /// `xs = nil` or `xs = cons(p, ys)`, the one structural law a sequence has.
    fn seq_cases() -> Formula {
        let splits = |xs: Term| {
            Formula::Or(
                equals(xs.clone(), Term::Nil).boxed(),
                Formula::Some(Bind {
                    var: "p".to_owned(),
                    set: Term::Ints,
                    body: Formula::Some(Bind {
                        var: "ys".to_owned(),
                        set: sequence_of(SortName::Int),
                        body: equals(xs, Term::Cons(var("p").boxed(), var("ys").boxed())).boxed(),
                    })
                    .boxed(),
                })
                .boxed(),
            )
        };
        Formula::All(Bind {
            var: "xs".to_owned(),
            set: sequence_of(SortName::Int),
            body: splits(var("xs")).boxed(),
        })
    }

    /// The goal the destructuring proof reaches: `xs = nil`, or some `cons` spine has product `6`.
    fn destructured() -> Formula {
        let spine_has_six = |ys: Term| {
            equals(
                Term::Product(Term::Cons(var("p").boxed(), Box::new(ys)).boxed()),
                Term::Int(6),
            )
        };
        Formula::Or(
            equals(var("xs"), Term::Nil).boxed(),
            Formula::Some(Bind {
                var: "p".to_owned(),
                set: Term::Ints,
                body: Formula::Some(Bind {
                    var: "ys".to_owned(),
                    set: sequence_of(SortName::Int),
                    body: spine_has_six(var("ys")).boxed(),
                })
                .boxed(),
            })
            .boxed(),
        )
    }

    fn given(number: u32, formula: Formula) -> Given {
        Given { number, formula }
    }

    fn step(number: u32, statement: Formula, justification: Justification) -> Step {
        Step {
            number,
            statement,
            justification,
        }
    }

    fn by(rule: Rule, refs: Vec<Ref>, terms: Vec<Term>) -> Justification {
        Justification::Rule {
            rule,
            refs,
            terms,
            arguments: Vec::new(),
        }
    }

    /// `Seq_cases` destructures a sequence, and the case equation rewrites the product into the
    /// `cons` form: the witness block hands back `product(cons(p, ys)) = 6`, and without the kernel
    /// reducing a rule's instance the statement `p * product(ys) = 6` never meets it.
    #[test]
    fn seq_cases_destructures_a_sequence() {
        let goal = destructured();
        let left = Proof {
            locals: Vec::new(),
            steps: vec![
                step(
                    7,
                    equals(var("xs"), Term::Nil),
                    by(Rule::Suppose, vec![Ref::Step(5)], Vec::new()),
                ),
                step(
                    8,
                    goal.clone(),
                    by(Rule::OrIntroL, vec![Ref::Step(7)], Vec::new()),
                ),
            ],
        };
        let conclusion = Formula::Some(Bind {
            var: "p".to_owned(),
            set: Term::Ints,
            body: Formula::Some(Bind {
                var: "ys".to_owned(),
                set: sequence_of(SortName::Int),
                body: equals(var("xs"), Term::Cons(var("p").boxed(), var("ys").boxed())).boxed(),
            })
            .boxed(),
        });
        let cases = Formula::Some(Bind {
            var: "ys".to_owned(),
            set: sequence_of(SortName::Int),
            body: equals(var("xs"), Term::Cons(var("p0").boxed(), var("ys").boxed())).boxed(),
        });
        let inner_most = Proof {
            locals: Vec::new(),
            steps: vec![
                step(
                    14,
                    Formula::And(
                        inside(var("ys0"), sequence_of(SortName::Int)).boxed(),
                        equals(var("xs"), Term::Cons(var("p0").boxed(), var("ys0").boxed()))
                            .boxed(),
                    ),
                    by(Rule::Witness, vec![Ref::Step(12)], Vec::new()),
                ),
                step(
                    15,
                    equals(var("xs"), Term::Cons(var("p0").boxed(), var("ys0").boxed())),
                    by(Rule::AndElimR, vec![Ref::Step(14)], Vec::new()),
                ),
                step(
                    16,
                    equals(
                        Term::Product(Term::Cons(var("p0").boxed(), var("ys0").boxed()).boxed()),
                        Term::Int(6),
                    ),
                    by(
                        Rule::EqSubst,
                        vec![Ref::Step(15), Ref::Given(2)],
                        Vec::new(),
                    ),
                ),
                step(
                    17,
                    inside(var("ys0"), sequence_of(SortName::Int)),
                    by(Rule::AndElimL, vec![Ref::Step(14)], Vec::new()),
                ),
                step(
                    18,
                    inside(var("p0"), Term::Ints),
                    by(Rule::AndElimL, vec![Ref::Step(11)], Vec::new()),
                ),
                step(
                    19,
                    Formula::Some(Bind {
                        var: "ys".to_owned(),
                        set: sequence_of(SortName::Int),
                        body: equals(
                            Term::Product(Term::Cons(var("p0").boxed(), var("ys").boxed()).boxed()),
                            Term::Int(6),
                        )
                        .boxed(),
                    }),
                    by(
                        Rule::SomeIntro,
                        vec![Ref::Step(17), Ref::Step(16)],
                        vec![var("ys0")],
                    ),
                ),
                step(
                    20,
                    Formula::Some(Bind {
                        var: "p".to_owned(),
                        set: Term::Ints,
                        body: Formula::Some(Bind {
                            var: "ys".to_owned(),
                            set: sequence_of(SortName::Int),
                            body: equals(
                                Term::Product(
                                    Term::Cons(var("p").boxed(), var("ys").boxed()).boxed(),
                                ),
                                Term::Int(6),
                            )
                            .boxed(),
                        })
                        .boxed(),
                    }),
                    by(
                        Rule::SomeIntro,
                        vec![Ref::Step(18), Ref::Step(19)],
                        vec![var("p0")],
                    ),
                ),
                step(
                    21,
                    goal.clone(),
                    by(Rule::OrIntroR, vec![Ref::Step(20)], Vec::new()),
                ),
            ],
        };
        let inner = Proof {
            locals: Vec::new(),
            steps: vec![
                step(
                    11,
                    Formula::And(inside(var("p0"), Term::Ints).boxed(), cases.clone().boxed()),
                    by(Rule::Witness, vec![Ref::Step(9)], Vec::new()),
                ),
                step(
                    12,
                    cases,
                    by(Rule::AndElimR, vec![Ref::Step(11)], Vec::new()),
                ),
                step(
                    13,
                    goal.clone(),
                    Justification::Block {
                        rule: Rule::SomeElim,
                        refs: vec![Ref::Step(12)],
                        blocks: vec![inner_most],
                        arguments: Vec::new(),
                    },
                ),
            ],
        };
        let right = Proof {
            locals: Vec::new(),
            steps: vec![
                step(
                    9,
                    conclusion.clone(),
                    by(Rule::Suppose, vec![Ref::Step(5)], Vec::new()),
                ),
                step(
                    10,
                    goal.clone(),
                    Justification::Block {
                        rule: Rule::SomeElim,
                        refs: vec![Ref::Step(9)],
                        blocks: vec![inner],
                        arguments: Vec::new(),
                    },
                ),
            ],
        };
        let lemma = Decl::Lemma(Lemma {
            name: "Seq_cases_destructures".to_owned(),
            params: vec![Param::Value {
                name: "xs".to_owned(),
                sort: None,
            }],
            given: vec![
                given(1, inside(var("xs"), sequence_of(SortName::Int))),
                given(2, equals(Term::Product(var("xs").boxed()), Term::Int(6))),
            ],
            prove: goal.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![
                    step(
                        3,
                        seq_cases(),
                        Justification::Cite {
                            lemma: "Seq_cases".to_owned(),
                            refs: Vec::new(),
                            arguments: Vec::new(),
                        },
                    ),
                    step(
                        4,
                        inside(var("xs"), sequence_of(SortName::Int)),
                        by(Rule::ZIn, Vec::new(), Vec::new()),
                    ),
                    step(
                        5,
                        Formula::Or(equals(var("xs"), Term::Nil).boxed(), conclusion.boxed()),
                        by(
                            Rule::AllElim,
                            vec![Ref::Step(3), Ref::Step(4)],
                            vec![var("xs")],
                        ),
                    ),
                    step(
                        6,
                        goal.clone(),
                        Justification::Block {
                            rule: Rule::OrElim,
                            refs: vec![Ref::Step(5)],
                            blocks: vec![left, right],
                            arguments: Vec::new(),
                        },
                    ),
                ],
            }),
        });
        let axiom = Decl::Lemma(Lemma {
            name: "Seq_cases".to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: seq_cases(),
            body: LemmaBody::Axiom,
        });
        let results = check(&[axiom, lemma]);
        for result in results {
            assert!(result.is_ok(), "{result:?}");
        }
    }

    /// One statement binds `u` and the other binds `v`, and the two are one statement: a citation is
    /// refused by what a statement says and not by the name its binder spells, because unfolding a
    /// definition freshens a binder the unfolded body would be captured by.
    #[test]
    fn a_citation_up_to_the_name_a_binder_spells_is_admitted() {
        let binds = |binder: &str| {
            Formula::Some(Bind {
                var: binder.to_owned(),
                set: Term::Ints,
                body: equals(var(binder), var(binder)).boxed(),
            })
        };
        let held = binds("u");
        let stated = binds("v");
        let cited = Decl::Lemma(Lemma {
            name: "Held".to_owned(),
            params: Vec::new(),
            given: vec![given(1, held.clone())],
            prove: held,
            body: LemmaBody::Axiom,
        });
        let citing = Decl::Lemma(Lemma {
            name: "Holds".to_owned(),
            params: Vec::new(),
            given: vec![given(1, stated.clone())],
            prove: stated.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![step(
                    2,
                    stated,
                    Justification::Cite {
                        lemma: "Held".to_owned(),
                        refs: vec![Ref::Given(1)],
                        arguments: Vec::new(),
                    },
                )],
            }),
        });
        let results = check(&[cited, citing]);
        for result in results {
            assert!(result.is_ok(), "{result:?}");
        }
    }

    /// `0 in Boxed` names a definition and binds no variable, so a `P/0` parameter takes it: a
    /// defined name is a term, and counting it as a free variable refused every statement that
    /// named one.
    #[test]
    fn an_argument_of_no_arguments_may_name_a_definition() {
        use ast::{Argument, Value};

        let boxed = Decl::Def(Def {
            name: "Boxed".to_owned(),
            params: Vec::new(),
            result: None,
            body: Body::Term(Term::Comprehend(Box::new(Bind {
                var: "u".to_owned(),
                set: Term::Ints,
                body: equals(var("u"), Term::Int(0)).boxed(),
            }))),
        });
        let closed = inside(Term::Int(0), var("Boxed"));
        let holds = Formula::Atom(Atom::Call("P".to_owned(), Vec::new()));
        let cited = Decl::Lemma(Lemma {
            name: "Held".to_owned(),
            params: vec![Param::Predicate {
                name: "P".to_owned(),
                arity: 0,
            }],
            given: vec![given(1, holds.clone())],
            prove: holds,
            body: LemmaBody::Axiom,
        });
        let citing = Decl::Lemma(Lemma {
            name: "Holds".to_owned(),
            params: Vec::new(),
            given: vec![given(1, closed.clone())],
            prove: closed.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![step(
                    2,
                    closed.clone(),
                    Justification::Cite {
                        lemma: "Held".to_owned(),
                        refs: vec![Ref::Given(1)],
                        arguments: vec![Argument {
                            param: "P".to_owned(),
                            value: Value::Formula(closed),
                        }],
                    },
                )],
            }),
        });
        let results = check(&[boxed, cited, citing]);
        for result in results {
            assert!(result.is_ok(), "{result:?}");
        }
    }

    /// The hole of `a in Duo` is `a` and not `Duo`: `Duo` is a definition, so it is one of the
    /// argument's fixed names, and reading it as the hole substitutes the site term for the set the
    /// argument names.
    #[test]
    fn the_hole_is_the_variable_an_argument_names_and_not_a_definition() {
        use ast::{Argument, Value};

        let duo = Decl::Def(Def {
            name: "Duo".to_owned(),
            params: Vec::new(),
            result: None,
            body: Body::Term(Term::Comprehend(Box::new(Bind {
                var: "u".to_owned(),
                set: Term::Ints,
                body: Formula::Atom(Atom::Lt(Term::Int(0), var("u"))).boxed(),
            }))),
        });
        let member = inside(var("a"), var("Duo"));
        let cites = Formula::Atom(Atom::Call("P".to_owned(), vec![var("a")]));
        let cited = Decl::Lemma(Lemma {
            name: "Picks".to_owned(),
            params: vec![
                Param::Predicate {
                    name: "P".to_owned(),
                    arity: 1,
                },
                Param::Value {
                    name: "a".to_owned(),
                    sort: None,
                },
            ],
            given: vec![given(1, cites.clone())],
            prove: cites,
            body: LemmaBody::Axiom,
        });
        let citing = Decl::Lemma(Lemma {
            name: "Uses".to_owned(),
            params: vec![Param::Value {
                name: "a".to_owned(),
                sort: None,
            }],
            given: vec![given(1, member.clone())],
            prove: member.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![step(
                    2,
                    member.clone(),
                    Justification::Cite {
                        lemma: "Picks".to_owned(),
                        refs: vec![Ref::Given(1)],
                        arguments: vec![
                            Argument {
                                param: "P".to_owned(),
                                value: Value::Formula(member),
                            },
                            Argument {
                                param: "a".to_owned(),
                                value: Value::Term(var("a")),
                            },
                        ],
                    },
                )],
            }),
        });
        let results = check(&[duo, cited, citing]);
        for result in results {
            assert!(result.is_ok(), "{result:?}");
        }
    }
}

#[cfg(test)]
mod sequence_rules {
    use std::path::Path;

    use ast::{
        Argument, Atom, Bind, Decl, Formula, Given, Justification, Lemma, LemmaBody, Param, Proof,
        Ref, Rule, SortName, Step, Term, Value,
    };

    use super::check_file;
    use super::tests::{equals, sequence_of, var};
    use crate::env::Env;
    use crate::subst::{Fresh, substitute};

    /// The statement `length(append(z, nil)) = length(z)` with `z` free.
    fn length_of_append() -> Formula {
        let appended = Term::Append(var("z").boxed(), Term::Nil.boxed());
        equals(
            Term::Length(appended.boxed()),
            Term::Length(var("z").boxed()),
        )
    }

    fn at(body: &Formula, to: &Term) -> Formula {
        substitute(body, "z", to, &mut Fresh::default())
    }

    /// The step premise `all a in {set}: all xs in {over}: P(xs) => P(cons(a, xs))`.
    fn cons_step_over(set: Term, over: Term) -> Formula {
        let hypothesis = at(&length_of_append(), &var("xs"));
        let conclusion = at(
            &length_of_append(),
            &Term::Cons(var("a").boxed(), var("xs").boxed()),
        );
        Formula::All(Bind {
            var: "a".to_owned(),
            set,
            body: Formula::All(Bind {
                var: "xs".to_owned(),
                set: over,
                body: Formula::Imply(hypothesis.boxed(), conclusion.boxed()).boxed(),
            })
            .boxed(),
        })
    }

    /// The step premise `all a in Z: all xs in Seq Int: P(xs) => P(cons(a, xs))`.
    fn cons_step() -> Formula {
        cons_step_over(Term::Ints, sequence_of(SortName::Int))
    }

    /// The conclusion `all xs in {over}: P(xs)`.
    fn all_over(over: Term) -> Formula {
        Formula::All(Bind {
            var: "xs".to_owned(),
            set: over,
            body: at(&length_of_append(), &var("xs")).boxed(),
        })
    }

    /// The conclusion `all xs in Seq Int: P(xs)`.
    fn all_sequences() -> Formula {
        all_over(sequence_of(SortName::Int))
    }

    fn predicate() -> Justification {
        Justification::Rule {
            rule: Rule::DataInduction,
            refs: vec![Ref::Given(1), Ref::Given(2)],
            terms: Vec::new(),
            arguments: vec![Argument {
                param: "P".to_owned(),
                value: Value::Formula(length_of_append()),
            }],
        }
    }

    /// A lemma whose one step applies the rule to a `nil` premise and the `cons` step, reaching
    /// `conclusion`.
    fn proved(name: &str, conclusion: Formula, nil: Formula, step: Formula) -> Decl {
        Decl::Lemma(Lemma {
            name: name.to_owned(),
            params: Vec::new(),
            given: vec![
                Given {
                    number: 1,
                    formula: nil,
                },
                Given {
                    number: 2,
                    formula: step,
                },
            ],
            prove: conclusion.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement: conclusion,
                    justification: predicate(),
                }],
            }),
        })
    }

    /// The rule's two premises at the same predicate yield its conclusion.
    #[test]
    fn data_induction_proves_a_sequence_law() {
        let lemma = proved(
            "Length_of_append_nil",
            all_sequences(),
            at(&length_of_append(), &Term::Nil),
            cons_step(),
        );
        let results = check_file(&[lemma], Path::new("std/seq/induction.ledger"));
        for report in &results {
            assert!(report.result.is_ok(), "{:?}", report.result);
        }
    }

    /// The line may name the hole as a citation does, `z = z`, and the law it reaches is the same
    /// one: the hole is the free variable the conclusion's binder fills, written rather than found.
    #[test]
    fn data_induction_takes_its_hole_named() {
        let mut lemma = proved(
            "Length_of_append_nil",
            all_sequences(),
            at(&length_of_append(), &Term::Nil),
            cons_step(),
        );
        let Decl::Lemma(held) = &mut lemma else {
            panic!("a lemma");
        };
        let LemmaBody::Proof(proof) = &mut held.body else {
            panic!("a proof");
        };
        let Justification::Rule { arguments, .. } = &mut proof.steps[0].justification else {
            panic!("a rule");
        };
        arguments.push(Argument {
            param: "z".to_owned(),
            value: Value::Term(var("z")),
        });
        let results = check_file(&[lemma], Path::new("std/seq/induction.ledger"));
        for report in &results {
            assert!(report.result.is_ok(), "{:?}", report.result);
        }
    }

    /// The rule is generic in the element sort: over `Seq (Set Int)` the step's `a` ranges over
    /// `power_set(Z)`, the set constant of `Set Int`, and the same law is reached.
    #[test]
    fn data_induction_proves_a_law_over_sequences_of_sets() {
        let sets = sequence_of(SortName::Set(Box::new(SortName::Int)));
        let lemma = proved(
            "Length_of_append_nil_over_sets",
            all_over(sets.clone()),
            at(&length_of_append(), &Term::Nil),
            cons_step_over(Term::Power(Term::Ints.boxed()), sets),
        );
        let results = check_file(&[lemma], Path::new("std/seq/induction.ledger"));
        for report in &results {
            assert!(report.result.is_ok(), "{:?}", report.result);
        }
    }

    /// A premise that is not `P` at the declaration's `nil` clause is not its given: the principle reads
    /// one given per clause, the nullary one first.
    #[test]
    fn data_induction_needs_the_nil_premise() {
        let lemma = proved(
            "A_missing_nil_premise",
            all_sequences(),
            equals(Term::Int(1), Term::Int(0)),
            cons_step(),
        );
        let report = check_file(&[lemma], Path::new("std/seq/induction.ledger")).remove(0);
        let reason = report
            .result
            .expect_err("the nil premise is not P(nil)")
            .reason;
        assert!(reason.contains("the given for nil is"), "{reason}");
    }

    /// The step binds `a` over the set constant of the element sort the conclusion names: `Z` is no
    /// constant of `Rat`, so the given for `cons` is written over `Rat` and the step is not it.
    #[test]
    fn data_induction_needs_the_step_at_the_conclusions_element_sort() {
        let rationals = all_over(sequence_of(SortName::Rat));
        let lemma = proved(
            "A_rational_conclusion",
            rationals,
            at(&length_of_append(), &Term::Nil),
            cons_step(),
        );
        let report = check_file(&[lemma], Path::new("std/seq/induction.ledger")).remove(0);
        let reason = report
            .result
            .expect_err("the step ranges `a` over Z")
            .reason;
        assert!(reason.contains("the given for cons is"), "{reason}");
    }

    /// A set of the element sort that is no sort constant is not the given's binder: the declaration's
    /// field is the whole universe of the element sort, not a proper subset of it.
    #[test]
    fn data_induction_needs_the_set_constant_and_no_other_set() {
        let sets = sequence_of(SortName::Set(Box::new(SortName::Int)));
        let proper = Term::Comprehend(Box::new(Bind {
            var: "C".to_owned(),
            set: Term::Power(Term::Ints.boxed()),
            body: equals(var("C"), var("C")).boxed(),
        }));
        let lemma = proved(
            "A_proper_subset",
            all_over(sets.clone()),
            at(&length_of_append(), &Term::Nil),
            cons_step_over(proper, sets),
        );
        let report = check_file(&[lemma], Path::new("std/seq/induction.ledger")).remove(0);
        let reason = report
            .result
            .expect_err("the step ranges `a` over a comprehension")
            .reason;
        assert!(reason.contains("the given for cons is"), "{reason}");
    }

    /// The conclusion binds over the sort the declaration declares: a comprehension over `Seq T` names
    /// no declaration, so the principle has no sort to read.
    #[test]
    fn data_induction_concludes_over_a_declared_sort() {
        let subset = Term::Comprehend(Box::new(Bind {
            var: "y".to_owned(),
            set: sequence_of(SortName::Int),
            body: Formula::Atom(Atom::Lt(Term::Int(0), Term::Length(var("y").boxed()))).boxed(),
        }));
        let lemma = proved(
            "A_subset_conclusion",
            all_over(subset.clone()),
            at(&length_of_append(), &Term::Nil),
            cons_step_over(Term::Ints, subset),
        );
        let report = check_file(&[lemma], Path::new("std/seq/induction.ledger")).remove(0);
        let reason = report
            .result
            .expect_err("the conclusion binds over a subset of Seq Int")
            .reason;
        assert!(reason.contains("names none"), "{reason}");
    }

    /// The step's `xs` is the conclusion's own `Seq T`: a step bounding a sequence of another sort
    /// writes a binder the given does not.
    #[test]
    fn data_induction_needs_the_step_tail_at_the_conclusions_sequence() {
        let sets = sequence_of(SortName::Set(Box::new(SortName::Int)));
        let widest = equals(var("xs"), var("xs"));
        let step = Formula::All(Bind {
            var: "a".to_owned(),
            set: Term::Ints,
            body: Formula::All(Bind {
                var: "xs".to_owned(),
                set: sets,
                body: Formula::Imply(widest.clone().boxed(), widest.boxed()).boxed(),
            })
            .boxed(),
        });
        let lemma = proved(
            "A_wider_tail",
            all_sequences(),
            at(&length_of_append(), &Term::Nil),
            step,
        );
        let report = check_file(&[lemma], Path::new("std/seq/induction.ledger")).remove(0);
        let reason = report
            .result
            .expect_err("the step's tail is not Seq Int")
            .reason;
        assert!(reason.contains("the given for cons is"), "{reason}");
    }

    /// The conclusion is `all xs in Seq T`, and a binder over a set no declaration names is no
    /// principle's conclusion.
    #[test]
    fn data_induction_concludes_over_a_sequence_sort() {
        let conclusion = Formula::All(Bind {
            var: "x".to_owned(),
            set: Term::Ints,
            body: equals(var("x"), var("x")).boxed(),
        });
        let lemma = proved(
            "A_conclusion_over_a_number_set",
            conclusion,
            at(&length_of_append(), &Term::Nil),
            cons_step(),
        );
        let report = check_file(&[lemma], Path::new("std/seq/induction.ledger")).remove(0);
        let reason = report
            .result
            .expect_err("`all x in Z` is no sequence law")
            .reason;
        assert!(
            reason.contains("data_induction concludes over a declared sort, and `Z` names none"),
            "{reason}"
        );
    }

    /// `nth` reads any element sort: over `Seq Rat` it is a `Rat`, and the index alone is an `Int`.
    #[test]
    fn nth_is_generic_over_the_element_sort() {
        let statement = equals(
            Term::Nth(
                var("xs").boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed(),
            ),
            Term::Nth(
                var("xs").boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed(),
            ),
        );
        let lemma = Decl::Lemma(Lemma {
            name: "Nth_over_the_rationals".to_owned(),
            params: vec![Param::Value {
                name: "xs".to_owned(),
                sort: None,
            }],
            given: vec![Given {
                number: 1,
                formula: Formula::Atom(Atom::In(var("xs"), sequence_of(SortName::Rat))),
            }],
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 2,
                    statement,
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        });
        let report = check_file(&[lemma], Path::new("std/seq/nth.ledger")).remove(0);
        assert!(report.result.is_ok(), "{:?}", report.result);
    }

    /// `nth(nil, i, d)` is the caller's explicit fallback `d`: a number, a set, a sequence or a
    /// product. The reduction reads the same term at every sort.
    #[test]
    fn nth_of_nil_is_the_explicit_fallback() {
        let cases = [
            ("An_integer_fallback", Term::Int(0)),
            ("A_set_fallback", Term::Empty),
            (
                "A_sequence_fallback",
                Term::Cons(Term::Int(0).boxed(), Term::Nil.boxed()),
            ),
            (
                "A_product_fallback",
                Term::Pair(Term::Int(0).boxed(), Term::Int(0).boxed()),
            ),
        ];
        for (name, fallback) in cases {
            let statement = equals(
                Term::Nth(
                    Term::Nil.boxed(),
                    Term::Int(0).boxed(),
                    fallback.clone().boxed(),
                ),
                fallback.clone(),
            );
            let lemma = Decl::Lemma(Lemma {
                name: name.to_owned(),
                params: Vec::new(),
                given: Vec::new(),
                prove: statement.clone(),
                body: LemmaBody::Proof(Proof {
                    locals: Vec::new(),
                    steps: vec![Step {
                        number: 1,
                        statement: equals(fallback.clone(), fallback.clone()),
                        justification: Justification::Rule {
                            rule: Rule::EqRefl,
                            refs: Vec::new(),
                            terms: Vec::new(),
                            arguments: Vec::new(),
                        },
                    }],
                }),
            });
            let report = check_file(&[lemma], Path::new("std/seq/nth.ledger")).remove(0);
            assert!(report.result.is_ok(), "{name}: {:?}", report.result);
        }
    }

    /// A `nth` of an empty sequence inside a pair or a pair set reduces to the explicit fallback it
    /// carries.
    #[test]
    fn nth_of_nil_inside_a_pair_is_the_explicit_fallback() {
        let nth =
            |fallback: Term| Term::Nth(Term::Nil.boxed(), Term::Int(0).boxed(), fallback.boxed());
        let pair = |left: Term, right: Term| Term::Pair(left.boxed(), right.boxed());
        let sets = |left: Term, right: Term| Term::PairSet(left.boxed(), right.boxed());
        let cases = [
            (
                "A_fallback_inside_a_pair",
                equals(
                    pair(nth(Term::Int(0)), Term::Int(1)),
                    pair(Term::Int(0), Term::Int(1)),
                ),
                pair(Term::Int(0), Term::Int(1)),
            ),
            (
                "A_fallback_inside_a_pair_set",
                equals(
                    sets(nth(Term::Empty), Term::Ints),
                    sets(Term::Empty, Term::Ints),
                ),
                sets(Term::Empty, Term::Ints),
            ),
        ];
        for (name, statement, fallback) in cases {
            let lemma = reflexive_lemma(name, statement, fallback);
            let report = check_file(&[lemma], Path::new("std/seq/nth.ledger")).remove(0);
            assert!(report.result.is_ok(), "{name}: {:?}", report.result);
        }
    }

    /// An index past the end of a literal list reaches the `nil` and answers the explicit fallback.
    #[test]
    fn nth_past_the_end_is_the_explicit_fallback() {
        let integers = Term::Cons(
            Term::Int(3).boxed(),
            Term::Cons(Term::Int(5).boxed(), Term::Nil.boxed()).boxed(),
        );
        let sets = Term::Cons(Term::Empty.boxed(), Term::Nil.boxed());
        let cases = [
            ("Past_an_integer_list", integers, 2, Term::Int(0)),
            ("Past_a_set_list", sets, 1, Term::Empty),
        ];
        for (name, list, index, fallback) in cases {
            let statement = equals(
                Term::Nth(
                    list.boxed(),
                    Term::Int(index).boxed(),
                    fallback.clone().boxed(),
                ),
                fallback.clone(),
            );
            let lemma = reflexive_lemma(name, statement, fallback);
            let report = check_file(&[lemma], Path::new("std/seq/nth.ledger")).remove(0);
            assert!(report.result.is_ok(), "{name}: {:?}", report.result);
        }
    }

    /// A lemma whose one step is `eq_refl` at the fallback, so the statement must reduce to `t = t`.
    fn reflexive_lemma(name: &str, statement: Formula, fallback: Term) -> Decl {
        Decl::Lemma(Lemma {
            name: name.to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: statement,
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement: equals(fallback.clone(), fallback),
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        })
    }

    /// The structural reduction of `nth(nil, i, d)` is `d` whatever the index is: the empty sequence
    /// holds no element and the fallback is the caller's term.
    #[test]
    fn nth_of_nil_reduces_to_its_fallback_whatever_the_index_is() {
        let env = Env::default();
        let fallback = Term::Int(0);
        let cases = [
            var("i"),
            Term::Int(-1),
            Term::Add(var("k").boxed(), Term::Int(1).boxed()),
        ];
        for index in cases {
            let term = Term::Nth(Term::Nil.boxed(), index.boxed(), fallback.clone().boxed());
            let collapsed = crate::reduce::collapse_nth_nil_term(&term);
            assert_eq!(
                env.normalize_term(&collapsed).expect("a term"),
                fallback,
                "{term:?}"
            );
        }
    }
}

#[cfg(test)]
mod import_tests {
    use std::path::Path;

    use ast::{Body, Decl, Def, Term};

    use super::check_file_with;

    fn definition(name: &str, body: Term) -> Decl {
        Decl::Def(Def {
            name: name.to_owned(),
            params: Vec::new(),
            result: None,
            body: Body::Term(body),
        })
    }

    /// A `use` line binds a macro a citing definition names, and the binding order follows the
    /// citations rather than the names: `Citing` sorts before `Base` and still binds.
    #[test]
    fn an_imported_macro_binds_before_the_macro_that_cites_it() {
        let base = definition("Base", Term::Ints);
        let citing = definition(
            "Citing",
            Term::Power(Box::new(Term::Var("Base".to_owned()))),
        );
        let imported = [&citing, &base];
        let reports = check_file_with(
            &[definition("Local", Term::Ints)],
            Path::new("std/Set.ledger"),
            &imported,
        );
        assert!(reports[0].result.is_ok(), "{:?}", reports[0].result);
    }

    /// A macro citation no import binds is refused, so the ordering is not a promise that every
    /// definition binds.
    #[test]
    fn an_imported_macro_that_cites_no_import_is_refused() {
        let citing = definition(
            "Citing",
            Term::Power(Box::new(Term::Var("Base".to_owned()))),
        );
        let reports = check_file_with(
            &[definition("Local", Term::Ints)],
            Path::new("std/Set.ledger"),
            &[&citing],
        );
        let refusal = match &reports[0].result {
            Err(refusal) => &refusal.reason,
            Ok(()) => panic!("a missing macro was accepted"),
        };
        assert!(refusal.contains("Base"), "{refusal}");
    }
}
