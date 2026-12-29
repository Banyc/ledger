//! Inductively defined relations: the least fixed point of the monotone operator a declaration's
//! clauses write on the powerset of its tuple sort. `docs/shape.md` §2.4 states the item, and each
//! clause is the introduction a citation names while `Rule::RelationInduction` is the elimination.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Atom, Bind, Formula, Name, Param, Relation, RelationClause, SortName, Term};

use crate::env::Signature;
use crate::scheme::Instantiation;
use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, substitute};

/// One clause as the declaration was read: the premises it assumes, which of them apply the relation
/// itself, the tuple it closes at, and the variables it binds at the sorts its columns give them.
struct Checked {
    premises: Vec<Formula>,
    recursive: Vec<bool>,
    args: Vec<Term>,
    variables: Vec<(Name, SortName)>,
}

/// Every inductively defined relation a replay accepted, keyed by the name it was written at.
#[derive(Default)]
pub struct Relations {
    registered: BTreeMap<Name, Registered>,
    /// The introduction facts, keyed by the name a citation writes: `<relation>_<clause>`.
    facts: BTreeMap<Name, Fact>,
}

/// One clause's introduction: the relation it belongs to, and the signature a citation reads.
struct Fact {
    relation: Name,
    signature: Signature,
}

#[derive(Default)]
struct Registered {
    /// The relation parameters with their arities and applied sorts.
    predicates: Vec<(Name, usize)>,
    predicate_sorts: Vec<Vec<Sort>>,
    columns: Vec<(Name, SortName)>,
    /// The sort parameters the columns mention.
    parameters: Vec<Name>,
    /// What each argument of an application is, in the declaration's parameter order.
    layout: Vec<Slot>,
    clauses: Vec<Checked>,
    fact_names: Vec<Name>,
}

/// What a relation takes, as an application of it is read: its relation parameters with the arities
/// they are applied at, and its columns with the sorts they hold.
#[derive(Clone, Copy)]
pub struct Shape<'a> {
    pub predicates: &'a [(Name, usize)],
    pub columns: &'a [(Name, SortName)],
    /// The sort parameters the columns mention, which an application instantiates.
    pub parameters: &'a [Name],
    pub(crate) layout: &'a [Slot],
}

impl Shape<'_> {
    /// The column arguments of one application, paired with the column names they fill: an indexed
    /// column's index term names an earlier column, and the application supplies that column's value.
    pub fn column_arguments(&self, args: &[Term]) -> Vec<(Name, Term)> {
        self.layout
            .iter()
            .zip(args)
            .filter_map(|(slot, argument)| match slot {
                Slot::Column(index) => Some((self.columns[*index].0.clone(), argument.clone())),
                Slot::Predicate(_) => None,
            })
            .collect()
    }
}

/// One argument of an application of the relation: a relation parameter's own name, or a column's
/// value.
#[derive(Clone, Copy)]
pub(crate) enum Slot {
    Predicate(usize),
    Column(usize),
}

impl Registered {
    fn column_arguments(&self, args: &[Term]) -> Vec<(Name, Term)> {
        self.layout
            .iter()
            .zip(args)
            .filter_map(|(slot, argument)| match slot {
                Slot::Column(index) => Some((self.columns[*index].0.clone(), argument.clone())),
                Slot::Predicate(_) => None,
            })
            .collect()
    }
}

impl Relations {
    pub fn contains(&self, name: &str) -> bool {
        self.registered.contains_key(name)
    }

    /// The relation parameters and the columns an application of the relation is read against.
    pub fn signature(&self, name: &str) -> Option<Shape<'_>> {
        self.registered.get(name).map(|held| Shape {
            predicates: held.predicates.as_slice(),
            columns: held.columns.as_slice(),
            parameters: held.parameters.as_slice(),
            layout: held.layout.as_slice(),
        })
    }

    /// The introduction fact a citation names, or `None` for a name no clause wrote.
    pub fn fact(&self, name: &str) -> Option<&Signature> {
        self.facts.get(name).map(|held| &held.signature)
    }

    /// The relation a clause's introduction belongs to, so a citation writes the block it stands in.
    pub fn fact_relation(&self, name: &str) -> Option<&Name> {
        self.facts.get(name).map(|held| &held.relation)
    }

    /// How many clauses the relation writes, or `None` for a name no declaration wrote.
    pub fn clauses(&self, name: &str) -> Option<usize> {
        self.registered.get(name).map(|held| held.clauses.len())
    }

    /// The introduction fact name of each clause a relation writes, in declaration order.
    pub fn clause_facts(&self, name: &str) -> Vec<Name> {
        self.registered
            .get(name)
            .map(|held| held.fact_names.clone())
            .unwrap_or_default()
    }

    /// The variables a clause binds, in the order it first names them, at the sorts the columns and
    /// the clause's own binder list give them. One reading, shared by the kernel's check and the
    /// emission, so a constructor's binders are the ones the elimination quantifies over.
    pub fn variables(&self, name: &str, index: usize) -> Option<&[(Name, SortName)]> {
        self.registered
            .get(name)?
            .clauses
            .get(index)
            .map(|clause| clause.variables.as_slice())
    }

    /// How many premises a clause assumes: how many `→`s its constructor type has before its goal.
    pub fn premises(&self, name: &str, index: usize) -> Option<usize> {
        self.registered
            .get(name)?
            .clauses
            .get(index)
            .map(|clause| clause.premises.len())
    }

    /// Whether each premise a clause assumes applies the relation itself, in the order written: the
    /// ones the elimination replaces by the motive.
    pub fn recursive(&self, name: &str, index: usize) -> Option<&[bool]> {
        self.registered
            .get(name)?
            .clauses
            .get(index)
            .map(|clause| clause.recursive.as_slice())
    }

    /// The sorts each relation parameter is applied at: the fact a use site reads, since nothing else
    /// fixes what a relation parameter relates.
    pub fn predicate_sorts(&self, name: &str) -> Option<&[Vec<Sort>]> {
        self.registered
            .get(name)
            .map(|held| held.predicate_sorts.as_slice())
    }

    /// The statement a clause states as an introduction: every variable bound at its column's sort,
    /// the premises in the order written, and the relation applied to the clause's tuple. It is the
    /// shape a lemma's parameters, givens and conclusion have, and the shape the elimination reads.
    pub fn introduction(&self, name: &str, index: usize) -> Option<Formula> {
        introduction(self.registered.get(name)?, name, index)
    }

    /// The clause's introduction as a lemma: the relation's parameters and the clause's variables as
    /// its parameters, the premises as its givens, and the relation applied to the clause's tuple as
    /// its conclusion. One reading, so a citation and the emitted theorem name one statement.
    pub fn clause_fact(
        &self,
        name: &str,
        index: usize,
    ) -> Option<(Vec<Param>, Vec<Formula>, Formula)> {
        let held = self.registered.get(name)?;
        let clause = held.clauses.get(index)?;
        let mut params: Vec<Param> = held
            .predicates
            .iter()
            .map(|(predicate, arity)| Param::Predicate {
                name: predicate.clone(),
                arity: *arity,
            })
            .collect();
        for (var, sort) in &clause.variables {
            params.push(Param::Value {
                name: var.clone(),
                sort: Some(sort.clone()),
            });
        }
        Some((
            params,
            clause.premises.clone(),
            Formula::Atom(Atom::Call(name.to_owned(), clause.args.clone())),
        ))
    }

    /// The given the elimination reads for one clause: its premises, each application of the
    /// relation replaced by the motive at that tuple, and the clause's own binders at the sorts this
    /// citation instantiated the declaration at.
    pub fn step(
        &self,
        name: &str,
        index: usize,
        motive: &Formula,
        columns: &[Term],
        instantiation: &Instantiation,
    ) -> Result<Formula, String> {
        let held = self
            .registered
            .get(name)
            .ok_or_else(|| format!("{name} is no declared relation"))?;
        let clause = held
            .clauses
            .get(index)
            .ok_or_else(|| format!("{name} declares no clause {index}"))?;
        let mut stated = instantiate(motive, columns, &witness(held, &clause.args))?;
        for (premise, recursive) in clause.premises.iter().zip(&clause.recursive).rev() {
            let premise = match premise {
                Formula::Atom(Atom::Call(_, args)) if *recursive => {
                    instantiate(motive, columns, &witness(held, args))?
                }
                other => instantiation.formula(other),
            };
            stated = Formula::Imply(premise.boxed(), stated.boxed());
        }
        Ok(bind(&clause.variables, stated, instantiation))
    }

    /// Record one declaration, refusing a column with no sort, a clause that closes at another tuple
    /// or at a value that is no variable, a premise that is no single statement, and a variable no
    /// column gives a sort.
    pub fn accept(&mut self, name: &str, declared: Declared) {
        self.registered.insert(name.to_owned(), declared.registered);
        for (clause, signature) in declared.facts {
            self.facts.insert(
                format!("{name}_{clause}"),
                Fact {
                    relation: name.to_owned(),
                    signature,
                },
            );
        }
    }
}

/// A declaration read and accepted: its clauses, and the introduction fact each one states.
pub struct Declared {
    registered: Registered,
    facts: Vec<(Name, Signature)>,
}

/// Read one declaration against the environment it is written in, returning what to record.
pub fn declare(
    relation: &Relation,
    env: &crate::env::Env,
    sorts: &mut Sorts,
) -> Result<Declared, String> {
    let name = relation.name.as_str();
    if let Some(Param::Value { name, sort: None }) = relation
        .params
        .iter()
        .find(|param| matches!(param, Param::Value { sort: None, .. }))
    {
        return Err(format!(
            "{name} has no sort, and a relation's column declares the sort it holds"
        ));
    }
    let predicates: Vec<(Name, usize)> = relation
        .predicates()
        .map(|(name, arity)| (name.clone(), arity))
        .collect();
    let columns: Vec<(Name, SortName)> = relation
        .columns()
        .into_iter()
        .map(|(name, sort)| {
            let sort = sort.expect("every column's sort is read above");
            (name.clone(), sort.clone())
        })
        .collect();
    if columns.is_empty() {
        return Err(format!(
            "{name} declares no column, and a relation's tuple is one value per column"
        ));
    }
    check_indexed_columns(name, &columns, env)?;
    let layout: Vec<Slot> = relation
        .params
        .iter()
        .scan((0usize, 0usize), |counts, param| {
            let slot = match param {
                Param::Predicate { .. } => {
                    let index = counts.0;
                    counts.0 += 1;
                    Slot::Predicate(index)
                }
                Param::Value { .. } => {
                    let index = counts.1;
                    counts.1 += 1;
                    Slot::Column(index)
                }
            };
            Some(slot)
        })
        .collect();
    let applied = sorts.applications().len();
    let parameters = env.sort_parameters(columns.iter().map(|(_, sort)| sort));
    let mut registered = Registered {
        predicates,
        predicate_sorts: Vec::new(),
        parameters,
        columns,
        layout,
        clauses: Vec::with_capacity(relation.clauses.len()),
        fact_names: relation
            .clauses
            .iter()
            .map(|clause| format!("{name}_{}", clause.name))
            .collect(),
    };
    for clause in &relation.clauses {
        if relation
            .clauses
            .iter()
            .filter(|held| held.name == clause.name)
            .count()
            > 1
        {
            return Err(format!(
                "{} is written twice, and one clause of {name} is one name",
                clause.name
            ));
        }
        let checked = check_clause(name, clause, &registered, env, sorts)?;
        registered.clauses.push(checked);
    }
    // What each relation parameter relates, which only this declaration fixes.
    let applied_now: Vec<(Name, Vec<Sort>)> = sorts.applications()[applied..].to_vec();
    registered.predicate_sorts = predicate_sorts(&registered.predicates, &applied_now, sorts)?;
    let mut facts = Vec::new();
    for (index, clause) in relation.clauses.iter().enumerate() {
        let held = &registered.clauses[index];
        let mut params: Vec<Param> = relation
            .params
            .iter()
            .filter(|param| matches!(param, Param::Predicate { .. }))
            .cloned()
            .collect();
        for (var, sort) in &held.variables {
            params.push(Param::Value {
                name: var.clone(),
                sort: Some(sort.clone()),
            });
        }
        let parameters = env.sort_parameters(held.variables.iter().map(|(_, sort)| sort));
        facts.push((
            clause.name.clone(),
            Signature {
                params,
                parameters,
                given: held.premises.clone(),
                prove: Formula::Atom(Atom::Call(name.to_owned(), held.args.clone())),
            },
        ));
    }
    Ok(Declared { registered, facts })
}

/// The statement a clause states as an introduction: every variable bound at its column's sort, the
/// premises in the order written, and the relation applied to the clause's tuple. It is the clause
/// as one statement, which the elimination reads a given of.
fn introduction(held: &Registered, name: &str, index: usize) -> Option<Formula> {
    let clause = held.clauses.get(index)?;
    let mut stated = Formula::Atom(Atom::Call(name.to_owned(), clause.args.clone()));
    for premise in clause.premises.iter().rev() {
        stated = Formula::Imply(premise.clone().boxed(), stated.boxed());
    }
    Some(bind(&clause.variables, stated, &Instantiation::default()))
}

/// The clause's tuple, less the relation parameters: the arguments the columns fill.
fn witness(held: &Registered, args: &[Term]) -> Vec<Term> {
    held.layout
        .iter()
        .zip(args)
        .filter_map(|(slot, argument)| match slot {
            Slot::Column(_) => Some(argument.clone()),
            Slot::Predicate(_) => None,
        })
        .collect()
}

/// The motive at another tuple: its own columns' terms replaced by these.
fn instantiate(motive: &Formula, from: &[Term], to: &[Term]) -> Result<Formula, String> {
    if from.len() != to.len() {
        return Err(format!(
            "the motive is stated at {} column(s), and this tuple has {}",
            from.len(),
            to.len()
        ));
    }
    let mut fresh = Fresh::default();
    let mut stated = motive.clone();
    for (from, to) in from.iter().zip(to) {
        let Term::Var(var) = from else {
            return Err(format!(
                "`{from}` is no column of the motive, and only the conclusion's variables are"
            ));
        };
        stated = substitute(&stated, var, to, &mut fresh);
    }
    Ok(stated)
}

/// What each relation parameter relates: the sorts the clauses apply it at, read off the
/// elaboration's record of the applications. A parameter an application disagrees with another
/// about is refused, since one relation is one function at one sort.
fn predicate_sorts(
    predicates: &[(Name, usize)],
    recorded: &[(Name, Vec<Sort>)],
    sorts: &mut Sorts,
) -> Result<Vec<Vec<Sort>>, String> {
    let mut held: Vec<Vec<Sort>> = Vec::new();
    for (predicate, arity) in predicates {
        let mut at: Vec<Option<Sort>> = vec![None; *arity];
        for (name, sorts_of) in recorded {
            if name != predicate || sorts_of.len() != *arity {
                continue;
            }
            for (position, sort) in sorts_of.iter().enumerate() {
                let sort = sorts.find(sort);
                match at[position].clone() {
                    Some(found) => sorts.unify(&found, &sort).map_err(|_| {
                        format!(
                            "{predicate} is applied at {found} and at {sort}, and one relation \
                             parameter is one function at one sort"
                        )
                    })?,
                    None => at[position] = Some(sort),
                }
            }
        }
        let missing: Vec<String> = at
            .iter()
            .enumerate()
            .filter(|&(_, sort)| sort.is_none())
            .map(|(position, _)| format!("argument {}", position + 1))
            .collect();
        if !missing.is_empty() {
            return Err(format!(
                "{predicate} is applied by no clause of the relation at {}, so the declaration \
                 fixes no sort for it",
                missing.join(", ")
            ));
        }
        held.push(
            at.into_iter()
                .map(|sort| sort.expect("every position is applied"))
                .collect(),
        );
    }
    Ok(held)
}

/// One clause's variables at the sorts its columns give them, and every premise elaborated there.
fn check_clause(
    name: &str,
    clause: &RelationClause,
    held: &Registered,
    env: &crate::env::Env,
    sorts: &mut Sorts,
) -> Result<Checked, String> {
    if clause.args.len() != held.predicates.len() + held.columns.len() {
        return Err(format!(
            "{name} takes {} argument(s), and the clause {} applies it to {}: a clause of a relation \
             is the least set's one instance, applied to the relation's own tuple",
            held.predicates.len() + held.columns.len(),
            clause.name,
            clause.args.len()
        ));
    }
    for (slot, argument) in held.layout.iter().zip(&clause.args) {
        let Slot::Predicate(index) = slot else {
            continue;
        };
        let (predicate, _) = &held.predicates[*index];
        let Term::Var(written) = argument else {
            return Err(format!(
                "{name}'s clause {} applies it to `{argument}`, and its relation parameter \
                 {predicate} is a relation's own name",
                clause.name
            ));
        };
        if written != predicate {
            return Err(format!(
                "{name}'s clause {} applies it to {written}, and {name}'s relation parameter is \
                 {predicate}",
                clause.name
            ));
        }
    }
    let mut variables: Vec<(Name, SortName)> = Vec::new();
    for (var, sort) in &clause.binders {
        bind_variable(&mut variables, var, sort)?;
    }
    relation_variables(name, clause, &clause.args, held, &mut variables, env)?;
    for premise in &clause.premises {
        if let Formula::Atom(Atom::Call(called, args)) = premise
            && *called == name
        {
            relation_variables(name, clause, args, held, &mut variables, env)?;
        } else if crate::subst::mentions(premise, name) {
            return Err(format!(
                "{name}'s clause {} assumes `{premise}`, and a relation recurs only as a premise of \
                 its own application",
                clause.name
            ));
        }
    }
    let mut scope = Scope::default();
    for (var, sort) in &variables {
        scope.bind(var.clone(), env.sort_of_name(sort));
    }
    let mut premises = Vec::with_capacity(clause.premises.len());
    let mut recursive = Vec::with_capacity(clause.premises.len());
    for premise in &clause.premises {
        if let Formula::Atom(Atom::Call(called, args)) = premise
            && *called == name
        {
            // An application of the relation is one premise, and its tuple is bound.
            for argument in args {
                for var in crate::subst::own_vars_term(argument) {
                    unknown(name, clause, &var, &scope, held, env)?;
                }
            }
            let provided: BTreeMap<Name, Term> = held.column_arguments(args).into_iter().collect();
            for (slot, argument) in held.layout.iter().zip(args) {
                let Slot::Column(index) = slot else {
                    continue;
                };
                let (column_name, written) = &held.columns[*index];
                let found =
                    crate::env::sort_of(argument, &scope, env, sorts, &mut crate::env::Quiet)
                        .map_err(|reason| {
                            format!(
                                "{name}'s clause {} assumes `{premise}`: {reason}",
                                clause.name
                            )
                        })?;
                let instantiated = crate::function::written_sort_with(written, &provided)?;
                let wanted = env.sort_of_name(&instantiated);
                let found = sorts.find(&found);
                sorts.unify(&found, &wanted).map_err(|_| {
                    format!(
                        "{name}'s clause {} assumes `{premise}`, which applies it to `{argument}` \
                         at {found}, and its column {column_name} is written at {written}: the \
                         value's index does not match the premise's index",
                        clause.name
                    )
                })?;
            }
            premises.push(premise.clone());
            recursive.push(true);
            continue;
        }
        for var in free_premise(premise) {
            unknown(name, clause, &var, &scope, held, env)?;
        }
        crate::env::well_sorted(premise, &scope, env, sorts, &mut crate::env::Quiet).map_err(
            |reason| {
                format!(
                    "{name}'s clause {} assumes `{premise}`: {reason}",
                    clause.name
                )
            },
        )?;
        premises.push(premise.clone());
        recursive.push(false);
    }
    // The conclusion is elaborated last, so a clause may close at a constructor application.
    let column_arguments: BTreeMap<Name, Term> =
        held.column_arguments(&clause.args).into_iter().collect();
    let mut column = 0;
    for (position, argument) in clause.args.iter().enumerate() {
        if matches!(held.layout[position], Slot::Predicate(_)) {
            continue;
        }
        for var in crate::subst::own_vars_term(argument) {
            unknown(name, clause, &var, &scope, held, env)?;
        }
        let found = crate::env::sort_of(argument, &scope, env, sorts, &mut crate::env::Quiet)
            .map_err(|reason| {
                format!(
                    "{name}'s clause {} closes at `{argument}`, and it is no value: {reason}",
                    clause.name
                )
            })?;
        let (column_name, written) = &held.columns[column];
        let instantiated = crate::function::written_sort_with(written, &column_arguments)?;
        let wanted = env.sort_of_name(&instantiated);
        let found = sorts.find(&found);
        sorts.unify(&found, &wanted).map_err(|_| {
            if matches!(written, SortName::Indexed(..)) {
                format!(
                    "{name}'s clause {} closes at `{argument}`, which is {found}, and its column \
                     {column_name} is written at {written}: the value's index does not match the \
                     clause's index",
                    clause.name
                )
            } else {
                format!(
                    "{name}'s clause {} closes at `{argument}`, which is {found}, and its column \
                     {column_name} is written at {wanted}",
                    clause.name
                )
            }
        })?;
        column += 1;
    }
    Ok(Checked {
        premises,
        recursive,
        args: clause.args.clone(),
        variables,
    })
}

/// A clause variable at its sort, refusing a second sort for it.
fn bind_variable(
    variables: &mut Vec<(Name, SortName)>,
    var: &str,
    sort: &SortName,
) -> Result<(), String> {
    match variables.iter().find(|(seen, _)| seen == var) {
        Some((_, seen)) if seen != sort => Err(format!(
            "{var} is bound at {seen} and at {sort}, and one variable is one value"
        )),
        Some(_) => Ok(()),
        None => {
            variables.push((var.to_owned(), sort.clone()));
            Ok(())
        }
    }
}

/// A variable the clause never gave a sort: only a column, or a clause's own binder list, does.
fn unknown(
    name: &str,
    clause: &RelationClause,
    var: &str,
    scope: &Scope,
    held: &Registered,
    env: &crate::env::Env,
) -> Result<(), String> {
    if scope.sort(var).is_some()
        || held.predicates.iter().any(|(held, _)| held == var)
        || env.declares(var)
    {
        return Ok(());
    }
    Err(format!(
        "{name}'s clause {} names {var}, and only a column of {name} or the clause's own binders \
         give a clause variable its sort",
        clause.name
    ))
}

/// The position among an application's arguments that a relation parameter fills.
fn free_premise(premise: &Formula) -> std::collections::BTreeSet<Name> {
    match premise {
        Formula::Atom(Atom::Call(_, args)) => {
            let mut names = std::collections::BTreeSet::new();
            for argument in args {
                names.extend(crate::subst::own_vars_term(argument));
            }
            names
        }
        other => crate::subst::free_vars(other),
    }
}

/// Each variable of an application of the relation, at its column's sort.
fn relation_variables(
    name: &str,
    clause: &RelationClause,
    args: &[Term],
    held: &Registered,
    variables: &mut Vec<(Name, SortName)>,
    env: &crate::env::Env,
) -> Result<(), String> {
    if args.len() != held.predicates.len() + held.columns.len() {
        return Err(format!(
            "{name}'s clause {} applies it to {} argument(s), and its tuple is {}",
            clause.name,
            args.len(),
            held.columns.len()
        ));
    }
    let provided: BTreeMap<Name, Term> = held.column_arguments(args).into_iter().collect();
    for (slot, argument) in held.layout.iter().zip(args) {
        let Slot::Column(index) = slot else {
            continue;
        };
        let (_, sort) = &held.columns[*index];
        let Term::Var(var) = argument else {
            // A constructor application: read at the column's sort once its variables are bound.
            continue;
        };
        // A declared name is the constant it names, `List_nil`, and no variable of the clause.
        if env.declares(var) {
            continue;
        }
        let sort = crate::function::written_sort_with(sort, &provided)?;
        bind_variable(variables, var, &sort)?;
    }
    Ok(())
}

/// Every term a value-parameterized or indexed relation column names is an earlier column at its
/// sort, so a clause fixes the column's value by its tuple; a variable no earlier column binds is
/// refused with the column and the parameter or index named.
fn check_indexed_columns(
    name: &str,
    columns: &[(Name, SortName)],
    env: &crate::env::Env,
) -> Result<(), String> {
    for (position, (column, sort)) in columns.iter().enumerate() {
        let SortName::Indexed(family, _, terms) = sort else {
            continue;
        };
        let Some(data) = env.datatype(family) else {
            continue;
        };
        let leading = data.value_params.len();
        let expected = leading + data.indices.len();
        if terms.len() != expected {
            return Err(format!(
                "{name}'s column {column} is at {family} with {} term(s), and {family} has \
                 {leading} value parameter(s) and {} index component(s)",
                terms.len(),
                data.indices.len()
            ));
        }
        for (component, term) in terms[..leading].iter().enumerate() {
            let value_sort = &data.value_params[component].sort;
            for variable in variables_of(term) {
                if env.declares(&variable) {
                    continue;
                }
                let Some(earlier) = columns[..position]
                    .iter()
                    .find(|(held, _)| held == &variable)
                else {
                    return Err(format!(
                        "{name}'s column {column} is written at {sort}, whose value parameter \
                         `{term}` names {variable}, and {variable} is no earlier column of {name}: \
                         a value-parameterized column's value is one of the relation's own columns"
                    ));
                };
                if &earlier.1 != value_sort {
                    return Err(format!(
                        "{name}'s column {column} is written at {sort}, whose value parameter \
                         `{term}` names {variable}, and {variable} is at {}, not the value \
                         parameter's sort {value_sort}",
                        earlier.1
                    ));
                }
            }
        }
        for (component, term) in terms[leading..].iter().enumerate() {
            for variable in variables_of(term) {
                if env.declares(&variable) {
                    continue;
                }
                let Some(earlier) = columns[..position]
                    .iter()
                    .find(|(held, _)| held == &variable)
                else {
                    return Err(format!(
                        "{name}'s column {column} is written at {sort}, whose index `{term}` names \
                         {variable}, and {variable} is no earlier column of {name}: an indexed \
                         column's index is one of the relation's own columns"
                    ));
                };
                let index_sort = &data.indices[component].sort;
                if &earlier.1 != index_sort {
                    return Err(format!(
                        "{name}'s column {column} is written at {sort}, whose index `{term}` names \
                         {variable}, and {variable} is at {}, not the index sort {index_sort}",
                        earlier.1
                    ));
                }
            }
        }
    }
    Ok(())
}

fn variables_of(term: &Term) -> BTreeSet<Name> {
    let mut variables = BTreeSet::new();
    index_variables(term, &mut variables);
    variables
}

fn index_variables(term: &Term, into: &mut BTreeSet<Name>) {
    match term {
        Term::Var(name) => {
            into.insert(name.clone());
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            index_variables(a, into);
            index_variables(b, into);
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for argument in args {
                index_variables(argument, into);
            }
        }
        _ => {}
    }
}

/// The clause's variables bound by `all`, in the order they first appear, at the sorts this
/// citation instantiates the declaration's parameters at.
fn bind(variables: &[(Name, SortName)], stated: Formula, instantiation: &Instantiation) -> Formula {
    let mut stated = stated;
    for (var, sort) in variables.iter().rev() {
        stated = Formula::All(Bind {
            var: var.clone(),
            set: ast::sort::constant(&instantiation.name(sort)),
            body: stated.boxed(),
        });
    }
    stated
}
