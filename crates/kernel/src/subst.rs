use std::collections::{BTreeMap, BTreeSet};

use ast::decl::Pattern;
use ast::{
    Atom, Bind, FBind, FoldBind, Formula, FormulaLet, MatchArm, Name, SortName, TBind, Term,
    TermLet,
};

/// Whether a variable collection reads a comprehension's body: the free variables of a term do, and
/// the names a relation's own sort is the sort of do not, since a body is a statement whose own
/// relations hold its names.
#[derive(Clone, Copy)]
enum Reach {
    Everywhere,
    Own,
}

/// The free variables of a term, so a substitution can tell whether it would capture one.
pub fn term_vars(term: &Term) -> BTreeSet<Name> {
    let mut free = BTreeSet::new();
    collect_term(term, &mut free, Reach::Everywhere);
    free
}

fn collect_term(term: &Term, free: &mut BTreeSet<Name>, reach: Reach) {
    match term {
        Term::Var(name) => {
            free.insert(name.clone());
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for arg in args {
                collect_term(arg, free, reach);
            }
        }
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Absurd => {}
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            collect_term(a, free, reach);
            collect_term(b, free, reach);
        }
        Term::Comprehend(bind) => collect_comprehend(bind, free, reach),
        Term::Union(a, b) | Term::Inter(a, b) => {
            collect_term(a, free, reach);
            collect_term(b, free, reach);
        }
        Term::Power(inner) => collect_term(inner, free, reach),
        Term::Universe(inner) => collect_term(inner, free, reach),
        Term::SUnion(inner) => collect_term(inner, free, reach),
        Term::PairSet(left, right) => {
            collect_term(left, free, reach);
            collect_term(right, free, reach);
        }
        Term::Pair(left, right) => {
            collect_term(left, free, reach);
            collect_term(right, free, reach);
        }
        Term::Seq(sort) => {
            for term in sort_terms(sort) {
                collect_term(term, free, reach);
            }
        }
        Term::Nil => {}
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            collect_term(head, free, reach);
            collect_term(tail, free, reach);
        }
        Term::Nth(head, tail, fallback) => {
            collect_term(head, free, reach);
            collect_term(tail, free, reach);
            collect_term(fallback, free, reach);
        }
        Term::Repeat(head, count) => {
            collect_term(head, free, reach);
            collect_term(count, free, reach);
        }
        Term::Gfold(carrier, op, identity, sequence) => {
            collect_term(carrier, free, reach);
            collect_term(op, free, reach);
            collect_term(identity, free, reach);
            collect_term(sequence, free, reach);
        }
        Term::Powers(carrier, op, identity, head, count) => {
            collect_term(carrier, free, reach);
            collect_term(op, free, reach);
            collect_term(identity, free, reach);
            collect_term(head, free, reach);
            collect_term(count, free, reach);
        }
        Term::OfFn(count, index) => {
            collect_term(count, free, reach);
            let mut inner = BTreeSet::new();
            collect_term(&index.body, &mut inner, reach);
            free.extend(inner.into_iter().filter(|name| *name != index.var));
        }
        Term::Filter(sequence, entry) => {
            collect_term(sequence, free, reach);
            if let Reach::Everywhere = reach {
                let mut inner = BTreeSet::new();
                collect(&entry.body, &mut inner);
                inner.remove(&entry.var);
                free.extend(inner);
            }
        }
        Term::The(described, fallback) => {
            collect_term(fallback, free, reach);
            if let Reach::Everywhere = reach {
                let mut inner = BTreeSet::new();
                collect(&described.body, &mut inner);
                inner.remove(&described.var);
                free.extend(inner);
            }
        }
        Term::Cond(condition, first, second) => {
            collect(condition, free);
            collect_term(first, free, reach);
            collect_term(second, free, reach);
        }
        Term::Fold(sequence, identity, bind) => {
            collect_term(sequence, free, reach);
            collect_term(identity, free, reach);
            let mut inner = BTreeSet::new();
            collect_term(&bind.body, &mut inner, reach);
            inner.remove(&bind.entry);
            inner.remove(&bind.acc);
            free.extend(inner);
        }
        Term::Match(scrutinee, arms) => {
            collect_term(scrutinee, free, reach);
            for arm in arms {
                let mut inner = BTreeSet::new();
                collect_term(&arm.term, &mut inner, reach);
                for binder in &arm.binders {
                    inner.remove(binder);
                }
                free.extend(inner);
            }
        }
        Term::Let(bind) => {
            collect_term(&bind.value, free, reach);
            let mut inner = BTreeSet::new();
            collect_term(&bind.body, &mut inner, reach);
            for binder in bind.pattern.binders() {
                inner.remove(&binder);
            }
            free.extend(inner);
        }
        Term::Product(inner) | Term::Length(inner) => collect_term(inner, free, reach),
    }
}

/// A comprehension's names: the set it ranges over always, since that set's element sort is the
/// comprehension's, and the body's only where the body is read.
fn collect_comprehend(bind: &Bind, free: &mut BTreeSet<Name>, reach: Reach) {
    collect_term(&bind.set, free, reach);
    if let Reach::Everywhere = reach {
        let mut inner = BTreeSet::new();
        collect(&bind.body, &mut inner);
        inner.remove(&bind.var);
        free.extend(inner);
    }
}

pub fn free_vars(formula: &Formula) -> BTreeSet<Name> {
    let mut free = BTreeSet::new();
    collect(formula, &mut free);
    free
}

/// The names a term leaves free, so a reader can ask whether an argument lands in a formula. A term
/// with none, a literal, is one no name finds.
pub fn free_vars_term(term: &Term) -> BTreeSet<Name> {
    let mut free = BTreeSet::new();
    collect_term(term, &mut free, Reach::Everywhere);
    free
}

/// The names a term's own sort is the sort of: the variables outside every comprehension it holds,
/// since a comprehension's sort is its element's, so its body's relations hold the body's names.
pub fn own_vars_term(term: &Term) -> BTreeSet<Name> {
    let mut free = BTreeSet::new();
    collect_term(term, &mut free, Reach::Own);
    free
}

fn collect(formula: &Formula, free: &mut BTreeSet<Name>) {
    match formula {
        Formula::Atom(atom) => collect_atom(atom, free),
        Formula::Not(inner) => collect(inner, free),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            collect(a, free);
            collect(b, free);
        }
        Formula::All(bind) | Formula::Some(bind) => collect_bind(bind, free),
        Formula::Let(bind) => {
            collect_term(&bind.value, free, Reach::Everywhere);
            let mut inner = BTreeSet::new();
            collect(&bind.body, &mut inner);
            for binder in bind.pattern.binders() {
                inner.remove(&binder);
            }
            free.extend(inner);
        }
    }
}

fn collect_bind(bind: &Bind, free: &mut BTreeSet<Name>) {
    collect_term(&bind.set, free, Reach::Everywhere);
    let mut inner = BTreeSet::new();
    collect(&bind.body, &mut inner);
    inner.remove(&bind.var);
    free.extend(inner);
}

fn collect_atom(atom: &Atom, free: &mut BTreeSet<Name>) {
    match atom {
        Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
            collect_term(a, free, Reach::Everywhere);
            collect_term(b, free, Reach::Everywhere);
        }
        Atom::Call(_, args) => {
            for arg in args {
                collect_term(arg, free, Reach::Everywhere);
            }
        }
        Atom::Falsum => {}
    }
}

/// Every name the substitution engine may invent, so a bound name never collides with one.
#[derive(Default)]
pub struct Fresh {
    used: BTreeSet<Name>,
}

/// The separator between an invented name's base and index: the surface `ident` stops at it, so no
/// written name spells it, and Lean takes it in an identifier after the first character, so the
/// emitted name elaborates. The index is digits, so the last one recovers the base.
const SEPARATOR: char = '?';

impl Fresh {
    pub fn seed(&mut self, names: impl IntoIterator<Item = Name>) {
        self.used.extend(names);
    }

    /// A name for `base` that no seeded name collides with.
    pub(crate) fn next(&mut self, base: &str) -> Name {
        let mut index = 0;
        loop {
            let candidate = format!("{base}{SEPARATOR}{index}");
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
            index += 1;
        }
    }
}

/// The formula with every binder renamed to its own depth, as `canonical` does it for a term.
pub fn canonical_formula(formula: &Formula) -> Formula {
    let mut bound = BTreeMap::new();
    let mut next = 0;
    rename_atom_in_formula(formula, &mut bound, &mut next)
}

/// The term with every binder renamed to its own depth, so two terms that differ only in the names
/// they bind are one term. A canonical name carries `#`, which no written and no invented name
/// spells, so it captures nothing.
pub fn canonical(term: &Term) -> Term {
    let mut bound = BTreeMap::new();
    let mut next = 0;
    rename_binders(term, &mut bound, &mut next)
}

fn canonical_name(next: &mut usize) -> Name {
    let name = format!("#{next}");
    *next += 1;
    name
}

/// Every index term a sort carries, so the variable walks reach into a `Seq(Tree(A, k))` binder set.
fn sort_terms(sort: &SortName) -> Vec<&Term> {
    let mut into = Vec::new();
    collect_sort_terms(sort, &mut into);
    into
}

fn collect_sort_terms<'a>(sort: &'a SortName, into: &mut Vec<&'a Term>) {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => collect_sort_terms(inner, into),
        SortName::Product(left, right) => {
            collect_sort_terms(left, into);
            collect_sort_terms(right, into);
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                collect_sort_terms(argument, into);
            }
        }
        SortName::Indexed(_, arguments, terms) => {
            for argument in arguments {
                collect_sort_terms(argument, into);
            }
            for term in terms {
                into.push(term);
            }
        }
        _ => {}
    }
}

fn map_sort_terms(sort: &SortName, map: &mut impl FnMut(&Term) -> Term) -> SortName {
    match sort {
        SortName::Seq(inner) => SortName::Seq(Box::new(map_sort_terms(inner, map))),
        SortName::Set(inner) => SortName::Set(Box::new(map_sort_terms(inner, map))),
        SortName::Product(left, right) => SortName::Product(
            Box::new(map_sort_terms(left, map)),
            Box::new(map_sort_terms(right, map)),
        ),
        SortName::Applied(name, arguments) => SortName::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| map_sort_terms(argument, map))
                .collect(),
        ),
        SortName::Indexed(name, arguments, terms) => SortName::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| map_sort_terms(argument, map))
                .collect(),
            terms.iter().map(map).collect(),
        ),
        other => other.clone(),
    }
}

fn rename_binders(term: &Term, bound: &mut BTreeMap<Name, Name>, next: &mut usize) -> Term {
    match term {
        Term::Var(name) => Term::Var(bound.get(name).cloned().unwrap_or_else(|| name.clone())),
        Term::Call(name, args) => Term::Call(name.clone(), rename_all(args, bound, next)),
        Term::Apply(name, args) => Term::Apply(name.clone(), rename_all(args, bound, next)),
        Term::Int(value) => Term::Int(*value),
        Term::Rat(value) => Term::Rat(*value),
        Term::Imag(value) => Term::Imag(*value),
        Term::Ints => Term::Ints,
        Term::Rats => Term::Rats,
        Term::Reals => Term::Reals,
        Term::Complexes => Term::Complexes,
        Term::Any => Term::Any,
        Term::Opaque(name) => Term::Opaque(name.clone()),
        Term::Empty => Term::Empty,
        Term::Absurd => Term::Absurd,
        Term::Seq(sort) => Term::Seq(Box::new(map_sort_terms(sort, &mut |term| {
            rename_binders(term, bound, next)
        }))),
        Term::Nil => Term::Nil,
        Term::Add(a, b) => Term::Add(
            rename_binders(a, bound, next).boxed(),
            rename_binders(b, bound, next).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            rename_binders(a, bound, next).boxed(),
            rename_binders(b, bound, next).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            rename_binders(a, bound, next).boxed(),
            rename_binders(b, bound, next).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            rename_binders(a, bound, next).boxed(),
            rename_binders(b, bound, next).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            rename_binders(a, bound, next).boxed(),
            rename_binders(b, bound, next).boxed(),
        ),
        Term::Power(inner) => Term::Power(rename_binders(inner, bound, next).boxed()),
        Term::Universe(inner) => Term::Universe(rename_binders(inner, bound, next).boxed()),
        Term::SUnion(inner) => Term::SUnion(rename_binders(inner, bound, next).boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            rename_binders(left, bound, next).boxed(),
            rename_binders(right, bound, next).boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            rename_binders(left, bound, next).boxed(),
            rename_binders(right, bound, next).boxed(),
        ),
        Term::Product(inner) => Term::Product(rename_binders(inner, bound, next).boxed()),
        Term::Length(inner) => Term::Length(rename_binders(inner, bound, next).boxed()),
        Term::Cons(head, tail) => Term::Cons(
            rename_binders(head, bound, next).boxed(),
            rename_binders(tail, bound, next).boxed(),
        ),
        Term::Nth(list, index, fallback) => Term::Nth(
            rename_binders(list, bound, next).boxed(),
            rename_binders(index, bound, next).boxed(),
            rename_binders(fallback, bound, next).boxed(),
        ),
        Term::Append(left, right) => Term::Append(
            rename_binders(left, bound, next).boxed(),
            rename_binders(right, bound, next).boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            rename_binders(head, bound, next).boxed(),
            rename_binders(count, bound, next).boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            rename_binders(carrier, bound, next).boxed(),
            rename_binders(op, bound, next).boxed(),
            rename_binders(identity, bound, next).boxed(),
            rename_binders(sequence, bound, next).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            rename_binders(carrier, bound, next).boxed(),
            rename_binders(op, bound, next).boxed(),
            rename_binders(identity, bound, next).boxed(),
            rename_binders(head, bound, next).boxed(),
            rename_binders(count, bound, next).boxed(),
        ),
        Term::OfFn(count, index) => {
            let count = rename_binders(count, bound, next).boxed();
            let fresh = canonical_name(next);
            let held = bound.insert(index.var.clone(), fresh.clone());
            let body = rename_binders(&index.body, bound, next).boxed();
            match held {
                Some(previous) => {
                    bound.insert(index.var.clone(), previous);
                }
                None => {
                    bound.remove(&index.var);
                }
            }
            Term::OfFn(count, Box::new(TBind { var: fresh, body }))
        }
        Term::Filter(sequence, entry) => {
            let sequence = rename_binders(sequence, bound, next).boxed();
            let fresh = canonical_name(next);
            let held = bound.insert(entry.var.clone(), fresh.clone());
            let body = rename_atom_in_formula(&entry.body, bound, next).boxed();
            match held {
                Some(previous) => {
                    bound.insert(entry.var.clone(), previous);
                }
                None => {
                    bound.remove(&entry.var);
                }
            }
            Term::Filter(sequence, Box::new(FBind { var: fresh, body }))
        }
        Term::The(described, fallback) => {
            let fresh = canonical_name(next);
            let held = bound.insert(described.var.clone(), fresh.clone());
            let body = rename_atom_in_formula(&described.body, bound, next).boxed();
            match held {
                Some(previous) => {
                    bound.insert(described.var.clone(), previous);
                }
                None => {
                    bound.remove(&described.var);
                }
            }
            Term::The(
                Box::new(FBind { var: fresh, body }),
                rename_binders(fallback, bound, next).boxed(),
            )
        }
        Term::Cond(condition, first, second) => Term::Cond(
            rename_atom_in_formula(condition, bound, next).boxed(),
            rename_binders(first, bound, next).boxed(),
            rename_binders(second, bound, next).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => {
            let sequence = rename_binders(sequence, bound, next).boxed();
            let identity = rename_binders(identity, bound, next).boxed();
            let entry = canonical_name(next);
            let acc = canonical_name(next);
            let held_entry = bound.insert(bind.entry.clone(), entry.clone());
            let held_acc = bound.insert(bind.acc.clone(), acc.clone());
            let body = rename_binders(&bind.body, bound, next).boxed();
            match held_acc {
                Some(previous) => {
                    bound.insert(bind.acc.clone(), previous);
                }
                None => {
                    bound.remove(&bind.acc);
                }
            }
            match held_entry {
                Some(previous) => {
                    bound.insert(bind.entry.clone(), previous);
                }
                None => {
                    bound.remove(&bind.entry);
                }
            }
            Term::Fold(sequence, identity, Box::new(FoldBind { entry, acc, body }))
        }
        Term::Match(scrutinee, arms) => {
            let scrutinee = rename_binders(scrutinee, bound, next).boxed();
            let arms = arms
                .iter()
                .map(|arm| {
                    let binders: Vec<Name> =
                        arm.binders.iter().map(|_| canonical_name(next)).collect();
                    let mut patterns = arm.patterns.clone();
                    let mut held = Vec::new();
                    for (old, fresh) in arm.binders.iter().zip(&binders) {
                        patterns = patterns
                            .iter()
                            .map(|pattern| pattern.rename(old, fresh))
                            .collect();
                        held.push((old.clone(), bound.insert(old.clone(), fresh.clone())));
                    }
                    let body = rename_binders(&arm.term, bound, next).boxed();
                    for (old, previous) in held.into_iter().rev() {
                        match previous {
                            Some(previous) => {
                                bound.insert(old, previous);
                            }
                            None => {
                                bound.remove(&old);
                            }
                        }
                    }
                    MatchArm {
                        constructor: arm.constructor.clone(),
                        patterns,
                        binders,
                        term: body,
                    }
                })
                .collect();
            Term::Match(scrutinee, arms)
        }
        Term::Let(bind) => {
            let value = rename_binders(&bind.value, bound, next).boxed();
            let mut pattern = bind.pattern.clone();
            let mut held = Vec::new();
            for old in bind.pattern.binders() {
                let fresh = canonical_name(next);
                pattern = pattern.rename(&old, &fresh);
                let previous = bound.insert(old.clone(), fresh);
                held.push((old, previous));
            }
            let body = rename_binders(&bind.body, bound, next).boxed();
            for (old, previous) in held.into_iter().rev() {
                match previous {
                    Some(previous) => {
                        bound.insert(old, previous);
                    }
                    None => {
                        bound.remove(&old);
                    }
                }
            }
            Term::Let(Box::new(TermLet {
                pattern,
                value,
                body,
            }))
        }
        Term::Comprehend(bind) => {
            let set = rename_binders(&bind.set, bound, next).boxed();
            let fresh = canonical_name(next);
            let held = bound.insert(bind.var.clone(), fresh.clone());
            let body = rename_atom_in_formula(&bind.body, bound, next).boxed();
            match held {
                Some(previous) => {
                    bound.insert(bind.var.clone(), previous);
                }
                None => {
                    bound.remove(&bind.var);
                }
            }
            Term::Comprehend(Box::new(Bind {
                var: fresh,
                set: *set,
                body: body.boxed(),
            }))
        }
    }
}

fn rename_all(args: &[Term], bound: &mut BTreeMap<Name, Name>, next: &mut usize) -> Vec<Term> {
    args.iter()
        .map(|arg| rename_binders(arg, bound, next))
        .collect()
}

fn rename_atom_in_formula(
    formula: &Formula,
    bound: &mut BTreeMap<Name, Name>,
    next: &mut usize,
) -> Formula {
    match formula {
        Formula::Atom(Atom::Eq(a, b)) => Formula::Atom(Atom::Eq(
            rename_binders(a, bound, next),
            rename_binders(b, bound, next),
        )),
        Formula::Atom(Atom::Lt(a, b)) => Formula::Atom(Atom::Lt(
            rename_binders(a, bound, next),
            rename_binders(b, bound, next),
        )),
        Formula::Atom(Atom::In(a, b)) => Formula::Atom(Atom::In(
            rename_binders(a, bound, next),
            rename_binders(b, bound, next),
        )),
        Formula::Atom(Atom::Call(name, args)) => {
            Formula::Atom(Atom::Call(name.clone(), rename_all(args, bound, next)))
        }
        Formula::Atom(Atom::Falsum) => Formula::falsum(),
        Formula::Not(inner) => Formula::Not(rename_atom_in_formula(inner, bound, next).boxed()),
        Formula::And(a, b) => Formula::And(
            rename_atom_in_formula(a, bound, next).boxed(),
            rename_atom_in_formula(b, bound, next).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            rename_atom_in_formula(a, bound, next).boxed(),
            rename_atom_in_formula(b, bound, next).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            rename_atom_in_formula(a, bound, next).boxed(),
            rename_atom_in_formula(b, bound, next).boxed(),
        ),
        Formula::All(bind) | Formula::Some(bind) => {
            let set = rename_binders(&bind.set, bound, next).boxed();
            let fresh = canonical_name(next);
            let held = bound.insert(bind.var.clone(), fresh.clone());
            let body = rename_atom_in_formula(&bind.body, bound, next).boxed();
            match held {
                Some(previous) => {
                    bound.insert(bind.var.clone(), previous);
                }
                None => {
                    bound.remove(&bind.var);
                }
            }
            let rebuilt = Bind {
                var: fresh,
                set: *set,
                body: body.boxed(),
            };
            match formula {
                Formula::All(_) => Formula::All(rebuilt),
                _ => Formula::Some(rebuilt),
            }
        }
        Formula::Let(bind) => {
            let value = rename_binders(&bind.value, bound, next).boxed();
            let mut pattern = bind.pattern.clone();
            let mut held = Vec::new();
            for old in bind.pattern.binders() {
                let fresh = canonical_name(next);
                pattern = pattern.rename(&old, &fresh);
                let previous = bound.insert(old.clone(), fresh);
                held.push((old, previous));
            }
            let body = rename_atom_in_formula(&bind.body, bound, next).boxed();
            for (old, previous) in held.into_iter().rev() {
                match previous {
                    Some(previous) => {
                        bound.insert(old, previous);
                    }
                    None => {
                        bound.remove(&old);
                    }
                }
            }
            Formula::Let(Box::new(FormulaLet {
                pattern,
                value,
                body,
            }))
        }
    }
}

/// Replace the free variable `hole` by `to`, renaming bound variables that would capture a name
/// of `to`.
pub fn substitute(formula: &Formula, hole: &str, to: &Term, fresh: &mut Fresh) -> Formula {
    fresh.seed(term_names(to));
    fresh.seed(formula_names(formula));
    subst_formula(formula, hole, to, fresh)
}

pub fn substitute_term(term: &Term, hole: &str, to: &Term, fresh: &mut Fresh) -> Term {
    fresh.seed(term_names(to));
    fresh.seed(term_names(term));
    subst_term(term, hole, to, fresh)
}

/// The term `let pattern = value in body` reads as: each binder of the pattern written for the
/// term reading it out of `value`, and a wildcard or nullary constructor pattern as `body` alone.
pub fn expand_term_let(pattern: &Pattern, value: &Term, body: &Term, fresh: &mut Fresh) -> Term {
    let mut expanded = body.clone();
    for binder in pattern.binders() {
        if let Some(term) = pattern.binder_term(value, &binder) {
            expanded = substitute_term(&expanded, &binder, &term, fresh);
        }
    }
    expanded
}

/// The formula `let pattern = value in body` reads as, as `expand_term_let`.
pub fn expand_formula_let(
    pattern: &Pattern,
    value: &Term,
    body: &Formula,
    fresh: &mut Fresh,
) -> Formula {
    let mut expanded = body.clone();
    for binder in pattern.binders() {
        if let Some(term) = pattern.binder_term(value, &binder) {
            expanded = substitute(&expanded, &binder, &term, fresh);
        }
    }
    expanded
}

/// What one parameter is replaced by: a term for a value parameter, a body for a predicate one.
pub enum Instantiation {
    Value(Term),
    Predicate { holes: Option<Holes>, body: Formula },
}

impl Instantiation {
    /// Every name the argument mentions, so the name a formal takes cannot collide with one.
    fn seed(&self, fresh: &mut Fresh) {
        match self {
            Instantiation::Value(term) => fresh.seed(term_names(term)),
            Instantiation::Predicate { body, .. } => fresh.seed(formula_names(body)),
        }
    }
}

/// An argument's holes, in the order the parameter applies them, and the names it leaves to the
/// scope that encloses every occurrence. Every site reads hole `i` as its own argument `i` and every
/// fixed name as itself.
#[derive(Clone)]
pub struct Holes {
    pub holes: Vec<Name>,
    pub fixed: BTreeSet<Name>,
}

/// The argument's statement at one site: its holes read as the site's arguments, in order. A site
/// term may not name a fixed name, and several holes take fresh names first, so no hole's filling
/// rewrites the term another was filled with.
pub fn at_site(
    written: &str,
    body: &Formula,
    holes: &Holes,
    to: &[Term],
) -> Result<Formula, String> {
    if to.len() != holes.holes.len() {
        return Err(format!(
            "the argument for {written} names {} holes, and this application supplies {} arguments",
            holes.holes.len(),
            to.len()
        ));
    }
    let mut named = BTreeSet::new();
    for term in to {
        named.extend(term_names(term));
    }
    let taken: Vec<&Name> = holes.fixed.intersection(&named).collect();
    if !taken.is_empty() {
        let taken: Vec<&str> = taken.iter().map(|name| name.as_str()).collect();
        let supplied: Vec<String> = to.iter().map(ToString::to_string).collect();
        return Err(format!(
            "the argument for {written} fixes `{}`, and `{}` names it",
            taken.join("`, `"),
            supplied.join(", ")
        ));
    }
    if let ([hole], [term]) = (holes.holes.as_slice(), to) {
        return Ok(substitute(body, hole, term, &mut Fresh::default()));
    }
    let mut fresh = Fresh::default();
    fresh.seed(formula_names(body));
    for term in to {
        fresh.seed(term_names(term));
    }
    let held: Vec<Name> = holes.holes.iter().map(|hole| fresh.next(hole)).collect();
    let mut out = body.clone();
    for (hole, held) in holes.holes.iter().zip(&held) {
        out = substitute(&out, hole, &Term::Var(held.clone()), &mut fresh);
    }
    for (held, term) in held.iter().zip(to) {
        out = substitute(&out, held, term, &mut fresh);
    }
    Ok(out)
}

/// The variable a renamed predicate formal is applied to, so that the walker which applies a
/// predicate argument renames a formal's call sites as well as its term occurrences.
const APPLIED: &str = "x";

/// `formula` with the formal renamed to `to`, before any argument goes in.
fn rename_formal(
    formula: &Formula,
    formal: &str,
    argument: &Instantiation,
    to: &Name,
    fresh: &mut Fresh,
) -> Result<Formula, String> {
    let Instantiation::Predicate { holes, .. } = argument else {
        return Ok(formula.rename(formal, to));
    };
    let Some(holes) = holes else {
        let bare = Formula::Atom(Atom::Call(to.clone(), Vec::new()));
        return substitute_predicate(formula, formal, formal, None, &bare, fresh);
    };
    // One hole keeps the written placeholder; several take names no argument spells, so the
    // formal's own calls can be rebuilt with one placeholder per argument.
    let applied: Vec<Name> = match holes.holes.as_slice() {
        [_] => vec![APPLIED.to_owned()],
        _ => (0..holes.holes.len())
            .map(|_| fresh.next(APPLIED))
            .collect(),
    };
    let call = Formula::Atom(Atom::Call(
        to.clone(),
        applied.iter().map(|name| Term::Var(name.clone())).collect(),
    ));
    let held = Holes {
        holes: applied,
        fixed: BTreeSet::new(),
    };
    substitute_predicate(formula, formal, formal, Some(&held), &call, fresh)
}

/// Replace every parameter of a body at once.
///
/// Every formal is renamed before any argument goes in, so parameter order cannot change the result.
fn instantiate_each<T, A>(
    body: &T,
    params: &[(&str, A)],
    fresh: &mut Fresh,
    rename: impl Fn(&T, &str, &A, &Name, &mut Fresh) -> Result<T, String>,
    replace: impl Fn(&T, &str, &Name, &A, &mut Fresh) -> Result<T, String>,
) -> Result<T, String>
where
    T: Clone,
{
    let formals: Vec<Name> = params.iter().map(|(name, _)| fresh.next(name)).collect();
    let mut taken = body.clone();
    for ((formal, argument), fresh_name) in params.iter().zip(&formals) {
        taken = rename(&taken, formal, argument, fresh_name, fresh)?;
    }
    for ((formal, argument), fresh_name) in params.iter().zip(&formals) {
        taken = replace(&taken, formal, fresh_name, argument, fresh)?;
    }
    Ok(taken)
}

/// A formula with every parameter of `params` replaced at once.
/// The entry an index binder names at `index`: its body with the binder's variable read as that
/// index, capture-avoiding, so a body that binds the index name again keeps its own occurrences.
pub fn at_index(index: &TBind, at: &Term) -> Term {
    let mut fresh = Fresh::default();
    fresh.seed(term_names(at));
    substitute_term(&index.body, &index.var, at, &mut fresh)
}

pub fn instantiate(
    formula: &Formula,
    params: &[(&str, Instantiation)],
    fresh: &mut Fresh,
) -> Result<Formula, String> {
    fresh.seed(formula_names(formula));
    for (_, argument) in params {
        argument.seed(fresh);
    }
    instantiate_each(
        formula,
        params,
        fresh,
        rename_formal,
        |body, written, fresh_name, argument, fresh| match argument {
            Instantiation::Value(term) => Ok(substitute(body, fresh_name, term, fresh)),
            Instantiation::Predicate {
                holes,
                body: applied,
                ..
            } => substitute_predicate(body, fresh_name, written, holes.as_ref(), applied, fresh),
        },
    )
}

/// A term with every parameter of `params` replaced at once, for a macro that names a set.
pub fn instantiate_term(
    term: &Term,
    params: &[(&str, &Term)],
    fresh: &mut Fresh,
) -> Result<Term, String> {
    fresh.seed(term_names(term));
    for (_, argument) in params {
        fresh.seed(term_names(argument));
    }
    instantiate_each(
        term,
        params,
        fresh,
        |body, formal, _, to, _| Ok(body.rename(formal, to)),
        |body, _, fresh_name, argument, fresh| {
            Ok(substitute_term(body, fresh_name, argument, fresh))
        },
    )
}

fn subst_term(term: &Term, hole: &str, to: &Term, fresh: &mut Fresh) -> Term {
    match term {
        Term::Var(name) if name == hole => to.clone(),
        Term::Var(name) => Term::Var(name.clone()),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| subst_term(arg, hole, to, fresh))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| subst_term(arg, hole, to, fresh))
                .collect(),
        ),
        Term::Int(value) => Term::Int(*value),
        Term::Rat(value) => Term::Rat(*value),
        Term::Imag(value) => Term::Imag(*value),
        Term::Ints => Term::Ints,
        Term::Rats => Term::Rats,
        Term::Reals => Term::Reals,
        Term::Complexes => Term::Complexes,
        Term::Any => Term::Any,
        Term::Opaque(name) => Term::Opaque(name.clone()),
        Term::Empty => Term::Empty,
        Term::Absurd => Term::Absurd,
        Term::Add(a, b) => Term::Add(
            subst_term(a, hole, to, fresh).boxed(),
            subst_term(b, hole, to, fresh).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            subst_term(a, hole, to, fresh).boxed(),
            subst_term(b, hole, to, fresh).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            subst_term(a, hole, to, fresh).boxed(),
            subst_term(b, hole, to, fresh).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            subst_term(a, hole, to, fresh).boxed(),
            subst_term(b, hole, to, fresh).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            subst_term(a, hole, to, fresh).boxed(),
            subst_term(b, hole, to, fresh).boxed(),
        ),
        Term::Power(inner) => Term::Power(subst_term(inner, hole, to, fresh).boxed()),
        Term::Universe(inner) => Term::Universe(subst_term(inner, hole, to, fresh).boxed()),
        Term::SUnion(inner) => Term::SUnion(subst_term(inner, hole, to, fresh).boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            subst_term(left, hole, to, fresh).boxed(),
            subst_term(right, hole, to, fresh).boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            subst_term(left, hole, to, fresh).boxed(),
            subst_term(right, hole, to, fresh).boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(subst_bind(bind, hole, to, fresh))),
        Term::Seq(sort) => Term::Seq(Box::new(map_sort_terms(sort, &mut |term| {
            subst_term(term, hole, to, fresh)
        }))),
        Term::Nil => Term::Nil,
        Term::Cons(head, tail) => Term::Cons(
            subst_term(head, hole, to, fresh).boxed(),
            subst_term(tail, hole, to, fresh).boxed(),
        ),
        Term::Product(inner) => Term::Product(subst_term(inner, hole, to, fresh).boxed()),
        Term::Length(inner) => Term::Length(subst_term(inner, hole, to, fresh).boxed()),
        Term::Nth(list, index, fallback) => Term::Nth(
            subst_term(list, hole, to, fresh).boxed(),
            subst_term(index, hole, to, fresh).boxed(),
            subst_term(fallback, hole, to, fresh).boxed(),
        ),
        Term::Append(left, right) => Term::Append(
            subst_term(left, hole, to, fresh).boxed(),
            subst_term(right, hole, to, fresh).boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            subst_term(head, hole, to, fresh).boxed(),
            subst_term(count, hole, to, fresh).boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            subst_term(carrier, hole, to, fresh).boxed(),
            subst_term(op, hole, to, fresh).boxed(),
            subst_term(identity, hole, to, fresh).boxed(),
            subst_term(sequence, hole, to, fresh).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            subst_term(carrier, hole, to, fresh).boxed(),
            subst_term(op, hole, to, fresh).boxed(),
            subst_term(identity, hole, to, fresh).boxed(),
            subst_term(head, hole, to, fresh).boxed(),
            subst_term(count, hole, to, fresh).boxed(),
        ),
        Term::OfFn(count, index) => {
            let counted = subst_term(count, hole, to, fresh);
            Term::OfFn(
                counted.boxed(),
                Box::new(subst_index(index, hole, to, fresh, subst_term)),
            )
        }
        Term::Filter(sequence, entry) => {
            let walked = subst_term(sequence, hole, to, fresh);
            Term::Filter(
                walked.boxed(),
                Box::new(subst_entry(entry, hole, to, fresh)),
            )
        }
        Term::The(described, fallback) => Term::The(
            Box::new(subst_entry(described, hole, to, fresh)),
            subst_term(fallback, hole, to, fresh).boxed(),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            subst_formula(condition, hole, to, fresh).boxed(),
            subst_term(first, hole, to, fresh).boxed(),
            subst_term(second, hole, to, fresh).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            subst_term(sequence, hole, to, fresh).boxed(),
            subst_term(identity, hole, to, fresh).boxed(),
            Box::new(subst_fold(bind, hole, to, fresh, subst_term)),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            subst_term(scrutinee, hole, to, fresh).boxed(),
            arms.iter()
                .map(|arm| subst_match_arm(arm, hole, to, fresh, subst_term))
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(subst_term_let(bind, hole, to, fresh, subst_term))),
    }
}

fn subst_term_let(
    bind: &TermLet,
    hole: &str,
    to: &Term,
    fresh: &mut Fresh,
    walk: fn(&Term, &str, &Term, &mut Fresh) -> Term,
) -> TermLet {
    let value = walk(&bind.value, hole, to, fresh);
    let binders = bind.pattern.binders();
    if binders.iter().any(|binder| binder == hole) {
        return TermLet {
            pattern: bind.pattern.clone(),
            value: value.boxed(),
            body: bind.body.clone(),
        };
    }
    let mut pattern = bind.pattern.clone();
    let mut body = bind.body.clone();
    let to_vars = term_vars(to);
    for binder in &binders {
        if to_vars.contains(binder) {
            let renamed = fresh.next(binder);
            pattern = pattern.rename(binder, &renamed);
            body = body.rename(binder, &renamed).boxed();
        }
    }
    TermLet {
        pattern,
        value: value.boxed(),
        body: walk(&body, hole, to, fresh).boxed(),
    }
}

fn subst_match_arm(
    arm: &MatchArm,
    hole: &str,
    to: &Term,
    fresh: &mut Fresh,
    walk: fn(&Term, &str, &Term, &mut Fresh) -> Term,
) -> MatchArm {
    if arm.binders.iter().any(|binder| binder == hole) {
        return arm.clone();
    }
    let mut binders = arm.binders.clone();
    let mut patterns = arm.patterns.clone();
    let mut body = arm.term.clone();
    for binder in binders.iter_mut() {
        if term_vars(to).contains(binder) {
            let renamed = fresh.next(binder);
            body = body.rename(binder, &renamed).boxed();
            patterns = patterns
                .iter()
                .map(|pattern| pattern.rename(binder, &renamed))
                .collect();
            *binder = renamed;
        }
    }
    MatchArm {
        constructor: arm.constructor.clone(),
        patterns,
        binders,
        term: walk(&body, hole, to, fresh).boxed(),
    }
}

fn subst_fold(
    bind: &FoldBind,
    hole: &str,
    to: &Term,
    fresh: &mut Fresh,
    walk: fn(&Term, &str, &Term, &mut Fresh) -> Term,
) -> FoldBind {
    if bind.entry == hole || bind.acc == hole {
        return bind.clone();
    }
    let mut entry = bind.entry.clone();
    let mut acc = bind.acc.clone();
    let mut body = bind.body.clone();
    if term_vars(to).contains(&entry) {
        let renamed = fresh.next(&entry);
        body = body.rename(&entry, &renamed).boxed();
        entry = renamed;
    }
    if term_vars(to).contains(&acc) {
        let renamed = fresh.next(&acc);
        body = body.rename(&acc, &renamed).boxed();
        acc = renamed;
    }
    FoldBind {
        entry,
        acc,
        body: walk(&body, hole, to, fresh).boxed(),
    }
}

/// The term body of an index binder, rebuilt under the two rules a binder owes: a bound variable is
/// no occurrence of a substituted name, and a term substituted under the binder would be captured by
/// a variable it holds, so that variable is renamed first. `walk` is the enclosing substitution.
fn subst_index(
    index: &TBind,
    hole: &str,
    to: &Term,
    fresh: &mut Fresh,
    walk: fn(&Term, &str, &Term, &mut Fresh) -> Term,
) -> TBind {
    if index.var == hole {
        return index.clone();
    }
    let mut var = index.var.clone();
    let mut body = index.body.clone();
    if term_vars(to).contains(&var) {
        let renamed = fresh.next(&var);
        body = body.rename(&var, &renamed).boxed();
        var = renamed;
    }
    TBind {
        var,
        body: walk(&body, hole, to, fresh).boxed(),
    }
}

/// The entry binder of a `filter`, rebuilt under the two rules a binder owes: a bound variable is
/// no occurrence of a substituted name, and a term substituted under the binder would be captured by
/// a variable it holds, so that variable is renamed first.
fn subst_entry(entry: &FBind, hole: &str, to: &Term, fresh: &mut Fresh) -> FBind {
    if entry.var == hole {
        return entry.clone();
    }
    let mut var = entry.var.clone();
    let mut body = entry.body.clone();
    if term_vars(to).contains(&var) {
        let renamed = fresh.next(&var);
        body = body.rename(&var, &renamed).boxed();
        var = renamed;
    }
    FBind {
        var,
        body: subst_formula(&body, hole, to, fresh).boxed(),
    }
}

fn subst_bind(bind: &Bind, hole: &str, to: &Term, fresh: &mut Fresh) -> Bind {
    let set = subst_term(&bind.set, hole, to, fresh);
    if bind.var == hole {
        return Bind {
            var: bind.var.clone(),
            set,
            body: bind.body.clone(),
        };
    }
    let mut var = bind.var.clone();
    let mut body = bind.body.clone();
    if term_vars(to).contains(&var) {
        let renamed = fresh.next(&var);
        body = body.rename(&var, &renamed).boxed();
        var = renamed;
    }
    Bind {
        var,
        set,
        body: subst_formula(&body, hole, to, fresh).boxed(),
    }
}

fn subst_formula(formula: &Formula, hole: &str, to: &Term, fresh: &mut Fresh) -> Formula {
    match formula {
        Formula::Atom(atom) => Formula::Atom(subst_atom(atom, hole, to, fresh)),
        Formula::Not(inner) => Formula::Not(subst_formula(inner, hole, to, fresh).boxed()),
        Formula::And(a, b) => Formula::And(
            subst_formula(a, hole, to, fresh).boxed(),
            subst_formula(b, hole, to, fresh).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            subst_formula(a, hole, to, fresh).boxed(),
            subst_formula(b, hole, to, fresh).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            subst_formula(a, hole, to, fresh).boxed(),
            subst_formula(b, hole, to, fresh).boxed(),
        ),
        Formula::All(bind) => Formula::All(subst_bind(bind, hole, to, fresh)),
        Formula::Some(bind) => Formula::Some(subst_bind(bind, hole, to, fresh)),
        Formula::Let(bind) => Formula::Let(Box::new(subst_formula_let(bind, hole, to, fresh))),
    }
}

fn subst_formula_let(bind: &FormulaLet, hole: &str, to: &Term, fresh: &mut Fresh) -> FormulaLet {
    let value = subst_term(&bind.value, hole, to, fresh);
    let binders = bind.pattern.binders();
    if binders.iter().any(|binder| binder == hole) {
        return FormulaLet {
            pattern: bind.pattern.clone(),
            value: value.boxed(),
            body: bind.body.clone(),
        };
    }
    let mut pattern = bind.pattern.clone();
    let mut body = bind.body.clone();
    let to_vars = term_vars(to);
    for binder in &binders {
        if to_vars.contains(binder) {
            let renamed = fresh.next(binder);
            pattern = pattern.rename(binder, &renamed);
            body = body.rename(binder, &renamed).boxed();
        }
    }
    FormulaLet {
        pattern,
        value: value.boxed(),
        body: subst_formula(&body, hole, to, fresh).boxed(),
    }
}

fn subst_atom(atom: &Atom, hole: &str, to: &Term, fresh: &mut Fresh) -> Atom {
    match atom {
        Atom::Eq(a, b) => Atom::Eq(
            subst_term(a, hole, to, fresh),
            subst_term(b, hole, to, fresh),
        ),
        Atom::Lt(a, b) => Atom::Lt(
            subst_term(a, hole, to, fresh),
            subst_term(b, hole, to, fresh),
        ),
        Atom::In(a, b) => Atom::In(
            subst_term(a, hole, to, fresh),
            subst_term(b, hole, to, fresh),
        ),
        Atom::Call(name, args) => Atom::Call(
            name.clone(),
            args.iter()
                .map(|arg| subst_term(arg, hole, to, fresh))
                .collect(),
        ),
        Atom::Falsum => Atom::Falsum,
    }
}

/// Replace every application of the predicate parameter `name` by `body`: an applied parameter
/// substitutes the site's arguments for the body's holes, in order, and an unapplied one renames
/// the target's binders that would capture one of the body's names.
fn substitute_predicate(
    formula: &Formula,
    name: &str,
    written: &str,
    hole: Option<&Holes>,
    body: &Formula,
    fresh: &mut Fresh,
) -> Result<Formula, String> {
    match hole {
        Some(hole) => walk_predicate(formula, name, written, hole, body, fresh),
        None => Ok(replace_atom(formula, name, body, fresh)),
    }
}

/// The holes an argument fills, and the names it leaves fixed; a declared name is a term.
pub fn predicate_holes(
    written: &str,
    arity: usize,
    body: &Formula,
    bound: &BTreeSet<Name>,
    defined: &dyn Fn(&str) -> bool,
    named: &[Name],
) -> Result<Option<Holes>, String> {
    let free = free_vars(body);
    let variables: Vec<&Name> = free.iter().filter(|name| !defined(name)).collect();
    // A supplied term may not name a free variable, and a declared name is not one.
    let fixed_names =
        || -> BTreeSet<Name> { variables.iter().map(|name| (*name).clone()).collect() };
    let count = || {
        format!(
            "the argument for {written} names {} holes, and the parameter takes {arity}",
            named.len()
        )
    };
    match arity {
        0 => {
            if !named.is_empty() {
                return Err(count());
            }
            if !variables.is_empty() {
                return Err(format!(
                    "the argument for {written} must be a statement with no free variables, not {}",
                    variables.len()
                ));
            }
            Ok(None)
        }
        1 if named.is_empty() => {
            let outside: Vec<&Name> = variables
                .iter()
                .copied()
                .filter(|name| !bound.contains(*name))
                .collect();
            let candidates: Vec<&Name> = if outside.is_empty() {
                variables.clone()
            } else {
                outside
            };
            match candidates.as_slice() {
                [] => Err(format!(
                    "the argument for {written} must have one free variable, and this one is a \
                     statement"
                )),
                [hole] => {
                    let hole = (*hole).clone();
                    let mut fixed = fixed_names();
                    fixed.remove(&hole);
                    Ok(Some(Holes {
                        holes: vec![hole],
                        fixed,
                    }))
                }
                _ => {
                    let names: Vec<&str> = candidates.iter().map(|name| name.as_str()).collect();
                    Err(format!(
                        "the argument for {written} must have one free variable the scope does \
                         not bind, and this one has {}: `{}`",
                        candidates.len(),
                        names.join("`, `")
                    ))
                }
            }
        }
        _ => {
            if named.len() != arity {
                return Err(count());
            }
            for (position, hole) in named.iter().enumerate() {
                if named[..position].contains(hole) {
                    return Err(format!(
                        "the argument for {written} names `{hole}` twice, and one hole is one \
                         variable"
                    ));
                }
                if !variables.contains(&hole) {
                    return Err(format!(
                        "the argument for {written} names `{hole}` as a hole, and it is not free \
                         in the statement"
                    ));
                }
            }
            let ones: Vec<&Name> = variables
                .iter()
                .copied()
                .filter(|name| !named.contains(*name))
                .filter(|name| !bound.contains(*name))
                .collect();
            if !ones.is_empty() {
                let names: Vec<&str> = ones.iter().map(|name| name.as_str()).collect();
                return Err(format!(
                    "the argument for {written} has free variables the scope does not bind and \
                     the holes do not name: `{}`",
                    names.join("`, `")
                ));
            }
            let mut fixed = fixed_names();
            for hole in named {
                fixed.remove(hole);
            }
            Ok(Some(Holes {
                holes: named.to_vec(),
                fixed,
            }))
        }
    }
}

/// Whether the formula applies `name` to arguments.
pub fn mentions(formula: &Formula, name: &str) -> bool {
    match formula {
        Formula::Atom(Atom::Call(called, _)) => called == name,
        Formula::Atom(_) => false,
        Formula::Not(inner) => mentions(inner, name),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            mentions(a, name) || mentions(b, name)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            mentions(&bind.body, name) || mentions_term(&bind.set, name)
        }
        Formula::Let(bind) => mentions(&bind.body, name) || mentions_term(&bind.value, name),
    }
}

fn walk_predicate(
    formula: &Formula,
    name: &str,
    written: &str,
    hole: &Holes,
    body: &Formula,
    fresh: &mut Fresh,
) -> Result<Formula, String> {
    Ok(match formula {
        Formula::Atom(Atom::Call(called, args)) if called == name => {
            at_site(written, body, hole, args)?
        }
        Formula::Atom(atom) => Formula::Atom(match atom {
            Atom::Eq(a, b) => Atom::Eq(
                walk_predicate_term(a, name, written, hole, body, fresh)?,
                walk_predicate_term(b, name, written, hole, body, fresh)?,
            ),
            Atom::Lt(a, b) => Atom::Lt(
                walk_predicate_term(a, name, written, hole, body, fresh)?,
                walk_predicate_term(b, name, written, hole, body, fresh)?,
            ),
            Atom::In(a, b) => Atom::In(
                walk_predicate_term(a, name, written, hole, body, fresh)?,
                walk_predicate_term(b, name, written, hole, body, fresh)?,
            ),
            Atom::Call(called, args) => Atom::Call(
                called.clone(),
                args.iter()
                    .map(|arg| walk_predicate_term(arg, name, written, hole, body, fresh))
                    .collect::<Result<Vec<Term>, String>>()?,
            ),
            Atom::Falsum => Atom::Falsum,
        }),
        Formula::Not(inner) => {
            Formula::Not(walk_predicate(inner, name, written, hole, body, fresh)?.boxed())
        }
        Formula::And(a, b) => Formula::And(
            walk_predicate(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            walk_predicate(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            walk_predicate(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: walk_predicate_term(&bind.set, name, written, hole, body, fresh)?,
            body: walk_predicate(&bind.body, name, written, hole, body, fresh)?.boxed(),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: walk_predicate_term(&bind.set, name, written, hole, body, fresh)?,
            body: walk_predicate(&bind.body, name, written, hole, body, fresh)?.boxed(),
        }),
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            pattern: bind.pattern.clone(),
            value: walk_predicate_term(&bind.value, name, written, hole, body, fresh)?.boxed(),
            body: walk_predicate(&bind.body, name, written, hole, body, fresh)?.boxed(),
        })),
    })
}

/// A term with every application of the predicate parameter rewritten.
fn walk_predicate_term(
    term: &Term,
    name: &str,
    written: &str,
    hole: &Holes,
    body: &Formula,
    fresh: &mut Fresh,
) -> Result<Term, String> {
    Ok(match term {
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: walk_predicate_term(&bind.set, name, written, hole, body, fresh)?,
            body: walk_predicate(&bind.body, name, written, hole, body, fresh)?.boxed(),
        })),
        Term::Call(called, args) => Term::Call(
            called.clone(),
            args.iter()
                .map(|arg| walk_predicate_term(arg, name, written, hole, body, fresh))
                .collect::<Result<Vec<Term>, String>>()?,
        ),
        Term::Apply(called, args) => Term::Apply(
            called.clone(),
            args.iter()
                .map(|arg| walk_predicate_term(arg, name, written, hole, body, fresh))
                .collect::<Result<Vec<Term>, String>>()?,
        ),
        Term::Add(a, b) => Term::Add(
            walk_predicate_term(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            walk_predicate_term(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            walk_predicate_term(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            walk_predicate_term(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            walk_predicate_term(a, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(b, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Power(inner) => {
            Term::Power(walk_predicate_term(inner, name, written, hole, body, fresh)?.boxed())
        }
        Term::Universe(inner) => {
            Term::Universe(walk_predicate_term(inner, name, written, hole, body, fresh)?.boxed())
        }
        Term::SUnion(inner) => {
            Term::SUnion(walk_predicate_term(inner, name, written, hole, body, fresh)?.boxed())
        }
        Term::PairSet(left, right) => Term::PairSet(
            walk_predicate_term(left, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(right, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            walk_predicate_term(left, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(right, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Seq(_)
        | Term::Nil
        | Term::Var(_)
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
        | Term::Absurd => term.clone(),
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            let head = walk_predicate_term(head, name, written, hole, body, fresh)?;
            let tail = walk_predicate_term(tail, name, written, hole, body, fresh)?;
            match term {
                Term::Cons(..) => Term::Cons(head.boxed(), tail.boxed()),
                _ => Term::Append(head.boxed(), tail.boxed()),
            }
        }
        Term::Nth(list, index, fallback) => Term::Nth(
            walk_predicate_term(list, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(index, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(fallback, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            walk_predicate_term(head, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(count, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            walk_predicate_term(carrier, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(op, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(identity, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(sequence, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            walk_predicate_term(carrier, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(op, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(identity, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(head, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(count, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            walk_predicate_term(count, name, written, hole, body, fresh)?.boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: walk_predicate_term(&index.body, name, written, hole, body, fresh)?.boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            walk_predicate_term(sequence, name, written, hole, body, fresh)?.boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: walk_predicate(&entry.body, name, written, hole, body, fresh)?.boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: walk_predicate(&described.body, name, written, hole, body, fresh)?.boxed(),
            }),
            walk_predicate_term(fallback, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Product(inner) => {
            Term::Product(walk_predicate_term(inner, name, written, hole, body, fresh)?.boxed())
        }
        Term::Length(inner) => {
            Term::Length(walk_predicate_term(inner, name, written, hole, body, fresh)?.boxed())
        }
        Term::Cond(condition, first, second) => Term::Cond(
            walk_predicate(condition, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(first, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(second, name, written, hole, body, fresh)?.boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            walk_predicate_term(sequence, name, written, hole, body, fresh)?.boxed(),
            walk_predicate_term(identity, name, written, hole, body, fresh)?.boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: walk_predicate_term(&bind.body, name, written, hole, body, fresh)?.boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            walk_predicate_term(scrutinee, name, written, hole, body, fresh)?.boxed(),
            arms.iter()
                .map(|arm| {
                    Ok(MatchArm {
                        constructor: arm.constructor.clone(),
                        patterns: arm.patterns.clone(),
                        binders: arm.binders.clone(),
                        term: walk_predicate_term(&arm.term, name, written, hole, body, fresh)?
                            .boxed(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            pattern: bind.pattern.clone(),
            value: walk_predicate_term(&bind.value, name, written, hole, body, fresh)?.boxed(),
            body: walk_predicate_term(&bind.body, name, written, hole, body, fresh)?.boxed(),
        })),
    })
}

/// Replace every occurrence of the term `from` by `to`, renaming bound variables that would
/// capture a name of `to` and leaving a body whose binder binds a free variable of `from` written
/// as it stands: that occurrence denotes the binder, and the equality says nothing about it.
pub fn replace_term(formula: &Formula, from: &Term, to: &Term, fresh: &mut Fresh) -> Formula {
    fresh.seed(term_names(to));
    fresh.seed(formula_names(formula));
    walk_replace(formula, from, to, fresh)
}

fn walk_replace(formula: &Formula, from: &Term, to: &Term, fresh: &mut Fresh) -> Formula {
    match formula {
        Formula::Atom(atom) => Formula::Atom(match atom {
            Atom::Eq(a, b) => Atom::Eq(
                replace_in_term(a, from, to, fresh),
                replace_in_term(b, from, to, fresh),
            ),
            Atom::Lt(a, b) => Atom::Lt(
                replace_in_term(a, from, to, fresh),
                replace_in_term(b, from, to, fresh),
            ),
            Atom::In(a, b) => Atom::In(
                replace_in_term(a, from, to, fresh),
                replace_in_term(b, from, to, fresh),
            ),
            Atom::Call(name, args) => Atom::Call(
                name.clone(),
                args.iter()
                    .map(|arg| replace_in_term(arg, from, to, fresh))
                    .collect(),
            ),
            Atom::Falsum => Atom::Falsum,
        }),
        Formula::Not(inner) => Formula::Not(walk_replace(inner, from, to, fresh).boxed()),
        Formula::And(a, b) => Formula::And(
            walk_replace(a, from, to, fresh).boxed(),
            walk_replace(b, from, to, fresh).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            walk_replace(a, from, to, fresh).boxed(),
            walk_replace(b, from, to, fresh).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            walk_replace(a, from, to, fresh).boxed(),
            walk_replace(b, from, to, fresh).boxed(),
        ),
        Formula::All(bind) => Formula::All(replace_in_bind(bind, from, to, fresh)),
        Formula::Some(bind) => Formula::Some(replace_in_bind(bind, from, to, fresh)),
        Formula::Let(bind) => Formula::Let(Box::new(replace_in_formula_let(bind, from, to, fresh))),
    }
}

fn replace_in_formula_let(
    bind: &FormulaLet,
    from: &Term,
    to: &Term,
    fresh: &mut Fresh,
) -> FormulaLet {
    let value = replace_in_term(&bind.value, from, to, fresh);
    let binders = bind.pattern.binders();
    let from_vars = term_vars(from);
    if binders.iter().any(|binder| from_vars.contains(binder)) {
        return FormulaLet {
            pattern: bind.pattern.clone(),
            value: value.boxed(),
            body: bind.body.clone(),
        };
    }
    let mut pattern = bind.pattern.clone();
    let mut body = bind.body.clone();
    let to_vars = term_vars(to);
    for binder in &binders {
        if to_vars.contains(binder) {
            let renamed = fresh.next(binder);
            pattern = pattern.rename(binder, &renamed);
            body = body.rename(binder, &renamed).boxed();
        }
    }
    FormulaLet {
        pattern,
        value: value.boxed(),
        body: walk_replace(&body, from, to, fresh).boxed(),
    }
}

/// An index binder, rebuilt under the same two rules: the replaced variable is bound here, so its
/// body is left alone, and a term holding the binder's variable is renamed out of the way first.
fn replace_in_index(index: &TBind, from: &Term, to: &Term, fresh: &mut Fresh) -> TBind {
    if term_vars(from).contains(&index.var) {
        return index.clone();
    }
    let mut var = index.var.clone();
    let mut body = index.body.clone();
    if term_vars(to).contains(&var) {
        let renamed = fresh.next(&var);
        body = body.rename(&var, &renamed).boxed();
        var = renamed;
    }
    TBind {
        var,
        body: replace_in_term(&body, from, to, fresh).boxed(),
    }
}

fn replace_in_bind(bind: &Bind, from: &Term, to: &Term, fresh: &mut Fresh) -> Bind {
    let set = replace_in_term(&bind.set, from, to, fresh);
    if term_vars(from).contains(&bind.var) {
        return Bind {
            var: bind.var.clone(),
            set,
            body: bind.body.clone(),
        };
    }
    let mut var = bind.var.clone();
    let mut body = bind.body.clone();
    if term_vars(to).contains(&var) {
        let renamed = fresh.next(&var);
        body = body.rename(&var, &renamed).boxed();
        var = renamed;
    }
    Bind {
        var,
        set,
        body: walk_replace(&body, from, to, fresh).boxed(),
    }
}

fn replace_in_entry(entry: &FBind, from: &Term, to: &Term, fresh: &mut Fresh) -> FBind {
    let mut var = entry.var.clone();
    let mut body = entry.body.clone();
    if term_vars(to).contains(&var) {
        let renamed = fresh.next(&var);
        body = body.rename(&var, &renamed).boxed();
        var = renamed;
    }
    FBind {
        var,
        body: walk_replace(&body, from, to, fresh).boxed(),
    }
}

fn replace_in_fold(bind: &FoldBind, from: &Term, to: &Term, fresh: &mut Fresh) -> FoldBind {
    let mut entry = bind.entry.clone();
    let mut acc = bind.acc.clone();
    let mut body = bind.body.clone();
    if term_vars(to).contains(&entry) {
        let renamed = fresh.next(&entry);
        body = body.rename(&entry, &renamed).boxed();
        entry = renamed;
    }
    if term_vars(to).contains(&acc) {
        let renamed = fresh.next(&acc);
        body = body.rename(&acc, &renamed).boxed();
        acc = renamed;
    }
    FoldBind {
        entry,
        acc,
        body: replace_in_term(&body, from, to, fresh).boxed(),
    }
}

fn replace_in_term_let(bind: &TermLet, from: &Term, to: &Term, fresh: &mut Fresh) -> TermLet {
    let value = replace_in_term(&bind.value, from, to, fresh);
    let binders = bind.pattern.binders();
    let from_vars = term_vars(from);
    if binders.iter().any(|binder| from_vars.contains(binder)) {
        return TermLet {
            pattern: bind.pattern.clone(),
            value: value.boxed(),
            body: bind.body.clone(),
        };
    }
    let mut pattern = bind.pattern.clone();
    let mut body = bind.body.clone();
    let to_vars = term_vars(to);
    for binder in &binders {
        if to_vars.contains(binder) {
            let renamed = fresh.next(binder);
            pattern = pattern.rename(binder, &renamed);
            body = body.rename(binder, &renamed).boxed();
        }
    }
    TermLet {
        pattern,
        value: value.boxed(),
        body: replace_in_term(&body, from, to, fresh).boxed(),
    }
}

fn replace_in_match_arm(arm: &MatchArm, from: &Term, to: &Term, fresh: &mut Fresh) -> MatchArm {
    if arm
        .binders
        .iter()
        .any(|binder| term_vars(from).contains(binder))
    {
        return arm.clone();
    }
    let mut binders = arm.binders.clone();
    let mut patterns = arm.patterns.clone();
    let mut body = arm.term.clone();
    for binder in binders.iter_mut() {
        if term_vars(to).contains(binder) {
            let renamed = fresh.next(binder);
            body = body.rename(binder, &renamed).boxed();
            patterns = patterns
                .iter()
                .map(|pattern| pattern.rename(binder, &renamed))
                .collect();
            *binder = renamed;
        }
    }
    MatchArm {
        constructor: arm.constructor.clone(),
        patterns,
        binders,
        term: replace_in_term(&body, from, to, fresh).boxed(),
    }
}

fn replace_in_term(term: &Term, from: &Term, to: &Term, fresh: &mut Fresh) -> Term {
    if term == from {
        return to.clone();
    }
    match term {
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| replace_in_term(arg, from, to, fresh))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| replace_in_term(arg, from, to, fresh))
                .collect(),
        ),
        Term::Add(a, b) => Term::Add(
            replace_in_term(a, from, to, fresh).boxed(),
            replace_in_term(b, from, to, fresh).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            replace_in_term(a, from, to, fresh).boxed(),
            replace_in_term(b, from, to, fresh).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            replace_in_term(a, from, to, fresh).boxed(),
            replace_in_term(b, from, to, fresh).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            replace_in_term(a, from, to, fresh).boxed(),
            replace_in_term(b, from, to, fresh).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            replace_in_term(a, from, to, fresh).boxed(),
            replace_in_term(b, from, to, fresh).boxed(),
        ),
        Term::Power(inner) => Term::Power(replace_in_term(inner, from, to, fresh).boxed()),
        Term::Universe(inner) => Term::Universe(replace_in_term(inner, from, to, fresh).boxed()),
        Term::SUnion(inner) => Term::SUnion(replace_in_term(inner, from, to, fresh).boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            replace_in_term(left, from, to, fresh).boxed(),
            replace_in_term(right, from, to, fresh).boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            replace_in_term(left, from, to, fresh).boxed(),
            replace_in_term(right, from, to, fresh).boxed(),
        ),
        Term::Comprehend(bind) => {
            Term::Comprehend(Box::new(replace_in_bind(bind, from, to, fresh)))
        }
        Term::Seq(sort) => Term::Seq(Box::new(map_sort_terms(sort, &mut |term| {
            replace_in_term(term, from, to, fresh)
        }))),
        Term::Nil => term.clone(),
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            let head = replace_in_term(head, from, to, fresh);
            let tail = replace_in_term(tail, from, to, fresh);
            match term {
                Term::Cons(..) => Term::Cons(head.boxed(), tail.boxed()),
                _ => Term::Append(head.boxed(), tail.boxed()),
            }
        }
        Term::Nth(list, index, fallback) => Term::Nth(
            replace_in_term(list, from, to, fresh).boxed(),
            replace_in_term(index, from, to, fresh).boxed(),
            replace_in_term(fallback, from, to, fresh).boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            replace_in_term(head, from, to, fresh).boxed(),
            replace_in_term(count, from, to, fresh).boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            replace_in_term(carrier, from, to, fresh).boxed(),
            replace_in_term(op, from, to, fresh).boxed(),
            replace_in_term(identity, from, to, fresh).boxed(),
            replace_in_term(sequence, from, to, fresh).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            replace_in_term(carrier, from, to, fresh).boxed(),
            replace_in_term(op, from, to, fresh).boxed(),
            replace_in_term(identity, from, to, fresh).boxed(),
            replace_in_term(head, from, to, fresh).boxed(),
            replace_in_term(count, from, to, fresh).boxed(),
        ),
        Term::OfFn(count, index) => {
            let counted = replace_in_term(count, from, to, fresh);
            let index = replace_in_index(index, from, to, fresh);
            Term::OfFn(counted.boxed(), Box::new(index))
        }
        Term::Filter(sequence, entry) => {
            let walked = replace_in_term(sequence, from, to, fresh);
            Term::Filter(
                walked.boxed(),
                Box::new(replace_in_entry(entry, from, to, fresh)),
            )
        }
        Term::The(described, fallback) => Term::The(
            Box::new(replace_in_entry(described, from, to, fresh)),
            replace_in_term(fallback, from, to, fresh).boxed(),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            walk_replace(condition, from, to, fresh).boxed(),
            replace_in_term(first, from, to, fresh).boxed(),
            replace_in_term(second, from, to, fresh).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            replace_in_term(sequence, from, to, fresh).boxed(),
            replace_in_term(identity, from, to, fresh).boxed(),
            Box::new(replace_in_fold(bind, from, to, fresh)),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            replace_in_term(scrutinee, from, to, fresh).boxed(),
            arms.iter()
                .map(|arm| replace_in_match_arm(arm, from, to, fresh))
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(replace_in_term_let(bind, from, to, fresh))),
        Term::Product(inner) => Term::Product(replace_in_term(inner, from, to, fresh).boxed()),
        Term::Length(inner) => Term::Length(replace_in_term(inner, from, to, fresh).boxed()),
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
        | Term::Absurd => term.clone(),
    }
}

/// Every name a term mentions, bound or free, so a macro cannot reach itself through a set and a
/// name the engine invents meets no binder.
pub fn term_names(term: &Term) -> BTreeSet<Name> {
    let mut names = BTreeSet::new();
    mention_term(term, &mut names);
    names
}

/// Every name a formula mentions, bound or free, a binder's own variable included.
pub fn formula_names(formula: &Formula) -> BTreeSet<Name> {
    let mut names = BTreeSet::new();
    mention(formula, &mut names);
    names
}

fn mention(formula: &Formula, names: &mut BTreeSet<Name>) {
    match formula {
        Formula::Atom(atom) => mention_atom(atom, names),
        Formula::Not(inner) => mention(inner, names),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            mention(a, names);
            mention(b, names);
        }
        Formula::All(bind) | Formula::Some(bind) => mention_bind(bind, names),
        Formula::Let(bind) => {
            for binder in bind.pattern.binders() {
                names.insert(binder);
            }
            mention_term(&bind.value, names);
            mention(&bind.body, names);
        }
    }
}

fn mention_bind(bind: &Bind, names: &mut BTreeSet<Name>) {
    names.insert(bind.var.clone());
    mention_term(&bind.set, names);
    mention(&bind.body, names);
}

fn mention_atom(atom: &Atom, names: &mut BTreeSet<Name>) {
    match atom {
        Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
            mention_term(a, names);
            mention_term(b, names);
        }
        Atom::Call(called, args) => {
            names.insert(called.clone());
            for arg in args {
                mention_term(arg, names);
            }
        }
        Atom::Falsum => {}
    }
}

fn mention_term(term: &Term, names: &mut BTreeSet<Name>) {
    match term {
        Term::Var(name) => {
            names.insert(name.clone());
        }
        Term::Call(called, args) => {
            names.insert(called.clone());
            for arg in args {
                mention_term(arg, names);
            }
        }
        Term::Apply(called, args) => {
            names.insert(called.clone());
            for arg in args {
                mention_term(arg, names);
            }
        }
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Absurd => {}
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => {
            mention_term(a, names);
            mention_term(b, names);
        }
        Term::Power(inner) => mention_term(inner, names),
        Term::Universe(inner) => mention_term(inner, names),
        Term::SUnion(inner) => mention_term(inner, names),
        Term::PairSet(left, right) => {
            mention_term(left, names);
            mention_term(right, names);
        }
        Term::Pair(left, right) => {
            mention_term(left, names);
            mention_term(right, names);
        }
        Term::Comprehend(bind) => mention_bind(bind, names),
        Term::Seq(sort) => {
            for term in sort_terms(sort) {
                mention_term(term, names);
            }
        }
        Term::Nil => {}
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            mention_term(head, names);
            mention_term(tail, names);
        }
        Term::Nth(list, index, fallback) => {
            mention_term(list, names);
            mention_term(index, names);
            mention_term(fallback, names);
        }
        Term::Repeat(head, count) => {
            mention_term(head, names);
            mention_term(count, names);
        }
        Term::Gfold(carrier, op, identity, sequence) => {
            mention_term(carrier, names);
            mention_term(op, names);
            mention_term(identity, names);
            mention_term(sequence, names);
        }
        Term::Powers(carrier, op, identity, head, count) => {
            mention_term(carrier, names);
            mention_term(op, names);
            mention_term(identity, names);
            mention_term(head, names);
            mention_term(count, names);
        }
        Term::OfFn(count, index) => {
            mention_term(count, names);
            mention_term(&index.body, names);
        }
        Term::Filter(sequence, entry) => {
            mention_term(sequence, names);
            mention(&entry.body, names);
        }
        Term::The(described, fallback) => {
            mention(&described.body, names);
            mention_term(fallback, names);
        }
        Term::Cond(condition, first, second) => {
            mention(condition, names);
            mention_term(first, names);
            mention_term(second, names);
        }
        Term::Fold(sequence, identity, bind) => {
            mention_term(sequence, names);
            mention_term(identity, names);
            mention_term(&bind.body, names);
        }
        Term::Match(scrutinee, arms) => {
            mention_term(scrutinee, names);
            for arm in arms {
                for binder in &arm.binders {
                    names.insert(binder.clone());
                }
                mention_term(&arm.term, names);
            }
        }
        Term::Let(bind) => {
            for binder in bind.pattern.binders() {
                names.insert(binder);
            }
            mention_term(&bind.value, names);
            mention_term(&bind.body, names);
        }
        Term::Product(inner) | Term::Length(inner) => mention_term(inner, names),
    }
}

/// Whether the term applies `name` anywhere, a comprehension's body included.
fn mentions_term(term: &Term, name: &str) -> bool {
    match term {
        Term::Comprehend(bind) => mentions(&bind.body, name) || mentions_term(&bind.set, name),
        Term::Call(called, args) => {
            called == name || args.iter().any(|arg| mentions_term(arg, name))
        }
        Term::Apply(called, args) => {
            called == name || args.iter().any(|arg| mentions_term(arg, name))
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => mentions_term(a, name) || mentions_term(b, name),
        Term::Power(inner) => mentions_term(inner, name),
        Term::Universe(inner) => mentions_term(inner, name),
        Term::SUnion(inner) => mentions_term(inner, name),
        Term::PairSet(left, right) => mentions_term(left, name) || mentions_term(right, name),
        Term::Pair(left, right) => mentions_term(left, name) || mentions_term(right, name),
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            mentions_term(head, name) || mentions_term(tail, name)
        }
        Term::Nth(list, index, fallback) => {
            mentions_term(list, name) || mentions_term(index, name) || mentions_term(fallback, name)
        }
        Term::Repeat(head, count) => mentions_term(head, name) || mentions_term(count, name),
        Term::Gfold(carrier, op, identity, sequence) => {
            mentions_term(carrier, name)
                || mentions_term(op, name)
                || mentions_term(identity, name)
                || mentions_term(sequence, name)
        }
        Term::Powers(carrier, op, identity, head, count) => {
            mentions_term(carrier, name)
                || mentions_term(op, name)
                || mentions_term(identity, name)
                || mentions_term(head, name)
                || mentions_term(count, name)
        }
        Term::OfFn(count, index) => mentions_term(count, name) || mentions_term(&index.body, name),
        Term::Filter(sequence, entry) => {
            mentions_term(sequence, name) || mentions(&entry.body, name)
        }
        Term::The(described, fallback) => {
            mentions(&described.body, name) || mentions_term(fallback, name)
        }
        Term::Cond(condition, first, second) => {
            mentions(condition, name) || mentions_term(first, name) || mentions_term(second, name)
        }
        Term::Fold(sequence, identity, bind) => {
            mentions_term(sequence, name)
                || mentions_term(identity, name)
                || mentions_term(&bind.body, name)
        }
        Term::Match(scrutinee, arms) => {
            mentions_term(scrutinee, name) || arms.iter().any(|arm| mentions_term(&arm.term, name))
        }
        Term::Let(bind) => mentions_term(&bind.value, name) || mentions_term(&bind.body, name),
        Term::Product(inner) | Term::Length(inner) => mentions_term(inner, name),
        Term::Seq(_)
        | Term::Nil
        | Term::Var(_)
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
        | Term::Absurd => false,
    }
}

/// Replace `name` applied to nothing by the whole body, which has no free variables to capture.
fn replace_atom(formula: &Formula, name: &str, body: &Formula, fresh: &mut Fresh) -> Formula {
    fresh.seed(formula_names(body));
    fresh.seed(formula_names(formula));
    walk_atom(formula, name, body, fresh)
}

fn walk_atom(formula: &Formula, name: &str, body: &Formula, fresh: &mut Fresh) -> Formula {
    match formula {
        Formula::Atom(Atom::Call(called, args)) if called == name && args.is_empty() => {
            body.clone()
        }
        Formula::Atom(_) => formula.clone(),
        Formula::Not(inner) => Formula::Not(walk_atom(inner, name, body, fresh).boxed()),
        Formula::And(a, b) => Formula::And(
            walk_atom(a, name, body, fresh).boxed(),
            walk_atom(b, name, body, fresh).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            walk_atom(a, name, body, fresh).boxed(),
            walk_atom(b, name, body, fresh).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            walk_atom(a, name, body, fresh).boxed(),
            walk_atom(b, name, body, fresh).boxed(),
        ),
        Formula::All(bind) | Formula::Some(bind) => {
            let mut var = bind.var.clone();
            let mut inner = bind.body.clone();
            let set = walk_atom_term(&bind.set, name, body, fresh);
            if free_vars(body).contains(&var) {
                let renamed = fresh.next(&var);
                inner = inner.rename(&var, &renamed).boxed();
                var = renamed;
            }
            let inner = walk_atom(&inner, name, body, fresh).boxed();
            let rebuilt = Bind {
                var,
                set,
                body: inner,
            };
            match formula {
                Formula::All(_) => Formula::All(rebuilt),
                _ => Formula::Some(rebuilt),
            }
        }
        Formula::Let(bind) => {
            let mut pattern = bind.pattern.clone();
            let mut inner = bind.body.clone();
            let value = walk_atom_term(&bind.value, name, body, fresh);
            let free = free_vars(body);
            for binder in bind.pattern.binders() {
                if free.contains(&binder) {
                    let renamed = fresh.next(&binder);
                    pattern = pattern.rename(&binder, &renamed);
                    inner = inner.rename(&binder, &renamed).boxed();
                }
            }
            Formula::Let(Box::new(FormulaLet {
                pattern,
                value: value.boxed(),
                body: walk_atom(&inner, name, body, fresh).boxed(),
            }))
        }
    }
}

fn walk_atom_term(term: &Term, name: &str, body: &Formula, fresh: &mut Fresh) -> Term {
    match term {
        Term::Filter(sequence, entry) => {
            let mut var = entry.var.clone();
            let mut inner = entry.body.clone();
            let sequence = walk_atom_term(sequence, name, body, fresh);
            if free_vars(body).contains(&var) {
                let renamed = fresh.next(&var);
                inner = inner.rename(&var, &renamed).boxed();
                var = renamed;
            }
            Term::Filter(
                sequence.boxed(),
                Box::new(FBind {
                    var,
                    body: walk_atom(&inner, name, body, fresh).boxed(),
                }),
            )
        }
        Term::The(described, fallback) => {
            let mut var = described.var.clone();
            let mut inner = described.body.clone();
            if free_vars(body).contains(&var) {
                let renamed = fresh.next(&var);
                inner = inner.rename(&var, &renamed).boxed();
                var = renamed;
            }
            let fallback = walk_atom_term(fallback, name, body, fresh).boxed();
            Term::The(
                Box::new(FBind {
                    var,
                    body: walk_atom(&inner, name, body, fresh).boxed(),
                }),
                fallback,
            )
        }
        Term::Comprehend(bind) => {
            let mut var = bind.var.clone();
            let mut inner = bind.body.clone();
            let set = walk_atom_term(&bind.set, name, body, fresh);
            if free_vars(body).contains(&var) {
                let renamed = fresh.next(&var);
                inner = inner.rename(&var, &renamed).boxed();
                var = renamed;
            }
            Term::Comprehend(Box::new(Bind {
                var,
                set,
                body: walk_atom(&inner, name, body, fresh).boxed(),
            }))
        }
        Term::Call(called, args) => Term::Call(
            called.clone(),
            args.iter()
                .map(|arg| walk_atom_term(arg, name, body, fresh))
                .collect(),
        ),
        Term::Apply(called, args) => Term::Apply(
            called.clone(),
            args.iter()
                .map(|arg| walk_atom_term(arg, name, body, fresh))
                .collect(),
        ),
        Term::Power(inner) => Term::Power(walk_atom_term(inner, name, body, fresh).boxed()),
        Term::Universe(inner) => Term::Universe(walk_atom_term(inner, name, body, fresh).boxed()),
        Term::SUnion(inner) => Term::SUnion(walk_atom_term(inner, name, body, fresh).boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            walk_atom_term(left, name, body, fresh).boxed(),
            walk_atom_term(right, name, body, fresh).boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            walk_atom_term(left, name, body, fresh).boxed(),
            walk_atom_term(right, name, body, fresh).boxed(),
        ),
        Term::Add(a, b) => Term::Add(
            walk_atom_term(a, name, body, fresh).boxed(),
            walk_atom_term(b, name, body, fresh).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            walk_atom_term(a, name, body, fresh).boxed(),
            walk_atom_term(b, name, body, fresh).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            walk_atom_term(a, name, body, fresh).boxed(),
            walk_atom_term(b, name, body, fresh).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            walk_atom_term(a, name, body, fresh).boxed(),
            walk_atom_term(b, name, body, fresh).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            walk_atom_term(a, name, body, fresh).boxed(),
            walk_atom_term(b, name, body, fresh).boxed(),
        ),
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            let head = walk_atom_term(head, name, body, fresh);
            let tail = walk_atom_term(tail, name, body, fresh);
            match term {
                Term::Cons(..) => Term::Cons(head.boxed(), tail.boxed()),
                _ => Term::Append(head.boxed(), tail.boxed()),
            }
        }
        Term::Nth(list, index, fallback) => Term::Nth(
            walk_atom_term(list, name, body, fresh).boxed(),
            walk_atom_term(index, name, body, fresh).boxed(),
            walk_atom_term(fallback, name, body, fresh).boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            walk_atom_term(head, name, body, fresh).boxed(),
            walk_atom_term(count, name, body, fresh).boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            walk_atom_term(carrier, name, body, fresh).boxed(),
            walk_atom_term(op, name, body, fresh).boxed(),
            walk_atom_term(identity, name, body, fresh).boxed(),
            walk_atom_term(sequence, name, body, fresh).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            walk_atom_term(carrier, name, body, fresh).boxed(),
            walk_atom_term(op, name, body, fresh).boxed(),
            walk_atom_term(identity, name, body, fresh).boxed(),
            walk_atom_term(head, name, body, fresh).boxed(),
            walk_atom_term(count, name, body, fresh).boxed(),
        ),
        Term::OfFn(count, index) => {
            let mut var = index.var.clone();
            let mut inner = index.body.clone();
            let counted = walk_atom_term(count, name, body, fresh);
            if free_vars(body).contains(&var) {
                let renamed = fresh.next(&var);
                inner = inner.rename(&var, &renamed).boxed();
                var = renamed;
            }
            Term::OfFn(
                counted.boxed(),
                Box::new(TBind {
                    var,
                    body: walk_atom_term(&inner, name, body, fresh).boxed(),
                }),
            )
        }
        Term::Product(inner) => Term::Product(walk_atom_term(inner, name, body, fresh).boxed()),
        Term::Length(inner) => Term::Length(walk_atom_term(inner, name, body, fresh).boxed()),
        Term::Cond(condition, first, second) => Term::Cond(
            walk_atom(condition, name, body, fresh).boxed(),
            walk_atom_term(first, name, body, fresh).boxed(),
            walk_atom_term(second, name, body, fresh).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => {
            let sequence = walk_atom_term(sequence, name, body, fresh);
            let identity = walk_atom_term(identity, name, body, fresh);
            let mut entry = bind.entry.clone();
            let mut acc = bind.acc.clone();
            let mut inner = bind.body.clone();
            if free_vars(body).contains(&entry) {
                let renamed = fresh.next(&entry);
                inner = inner.rename(&entry, &renamed).boxed();
                entry = renamed;
            }
            if free_vars(body).contains(&acc) {
                let renamed = fresh.next(&acc);
                inner = inner.rename(&acc, &renamed).boxed();
                acc = renamed;
            }
            Term::Fold(
                sequence.boxed(),
                identity.boxed(),
                Box::new(FoldBind {
                    entry,
                    acc,
                    body: walk_atom_term(&inner, name, body, fresh).boxed(),
                }),
            )
        }
        Term::Match(scrutinee, arms) => {
            let scrutinee = walk_atom_term(scrutinee, name, body, fresh);
            let arms = arms
                .iter()
                .map(|arm| {
                    let mut binders = arm.binders.clone();
                    let mut patterns = arm.patterns.clone();
                    let mut inner = arm.term.clone();
                    for binder in binders.iter_mut() {
                        if free_vars(body).contains(binder) {
                            let renamed = fresh.next(binder);
                            inner = inner.rename(binder, &renamed).boxed();
                            patterns = patterns
                                .iter()
                                .map(|pattern| pattern.rename(binder, &renamed))
                                .collect();
                            *binder = renamed;
                        }
                    }
                    MatchArm {
                        constructor: arm.constructor.clone(),
                        patterns,
                        binders,
                        term: walk_atom_term(&inner, name, body, fresh).boxed(),
                    }
                })
                .collect();
            Term::Match(scrutinee.boxed(), arms)
        }
        Term::Let(bind) => {
            let mut pattern = bind.pattern.clone();
            let mut inner = bind.body.clone();
            let value = walk_atom_term(&bind.value, name, body, fresh);
            let free = free_vars(body);
            for binder in bind.pattern.binders() {
                if free.contains(&binder) {
                    let renamed = fresh.next(&binder);
                    pattern = pattern.rename(&binder, &renamed);
                    inner = inner.rename(&binder, &renamed).boxed();
                }
            }
            Term::Let(Box::new(TermLet {
                pattern,
                value: value.boxed(),
                body: walk_atom_term(&inner, name, body, fresh).boxed(),
            }))
        }
        Term::Seq(_)
        | Term::Nil
        | Term::Var(_)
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
        | Term::Absurd => term.clone(),
    }
}

/// Replace a relation-parameter name by the relation name supplied for it throughout a formula.
pub fn substitute_relation_formula(formula: &Formula, formal: &str, actual: &str) -> Formula {
    let walk = |atom: &Atom| match atom {
        Atom::Eq(a, b) => Atom::Eq(
            substitute_relation_term(a, formal, actual),
            substitute_relation_term(b, formal, actual),
        ),
        Atom::Lt(a, b) => Atom::Lt(
            substitute_relation_term(a, formal, actual),
            substitute_relation_term(b, formal, actual),
        ),
        Atom::In(a, b) => Atom::In(
            substitute_relation_term(a, formal, actual),
            substitute_relation_term(b, formal, actual),
        ),
        Atom::Call(name, args) => Atom::Call(
            if name == formal {
                actual.to_owned()
            } else {
                name.clone()
            },
            args.iter()
                .map(|arg| substitute_relation_term(arg, formal, actual))
                .collect(),
        ),
        Atom::Falsum => Atom::Falsum,
    };
    match formula {
        Formula::Atom(atom) => Formula::Atom(walk(atom)),
        Formula::Not(inner) => {
            Formula::Not(substitute_relation_formula(inner, formal, actual).boxed())
        }
        Formula::And(a, b) => Formula::And(
            substitute_relation_formula(a, formal, actual).boxed(),
            substitute_relation_formula(b, formal, actual).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            substitute_relation_formula(a, formal, actual).boxed(),
            substitute_relation_formula(b, formal, actual).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            substitute_relation_formula(a, formal, actual).boxed(),
            substitute_relation_formula(b, formal, actual).boxed(),
        ),
        Formula::All(bind) => Formula::All(relation_bind(bind, formal, actual)),
        Formula::Some(bind) => Formula::Some(relation_bind(bind, formal, actual)),
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            pattern: bind.pattern.clone(),
            value: substitute_relation_term(&bind.value, formal, actual).boxed(),
            body: substitute_relation_formula(&bind.body, formal, actual).boxed(),
        })),
    }
}

fn relation_bind(bind: &Bind, formal: &str, actual: &str) -> Bind {
    Bind {
        var: bind.var.clone(),
        set: substitute_relation_term(&bind.set, formal, actual),
        body: substitute_relation_formula(&bind.body, formal, actual).boxed(),
    }
}

/// Replace a relation-parameter name by the relation name supplied for it throughout a term.
pub fn substitute_relation_term(term: &Term, formal: &str, actual: &str) -> Term {
    match term {
        Term::Var(name) if name == formal => Term::Var(actual.to_owned()),
        Term::Var(name) => Term::Var(name.clone()),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| substitute_relation_term(arg, formal, actual))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| substitute_relation_term(arg, formal, actual))
                .collect(),
        ),
        Term::Int(value) => Term::Int(*value),
        Term::Rat(value) => Term::Rat(*value),
        Term::Imag(value) => Term::Imag(*value),
        Term::Ints => Term::Ints,
        Term::Rats => Term::Rats,
        Term::Reals => Term::Reals,
        Term::Complexes => Term::Complexes,
        Term::Any => Term::Any,
        Term::Opaque(name) => Term::Opaque(name.clone()),
        Term::Empty => Term::Empty,
        Term::Absurd => Term::Absurd,
        Term::Add(a, b) => Term::Add(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Power(inner) => Term::Power(substitute_relation_term(inner, formal, actual).boxed()),
        Term::Universe(inner) => {
            Term::Universe(substitute_relation_term(inner, formal, actual).boxed())
        }
        Term::SUnion(inner) => {
            Term::SUnion(substitute_relation_term(inner, formal, actual).boxed())
        }
        Term::PairSet(a, b) => Term::PairSet(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Pair(a, b) => Term::Pair(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: substitute_relation_term(&bind.set, formal, actual),
            body: substitute_relation_formula(&bind.body, formal, actual).boxed(),
        })),
        Term::Seq(sort) => Term::Seq(Box::new(map_sort_terms(sort, &mut |term| {
            substitute_relation_term(term, formal, actual)
        }))),
        Term::Nil => Term::Nil,
        Term::Cons(a, b) => Term::Cons(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Product(inner) => {
            Term::Product(substitute_relation_term(inner, formal, actual).boxed())
        }
        Term::Length(inner) => {
            Term::Length(substitute_relation_term(inner, formal, actual).boxed())
        }
        Term::Nth(a, b, fallback) => Term::Nth(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
            substitute_relation_term(fallback, formal, actual).boxed(),
        ),
        Term::Append(a, b) => Term::Append(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Repeat(a, b) => Term::Repeat(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
        ),
        Term::Gfold(a, b, c, d) => Term::Gfold(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
            substitute_relation_term(c, formal, actual).boxed(),
            substitute_relation_term(d, formal, actual).boxed(),
        ),
        Term::Powers(a, b, c, d, e) => Term::Powers(
            substitute_relation_term(a, formal, actual).boxed(),
            substitute_relation_term(b, formal, actual).boxed(),
            substitute_relation_term(c, formal, actual).boxed(),
            substitute_relation_term(d, formal, actual).boxed(),
            substitute_relation_term(e, formal, actual).boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            substitute_relation_term(count, formal, actual).boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: substitute_relation_term(&index.body, formal, actual).boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            substitute_relation_term(sequence, formal, actual).boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: substitute_relation_formula(&entry.body, formal, actual).boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: substitute_relation_formula(&described.body, formal, actual).boxed(),
            }),
            substitute_relation_term(fallback, formal, actual).boxed(),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            substitute_relation_formula(condition, formal, actual).boxed(),
            substitute_relation_term(first, formal, actual).boxed(),
            substitute_relation_term(second, formal, actual).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            substitute_relation_term(sequence, formal, actual).boxed(),
            substitute_relation_term(identity, formal, actual).boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: substitute_relation_term(&bind.body, formal, actual).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            substitute_relation_term(scrutinee, formal, actual).boxed(),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: substitute_relation_term(&arm.term, formal, actual).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            pattern: bind.pattern.clone(),
            value: substitute_relation_term(&bind.value, formal, actual).boxed(),
            body: substitute_relation_term(&bind.body, formal, actual).boxed(),
        })),
    }
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, Formula, SortName, Term};

    use super::{Fresh, substitute, substitute_term};

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// A substitution reaches a sequence term's head, tail, index and element operands.
    #[test]
    fn a_substitution_reaches_a_sequence_elementwise() {
        let list = |name: &str| {
            let element = var(name);
            Term::Append(
                Term::Cons(element.clone().boxed(), Term::Nil.boxed()).boxed(),
                Term::Nth(
                    Term::Cons(element.clone().boxed(), Term::Nil.boxed()).boxed(),
                    element.clone().boxed(),
                    element.boxed(),
                )
                .boxed(),
            )
        };
        let replaced = substitute_term(&list("x"), "x", &Term::Int(1), &mut Fresh::default());
        assert_eq!(
            replaced,
            Term::Append(
                Term::Cons(Term::Int(1).boxed(), Term::Nil.boxed()).boxed(),
                Term::Nth(
                    Term::Cons(Term::Int(1).boxed(), Term::Nil.boxed()).boxed(),
                    Term::Int(1).boxed(),
                    Term::Int(1).boxed(),
                )
                .boxed(),
            )
        );
    }

    /// A quantifier over a sequence sort captures its variable as a number sort's quantifier does.
    #[test]
    fn a_sequence_binder_captures() {
        let formula = Formula::All(Bind {
            var: "x".to_owned(),
            set: Term::Seq(Box::new(SortName::Int)),
            body: Formula::Atom(Atom::Eq(
                Term::Cons(var("x").boxed(), Term::Nil.boxed()),
                Term::Nil,
            ))
            .boxed(),
        });
        let Formula::All(bound) = substitute(&formula, "y", &var("x"), &mut Fresh::default())
        else {
            panic!("the substitution keeps the quantifier");
        };
        assert_ne!(
            bound.var, "x",
            "the binder is renamed so the argument is not captured"
        );
        assert!(
            bound.body.to_string().contains(&bound.var),
            "{}",
            bound.body
        );
    }

    /// Two holes fill in one pass over the body: a site term that names the other hole is read as
    /// that term and not rewritten by the other hole's filling.
    #[test]
    fn a_site_fills_every_hole_at_once() {
        use std::collections::BTreeSet;

        use super::Holes;
        use super::at_site;

        let body = Formula::Atom(Atom::Eq(var("x"), var("y")));
        let holes = Holes {
            holes: vec!["x".to_owned(), "y".to_owned()],
            fixed: BTreeSet::new(),
        };
        let filled = at_site("P", &body, &holes, &[var("y"), Term::Int(3)])
            .expect("two holes, two arguments");
        assert_eq!(
            filled,
            Formula::Atom(Atom::Eq(var("y"), Term::Int(3))),
            "the first hole reads `y`, the other hole's name, and stays"
        );
    }
}
