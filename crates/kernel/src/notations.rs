//! `nth`, `append`, `repeat` elaborated to the definitions in scope, their fallback kept
//! otherwise. `nth` supplies the element sort's default for the definition's third argument.

use ast::{Atom, Bind, FBind, FoldBind, Formula, FormulaLet, MatchArm, TBind, Term, TermLet};

use crate::env::{Env, Recorded};
use crate::sort::{Sort, Sorts};

/// The placeholder a keyword `nth` at an unsolved element sort takes as the definition's third
/// argument. It is not a surface name: its sort is the fresh sort of whatever element context pins,
/// and the emitter renders the keyword's own default, never this marker.
pub const DEFAULT_TERM: &str = "#default";

/// The element a `nth` reads off an empty sequence, per element sort: zero for a number, the tree's
/// `{}` for a set, `nil` for a sequence, and the pair of the two defaults for a product. `None` for
/// a sort with no written default.
fn default_element(sort: &Sort) -> Option<Term> {
    match sort {
        Sort::Set(_) => Some(Term::Empty),
        Sort::Seq(_) => Some(Term::Nil),
        Sort::Product(left, right) => Some(Term::Pair(
            default_element(left)?.boxed(),
            default_element(right)?.boxed(),
        )),
        _ if sort.is_number() => Some(Term::Int(0)),
        _ => None,
    }
}

/// The formula with every keyword form a definition in scope elaborates to that definition's
/// application.
pub fn formula(
    given: &Formula,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &Recorded,
) -> Result<Formula, String> {
    Ok(match given {
        Formula::Atom(atom) => Formula::Atom(atom_of(atom, env, sorts, recorded)?),
        Formula::Not(inner) => Formula::Not(formula(inner, env, sorts, recorded)?.boxed()),
        Formula::And(left, right) => Formula::And(
            formula(left, env, sorts, recorded)?.boxed(),
            formula(right, env, sorts, recorded)?.boxed(),
        ),
        Formula::Or(left, right) => Formula::Or(
            formula(left, env, sorts, recorded)?.boxed(),
            formula(right, env, sorts, recorded)?.boxed(),
        ),
        Formula::Imply(left, right) => Formula::Imply(
            formula(left, env, sorts, recorded)?.boxed(),
            formula(right, env, sorts, recorded)?.boxed(),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: term(&bind.set, env, sorts, recorded)?,
            body: formula(&bind.body, env, sorts, recorded)?.boxed(),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: term(&bind.set, env, sorts, recorded)?,
            body: formula(&bind.body, env, sorts, recorded)?.boxed(),
        }),
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            var: bind.var.clone(),
            value: term(&bind.value, env, sorts, recorded)?.boxed(),
            body: formula(&bind.body, env, sorts, recorded)?.boxed(),
        })),
    })
}

fn atom_of(atom: &Atom, env: &Env, sorts: &mut Sorts, recorded: &Recorded) -> Result<Atom, String> {
    Ok(match atom {
        Atom::Eq(left, right) => Atom::Eq(
            term(left, env, sorts, recorded)?,
            term(right, env, sorts, recorded)?,
        ),
        Atom::Lt(left, right) => Atom::Lt(
            term(left, env, sorts, recorded)?,
            term(right, env, sorts, recorded)?,
        ),
        Atom::In(left, right) => Atom::In(
            term(left, env, sorts, recorded)?,
            term(right, env, sorts, recorded)?,
        ),
        Atom::Call(name, args) => Atom::Call(
            name.clone(),
            args.iter()
                .map(|arg| term(arg, env, sorts, recorded))
                .collect::<Result<_, _>>()?,
        ),
        Atom::Falsum => Atom::Falsum,
    })
}

/// The term with every keyword form a definition in scope elaborates to that definition's
/// application.
pub fn term(
    given: &Term,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &Recorded,
) -> Result<Term, String> {
    Ok(match given {
        Term::Var(name) => Term::Var(name.clone()),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| term(arg, env, sorts, recorded))
                .collect::<Result<_, _>>()?,
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| term(arg, env, sorts, recorded))
                .collect::<Result<_, _>>()?,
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
        Term::Empty => {
            if env.defines("Empty_set") {
                Term::Call("Empty_set".to_owned(), Vec::new())
            } else {
                Term::Empty
            }
        }
        Term::Add(left, right) => Term::Add(
            term(left, env, sorts, recorded)?.boxed(),
            term(right, env, sorts, recorded)?.boxed(),
        ),
        Term::Sub(left, right) => Term::Sub(
            term(left, env, sorts, recorded)?.boxed(),
            term(right, env, sorts, recorded)?.boxed(),
        ),
        Term::Mul(left, right) => Term::Mul(
            term(left, env, sorts, recorded)?.boxed(),
            term(right, env, sorts, recorded)?.boxed(),
        ),
        Term::Union(left, right) => {
            let left = term(left, env, sorts, recorded)?;
            let right = term(right, env, sorts, recorded)?;
            if env.defines("Union") {
                Term::Call("Union".to_owned(), vec![left, right])
            } else {
                Term::Union(left.boxed(), right.boxed())
            }
        }
        Term::Inter(left, right) => Term::Inter(
            term(left, env, sorts, recorded)?.boxed(),
            term(right, env, sorts, recorded)?.boxed(),
        ),
        Term::Power(inner) => {
            let inner = term(inner, env, sorts, recorded)?;
            if env.defines("Power_set") {
                Term::Call("Power_set".to_owned(), vec![inner])
            } else {
                Term::Power(inner.boxed())
            }
        }
        Term::Universe(inner) => Term::Universe(inner.clone()),
        Term::SUnion(inner) => {
            let inner = term(inner, env, sorts, recorded)?;
            if env.defines("S_union") {
                Term::Call("S_union".to_owned(), vec![inner])
            } else {
                Term::SUnion(inner.boxed())
            }
        }
        Term::PairSet(left, right) => {
            let left = term(left, env, sorts, recorded)?;
            let right = term(right, env, sorts, recorded)?;
            if env.defines("Pair_set") {
                Term::Call("Pair_set".to_owned(), vec![left, right])
            } else {
                Term::PairSet(left.boxed(), right.boxed())
            }
        }
        Term::Pair(left, right) => Term::Pair(
            term(left, env, sorts, recorded)?.boxed(),
            term(right, env, sorts, recorded)?.boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: term(&bind.set, env, sorts, recorded)?,
            body: formula(&bind.body, env, sorts, recorded)?.boxed(),
        })),
        Term::Seq(sort) => Term::Seq(sort.clone()),
        Term::Nil => Term::Nil,
        Term::Cons(head, tail) => Term::Cons(
            term(head, env, sorts, recorded)?.boxed(),
            term(tail, env, sorts, recorded)?.boxed(),
        ),
        Term::Product(inner) => Term::Product(term(inner, env, sorts, recorded)?.boxed()),
        Term::Length(inner) => {
            let inner = term(inner, env, sorts, recorded)?;
            if env.function("Length").is_some() {
                Term::Call("Length".to_owned(), vec![inner])
            } else {
                Term::Length(inner.boxed())
            }
        }
        Term::Nth(list, index) => {
            let list = term(list, env, sorts, recorded)?;
            let index = term(index, env, sorts, recorded)?;
            if env.function("Nth").is_some() {
                let at = recorded
                    .term(given, sorts)
                    .ok_or_else(|| "the element sort of `nth` was not recorded".to_owned())?;
                match default_element(&at) {
                    Some(default) => Term::Call("Nth".to_owned(), vec![list, index, default]),
                    None if matches!(at, Sort::Var(_)) => Term::Call(
                        "Nth".to_owned(),
                        vec![list, index, Term::Opaque(DEFAULT_TERM.to_owned())],
                    ),
                    None => {
                        return Err(format!(
                            "the `nth` keyword reads an element of {at}, which has no written \
                             default; write Nth(xs, k, d) with a default"
                        ));
                    }
                }
            } else {
                Term::Nth(list.boxed(), index.boxed())
            }
        }
        Term::Append(left, right) => {
            let left = term(left, env, sorts, recorded)?;
            let right = term(right, env, sorts, recorded)?;
            if env.function("Append").is_some() {
                Term::Call("Append".to_owned(), vec![left, right])
            } else {
                Term::Append(left.boxed(), right.boxed())
            }
        }
        Term::Repeat(head, count) => {
            let head = term(head, env, sorts, recorded)?;
            let count = term(count, env, sorts, recorded)?;
            if env.function("Repeat").is_some() {
                Term::Call("Repeat".to_owned(), vec![head, count])
            } else {
                Term::Repeat(head.boxed(), count.boxed())
            }
        }
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            term(carrier, env, sorts, recorded)?.boxed(),
            term(op, env, sorts, recorded)?.boxed(),
            term(identity, env, sorts, recorded)?.boxed(),
            term(sequence, env, sorts, recorded)?.boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            term(carrier, env, sorts, recorded)?.boxed(),
            term(op, env, sorts, recorded)?.boxed(),
            term(identity, env, sorts, recorded)?.boxed(),
            term(head, env, sorts, recorded)?.boxed(),
            term(count, env, sorts, recorded)?.boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            term(count, env, sorts, recorded)?.boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: term(&index.body, env, sorts, recorded)?.boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            term(sequence, env, sorts, recorded)?.boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: formula(&entry.body, env, sorts, recorded)?.boxed(),
            }),
        ),
        Term::The(described) => Term::The(Box::new(FBind {
            var: described.var.clone(),
            body: formula(&described.body, env, sorts, recorded)?.boxed(),
        })),
        Term::Cond(condition, first, second) => Term::Cond(
            Box::new(formula(condition, env, sorts, recorded)?),
            term(first, env, sorts, recorded)?.boxed(),
            term(second, env, sorts, recorded)?.boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            term(sequence, env, sorts, recorded)?.boxed(),
            term(identity, env, sorts, recorded)?.boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: term(&bind.body, env, sorts, recorded)?.boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            term(scrutinee, env, sorts, recorded)?.boxed(),
            arms.iter()
                .map(|arm| {
                    Ok(MatchArm {
                        constructor: arm.constructor.clone(),
                        patterns: arm.patterns.clone(),
                        binders: arm.binders.clone(),
                        term: term(&arm.term, env, sorts, recorded)?.boxed(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            var: bind.var.clone(),
            value: term(&bind.value, env, sorts, recorded)?.boxed(),
            body: term(&bind.body, env, sorts, recorded)?.boxed(),
        })),
        Term::Absurd => Term::Absurd,
    })
}

/// The term with the keyword `append` and `repeat` applications a definition in scope made calls,
/// before any sort is known: those two take the keyword's own arguments, so no sort is needed to
/// elaborate them. `nth` waits for the sort that fixes its default.
pub fn shorthand_term(_given: &Term, env: &Env) -> Term {
    match _given {
        Term::Var(name) => Term::Var(name.clone()),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter().map(|arg| shorthand_term(arg, env)).collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter().map(|arg| shorthand_term(arg, env)).collect(),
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
        Term::Empty => {
            if env.defines("Empty_set") {
                Term::Call("Empty_set".to_owned(), Vec::new())
            } else {
                Term::Empty
            }
        }
        Term::Add(left, right) => Term::Add(
            shorthand_term(left, env).boxed(),
            shorthand_term(right, env).boxed(),
        ),
        Term::Sub(left, right) => Term::Sub(
            shorthand_term(left, env).boxed(),
            shorthand_term(right, env).boxed(),
        ),
        Term::Mul(left, right) => Term::Mul(
            shorthand_term(left, env).boxed(),
            shorthand_term(right, env).boxed(),
        ),
        Term::Union(left, right) => {
            let left = shorthand_term(left, env);
            let right = shorthand_term(right, env);
            if env.defines("Union") {
                Term::Call("Union".to_owned(), vec![left, right])
            } else {
                Term::Union(left.boxed(), right.boxed())
            }
        }
        Term::Inter(left, right) => Term::Inter(
            shorthand_term(left, env).boxed(),
            shorthand_term(right, env).boxed(),
        ),
        Term::Power(inner) => {
            let inner = shorthand_term(inner, env);
            if env.defines("Power_set") {
                Term::Call("Power_set".to_owned(), vec![inner])
            } else {
                Term::Power(inner.boxed())
            }
        }
        Term::Universe(inner) => Term::Universe(inner.clone()),
        Term::SUnion(inner) => {
            let inner = shorthand_term(inner, env);
            if env.defines("S_union") {
                Term::Call("S_union".to_owned(), vec![inner])
            } else {
                Term::SUnion(inner.boxed())
            }
        }
        Term::PairSet(left, right) => {
            let left = shorthand_term(left, env);
            let right = shorthand_term(right, env);
            if env.defines("Pair_set") {
                Term::Call("Pair_set".to_owned(), vec![left, right])
            } else {
                Term::PairSet(left.boxed(), right.boxed())
            }
        }
        Term::Pair(left, right) => Term::Pair(
            shorthand_term(left, env).boxed(),
            shorthand_term(right, env).boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: shorthand_term(&bind.set, env),
            body: Box::new(shorthand_formula(&bind.body, env)),
        })),
        Term::Seq(sort) => Term::Seq(sort.clone()),
        Term::Nil => Term::Nil,
        Term::Cons(head, tail) => Term::Cons(
            shorthand_term(head, env).boxed(),
            shorthand_term(tail, env).boxed(),
        ),
        Term::Product(inner) => Term::Product(shorthand_term(inner, env).boxed()),
        Term::Length(inner) => {
            let inner = shorthand_term(inner, env);
            if env.function("Length").is_some() && !env.is_stable() {
                Term::Call("Length".to_owned(), vec![inner])
            } else {
                Term::Length(inner.boxed())
            }
        }
        Term::Nth(list, index) => Term::Nth(
            shorthand_term(list, env).boxed(),
            shorthand_term(index, env).boxed(),
        ),
        Term::Append(left, right) => {
            let left = shorthand_term(left, env);
            let right = shorthand_term(right, env);
            if env.function("Append").is_some() && !env.is_stable() {
                Term::Call("Append".to_owned(), vec![left, right])
            } else {
                Term::Append(left.boxed(), right.boxed())
            }
        }
        Term::Repeat(head, count) => {
            let head = shorthand_term(head, env);
            let count = shorthand_term(count, env);
            if env.function("Repeat").is_some() && !env.is_stable() {
                Term::Call("Repeat".to_owned(), vec![head, count])
            } else {
                Term::Repeat(head.boxed(), count.boxed())
            }
        }
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            shorthand_term(carrier, env).boxed(),
            shorthand_term(op, env).boxed(),
            shorthand_term(identity, env).boxed(),
            shorthand_term(sequence, env).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            shorthand_term(carrier, env).boxed(),
            shorthand_term(op, env).boxed(),
            shorthand_term(identity, env).boxed(),
            shorthand_term(head, env).boxed(),
            shorthand_term(count, env).boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            shorthand_term(count, env).boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: shorthand_term(&index.body, env).boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            shorthand_term(sequence, env).boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: Box::new(shorthand_formula(&entry.body, env)),
            }),
        ),
        Term::The(described) => Term::The(Box::new(FBind {
            var: described.var.clone(),
            body: Box::new(shorthand_formula(&described.body, env)),
        })),
        Term::Cond(condition, first, second) => Term::Cond(
            Box::new(shorthand_formula(condition, env)),
            shorthand_term(first, env).boxed(),
            shorthand_term(second, env).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            shorthand_term(sequence, env).boxed(),
            shorthand_term(identity, env).boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: shorthand_term(&bind.body, env).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            shorthand_term(scrutinee, env).boxed(),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: shorthand_term(&arm.term, env).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            var: bind.var.clone(),
            value: shorthand_term(&bind.value, env).boxed(),
            body: shorthand_term(&bind.body, env).boxed(),
        })),
        Term::Absurd => Term::Absurd,
    }
}

fn shorthand_formula(given: &Formula, env: &Env) -> Formula {
    match given {
        Formula::Atom(Atom::Eq(left, right)) => Formula::Atom(Atom::Eq(
            shorthand_term(left, env),
            shorthand_term(right, env),
        )),
        Formula::Atom(Atom::Lt(left, right)) => Formula::Atom(Atom::Lt(
            shorthand_term(left, env),
            shorthand_term(right, env),
        )),
        Formula::Atom(Atom::In(left, right)) => Formula::Atom(Atom::In(
            shorthand_term(left, env),
            shorthand_term(right, env),
        )),
        Formula::Atom(Atom::Call(name, args)) => Formula::Atom(Atom::Call(
            name.clone(),
            args.iter().map(|arg| shorthand_term(arg, env)).collect(),
        )),
        Formula::Atom(Atom::Falsum) => Formula::Atom(Atom::Falsum),
        Formula::Not(inner) => Formula::Not(Box::new(shorthand_formula(inner, env))),
        Formula::And(a, b) => Formula::And(
            Box::new(shorthand_formula(a, env)),
            Box::new(shorthand_formula(b, env)),
        ),
        Formula::Or(a, b) => Formula::Or(
            Box::new(shorthand_formula(a, env)),
            Box::new(shorthand_formula(b, env)),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            Box::new(shorthand_formula(a, env)),
            Box::new(shorthand_formula(b, env)),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: shorthand_term(&bind.set, env),
            body: Box::new(shorthand_formula(&bind.body, env)),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: shorthand_term(&bind.set, env),
            body: Box::new(shorthand_formula(&bind.body, env)),
        }),
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            var: bind.var.clone(),
            value: shorthand_term(&bind.value, env).boxed(),
            body: Box::new(shorthand_formula(&bind.body, env)),
        })),
    }
}
