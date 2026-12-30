//! The sequence operations reduced where a constructor meets them: `product`, `length`, `nth`,
//! `append` over `nil`, `cons` and a literal index, `repeat` at a count at most zero, `powers` and
//! `of_fn` with their length and their entry at a literal index, and `filter` at `nil`.

use ast::{Atom, Bind, FBind, FoldBind, Formula, MatchArm, TBind, Term};

/// The statement with every sequence operation reduced.
pub fn formula(given: &Formula) -> Formula {
    match given {
        Formula::Atom(atom) => Formula::Atom(atom_of(atom)),
        Formula::Not(inner) => Formula::Not(formula(inner).boxed()),
        Formula::And(left, right) => Formula::And(formula(left).boxed(), formula(right).boxed()),
        Formula::Or(left, right) => Formula::Or(formula(left).boxed(), formula(right).boxed()),
        Formula::Imply(left, right) => {
            Formula::Imply(formula(left).boxed(), formula(right).boxed())
        }
        Formula::All(bind) => Formula::All(bind_of(bind, &|_, _| None)),
        Formula::Some(bind) => Formula::Some(bind_of(bind, &|_, _| None)),
        Formula::Let(bind) => {
            let value = term(&bind.value);
            let body = formula(&bind.body);
            crate::subst::expand_formula_let(
                &bind.pattern,
                &value,
                &body,
                &mut crate::subst::Fresh::default(),
            )
        }
    }
}

/// The term with every sequence operation reduced, and no `match` equation applied.
pub fn term(given: &Term) -> Term {
    term_with(given, &|_, _| None)
}

/// The same, with a caller's `match` equation: a `Match` whose reduced scrutinee and arms the
/// callback recognises reduces to the term it returns, and that term is reduced again.
pub fn term_with(given: &Term, matches: &dyn Fn(&Term, &[MatchArm]) -> Option<Term>) -> Term {
    let term = |held: &Term| term_with(held, matches);
    match given {
        Term::Var(name) => Term::Var(name.clone()),
        Term::Call(name, args) => Term::Call(name.clone(), terms(args, matches)),
        Term::Apply(name, args) => Term::Apply(name.clone(), terms(args, matches)),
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
        Term::Add(left, right) => Term::Add(term(left).boxed(), term(right).boxed()),
        Term::Sub(left, right) => Term::Sub(term(left).boxed(), term(right).boxed()),
        Term::Mul(left, right) => Term::Mul(term(left).boxed(), term(right).boxed()),
        Term::Union(left, right) => Term::Union(term(left).boxed(), term(right).boxed()),
        Term::Inter(left, right) => Term::Inter(term(left).boxed(), term(right).boxed()),
        Term::Power(inner) => Term::Power(term(inner).boxed()),
        Term::Universe(inner) => Term::Universe(term(inner).boxed()),
        Term::SUnion(inner) => Term::SUnion(term(inner).boxed()),
        Term::PairSet(left, right) => Term::PairSet(term(left).boxed(), term(right).boxed()),
        Term::Pair(left, right) => Term::Pair(term(left).boxed(), term(right).boxed()),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(bind_of(bind, matches))),
        Term::Seq(sort) => Term::Seq(sort.clone()),
        Term::Nil => Term::Nil,
        Term::Absurd => Term::Absurd,
        Term::Cons(head, tail) => Term::Cons(term(head).boxed(), term(tail).boxed()),
        Term::Product(inner) => product(term(inner)),
        Term::Length(inner) => length(term(inner)),
        Term::Nth(list, index, fallback) => nth(term(list), term(index), term(fallback)),
        Term::Append(left, right) => append(term(left), term(right)),
        Term::Repeat(head, count) => repeat(term(head), term(count)),
        Term::Gfold(carrier, op, identity, sequence) => {
            gfold(term(carrier), term(op), term(identity), term(sequence))
        }
        Term::Powers(carrier, op, identity, head, count) => powers(
            term(carrier),
            term(op),
            term(identity),
            term(head),
            term(count),
        ),
        Term::OfFn(count, index) => of_fn(
            term(count),
            &TBind {
                var: index.var.clone(),
                body: term(&index.body).boxed(),
            },
        ),
        Term::Filter(sequence, entry) => filtered(
            term(sequence),
            &FBind {
                var: entry.var.clone(),
                body: formula_with(&entry.body, matches).boxed(),
            },
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: formula_with(&described.body, matches).boxed(),
            }),
            term(fallback).boxed(),
        ),
        Term::Cond(condition, first, second) => {
            let condition = formula_with(condition, matches);
            let first = term(first);
            let second = term(second);
            match &condition {
                Formula::Atom(Atom::Eq(a, b)) => match (ground_int(a), ground_int(b)) {
                    (Some(a), Some(b)) if a == b => first,
                    (Some(_), Some(_)) => second,
                    _ => Term::Cond(condition.boxed(), first.boxed(), second.boxed()),
                },
                _ => Term::Cond(condition.boxed(), first.boxed(), second.boxed()),
            }
        }
        Term::Fold(sequence, identity, bind) => fold(term(sequence), term(identity), bind, matches),
        Term::Match(scrutinee, arms) => {
            let scrutinee = term(scrutinee);
            let arms: Vec<MatchArm> = arms
                .iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: term(&arm.term).boxed(),
                })
                .collect();
            match matches(&scrutinee, &arms) {
                Some(reduced) => term_with(&reduced, matches),
                None => Term::Match(scrutinee.boxed(), arms),
            }
        }
        Term::Let(bind) => {
            let value = term(&bind.value);
            let body = term(&bind.body);
            let expanded = crate::subst::expand_term_let(
                &bind.pattern,
                &value,
                &body,
                &mut crate::subst::Fresh::default(),
            );
            term_with(&expanded, matches)
        }
    }
}

fn formula_with(given: &Formula, matches: &dyn Fn(&Term, &[MatchArm]) -> Option<Term>) -> Formula {
    let term = |held: &Term| term_with(held, matches);
    match given {
        Formula::Atom(Atom::Eq(left, right)) => Formula::Atom(Atom::Eq(term(left), term(right))),
        Formula::Atom(Atom::Lt(left, right)) => Formula::Atom(Atom::Lt(term(left), term(right))),
        Formula::Atom(Atom::In(left, right)) => Formula::Atom(Atom::In(term(left), term(right))),
        Formula::Atom(Atom::Call(name, args)) => {
            Formula::Atom(Atom::Call(name.clone(), terms(args, matches)))
        }
        Formula::Atom(Atom::Falsum) => Formula::falsum(),
        Formula::Not(inner) => Formula::Not(formula_with(inner, matches).boxed()),
        Formula::And(a, b) => Formula::And(
            formula_with(a, matches).boxed(),
            formula_with(b, matches).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            formula_with(a, matches).boxed(),
            formula_with(b, matches).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            formula_with(a, matches).boxed(),
            formula_with(b, matches).boxed(),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: term(&bind.set),
            body: formula_with(&bind.body, matches).boxed(),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: term(&bind.set),
            body: formula_with(&bind.body, matches).boxed(),
        }),
        Formula::Let(bind) => {
            let value = term(&bind.value);
            let body = formula_with(&bind.body, matches);
            let expanded = crate::subst::expand_formula_let(
                &bind.pattern,
                &value,
                &body,
                &mut crate::subst::Fresh::default(),
            );
            formula_with(&expanded, matches)
        }
    }
}

fn fold(
    sequence: Term,
    identity: Term,
    bind: &FoldBind,
    matches: &dyn Fn(&Term, &[MatchArm]) -> Option<Term>,
) -> Term {
    let body = term_with(&bind.body, matches);
    match sequence {
        Term::Nil => identity,
        Term::Cons(head, tail) => {
            let rest = Term::Fold(
                tail.clone().boxed(),
                identity.clone().boxed(),
                Box::new(FoldBind {
                    entry: bind.entry.clone(),
                    acc: bind.acc.clone(),
                    body: body.clone().boxed(),
                }),
            );
            match crate::subst::instantiate_term(
                &body,
                &[(&bind.entry, &head), (&bind.acc, &rest)],
                &mut crate::subst::Fresh::default(),
            ) {
                Ok(replaced) => term_with(&replaced, matches),
                Err(_) => Term::Fold(
                    Term::Cons(head.boxed(), tail.boxed()).boxed(),
                    identity.boxed(),
                    Box::new(FoldBind {
                        entry: bind.entry.clone(),
                        acc: bind.acc.clone(),
                        body: body.boxed(),
                    }),
                ),
            }
        }
        other => Term::Fold(
            other.boxed(),
            identity.boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: body.boxed(),
            }),
        ),
    }
}

/// A ground integer expression's value, so a condition a definition's equation builds from a
/// literal index reduces as the literal it is.
pub(crate) fn ground_int(term: &Term) -> Option<i64> {
    match term {
        Term::Int(value) => Some(*value),
        Term::Add(left, right) => Some(ground_int(left)?.checked_add(ground_int(right)?)?),
        Term::Sub(left, right) => Some(ground_int(left)?.checked_sub(ground_int(right)?)?),
        Term::Mul(left, right) => Some(ground_int(left)?.checked_mul(ground_int(right)?)?),
        _ => None,
    }
}

fn terms(items: &[Term], matches: &dyn Fn(&Term, &[MatchArm]) -> Option<Term>) -> Vec<Term> {
    items.iter().map(|item| term_with(item, matches)).collect()
}

fn atom_of(atom: &Atom) -> Atom {
    match atom {
        Atom::Eq(left, right) => Atom::Eq(term(left), term(right)),
        Atom::Lt(left, right) => Atom::Lt(term(left), term(right)),
        Atom::In(left, right) => Atom::In(term(left), term(right)),
        Atom::Call(name, args) => Atom::Call(name.clone(), terms(args, &|_, _| None)),
        Atom::Falsum => Atom::Falsum,
    }
}

fn bind_of(bind: &Bind, matches: &dyn Fn(&Term, &[MatchArm]) -> Option<Term>) -> Bind {
    Bind {
        var: bind.var.clone(),
        set: term_with(&bind.set, matches),
        body: formula_with(&bind.body, matches).boxed(),
    }
}

/// `product(nil)` is `1`, `product(cons(a, xs))` is `a * product(xs)`, and another list is the
/// operator on it. The argument is already reduced.
fn product(inner: Term) -> Term {
    match inner {
        Term::Nil => Term::Int(1),
        Term::Cons(head, tail) => Term::Mul(head, product(*tail).boxed()),
        other => Term::Product(other.boxed()),
    }
}

/// `length(nil)` is `0`, `length(cons(_, xs))` is `1 + length(xs)`, another list is the operator on
/// it, and an index-reading former counts to its count. The argument is already reduced.
fn length(inner: Term) -> Term {
    match inner {
        Term::Nil => Term::Int(0),
        Term::Cons(_, tail) => Term::Add(Term::Int(1).boxed(), length(*tail).boxed()),
        Term::Powers(carrier, op, identity, head, count) => match count.as_ref() {
            Term::Int(n) if 0 <= *n => Term::Int(*n),
            _ => Term::Length(Term::Powers(carrier, op, identity, head, count).boxed()),
        },
        Term::OfFn(count, index) => match count.as_ref() {
            Term::Int(n) if 0 <= *n => Term::Int(*n),
            _ => Term::Length(Term::OfFn(count, index).boxed()),
        },
        other => Term::Length(other.boxed()),
    }
}

/// `nth(nil, i, d)` is `d`. A `cons` at a literal nonnegative index sheds its head, `powers`
/// reads the fold at a literal index inside a literal count, and `of_fn` the body.
fn nth(list: Term, index: Term, fallback: Term) -> Term {
    match list {
        Term::Nil => Term::Nth(Term::Nil.boxed(), index.boxed(), fallback.boxed()),
        Term::Cons(head, tail) => match index {
            Term::Int(0) => *head,
            Term::Int(n) if 0 < n => nth(*tail, Term::Int(n - 1), fallback),
            Term::Int(n) => Term::Nth(
                Term::Cons(head, tail).boxed(),
                Term::Int(n).boxed(),
                fallback.boxed(),
            ),
            index => Term::Cond(
                Formula::Atom(Atom::Eq(Term::Int(0), index.clone())).boxed(),
                head,
                Term::Nth(
                    tail,
                    Term::Sub(index.boxed(), Term::Int(1).boxed()).boxed(),
                    fallback.boxed(),
                )
                .boxed(),
            ),
        },
        Term::Powers(carrier, op, identity, head, count) => {
            let inside = match (count.as_ref(), &index) {
                (Term::Int(n), Term::Int(at)) if 0 <= *at && *at < *n => Some(*at),
                _ => None,
            };
            match inside {
                Some(at) => gfold(*carrier, *op, *identity, repeat(*head, Term::Int(at))),
                None => Term::Nth(
                    Term::Powers(carrier, op, identity, head, count).boxed(),
                    index.boxed(),
                    fallback.boxed(),
                ),
            }
        }
        Term::OfFn(count, index_bind) => {
            let inside = match (count.as_ref(), &index) {
                (Term::Int(n), Term::Int(at)) if 0 <= *at && *at < *n => Some(Term::Int(*at)),
                _ => None,
            };
            match inside {
                Some(at) => crate::subst::at_index(&index_bind, &at),
                None => Term::Nth(
                    Term::OfFn(count, index_bind).boxed(),
                    index.boxed(),
                    fallback.boxed(),
                ),
            }
        }
        other => Term::Nth(other.boxed(), index.boxed(), fallback.boxed()),
    }
}

/// `append(nil, ys)` is `ys`, `append(cons(a, xs), ys)` is `cons(a, append(xs, ys))`, and another
/// list is the operator on it. Both arguments are already reduced.
fn append(left: Term, right: Term) -> Term {
    match left {
        Term::Nil => right,
        Term::Cons(head, tail) => Term::Cons(head, append(*tail, right).boxed()),
        other => Term::Append(other.boxed(), right.boxed()),
    }
}

/// `repeat(a, n)` is `nil` at a literal `n <= 0`, and every other count keeps the operator: the step
/// is false at `k = -1`, so it is the guarded `repeat_succ`'s to state, and a `cons` spine would be
/// a term as deep as the count, which the walk that reads it cannot recurse into.
fn repeat(head: Term, count: Term) -> Term {
    match count {
        Term::Int(n) if n <= 0 => Term::Nil,
        count => Term::Repeat(head.boxed(), count.boxed()),
    }
}

/// `gfold(A, O, e, nil)` is `e`, and every other sequence keeps the operator: its value at a `cons`
/// is the product the operation names, which is the guarded `gfold_cons`'s to state, since the
/// choice needs a product in the carrier that this pass cannot name.
fn gfold(carrier: Term, op: Term, identity: Term, sequence: Term) -> Term {
    match sequence {
        Term::Nil => identity,
        sequence => Term::Gfold(
            carrier.boxed(),
            op.boxed(),
            identity.boxed(),
            sequence.boxed(),
        ),
    }
}

/// `powers(A, O, e, g, n)` is `nil` at a literal `n <= 0`, and every other count keeps the operator:
/// the entries are one fold per index, so a `cons` spine is a term as long as the count, which the
/// walk that reads it cannot recurse into.
fn powers(carrier: Term, op: Term, identity: Term, head: Term, count: Term) -> Term {
    match count {
        Term::Int(n) if n <= 0 => Term::Nil,
        count => Term::Powers(
            carrier.boxed(),
            op.boxed(),
            identity.boxed(),
            head.boxed(),
            count.boxed(),
        ),
    }
}

/// `of_fn(n, j, b)` is `nil` at a literal `n <= 0`, and every other count keeps the operator: the
/// entries are one body per index, so a `cons` spine is a term as long as the count, which the walk
/// that reads it cannot recurse into.
fn of_fn(count: Term, index: &TBind) -> Term {
    match count {
        Term::Int(n) if n <= 0 => Term::Nil,
        count => Term::OfFn(count.boxed(), Box::new(index.clone())),
    }
}

/// `filter(nil, y, P)` is `nil`, and no other sequence reduces: whether an entry is kept is a
/// question about a formula, which this pass cannot decide, so a `cons` spine is the guarded laws'
/// and not the reducer's.
fn filtered(sequence: Term, entry: &FBind) -> Term {
    match sequence {
        Term::Nil => Term::Nil,
        sequence => Term::Filter(sequence.boxed(), Box::new(entry.clone())),
    }
}

/// Reduces each `repeat(a, k)` the premises decide by the definition's arms: `nil` at a count no
/// positive integer is, and `cons(a, repeat(a, k))` at `k + 1` with non-negative `k`; and each
/// `cond(c, a, b)` the premises decide by its two equations: `a` under `c`, `b` under `!c`.
pub fn repeat_guarded(given: &Term, premises: &[Formula]) -> Term {
    let guard = |formula: Formula| premises.contains(&formula);
    match given {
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
        | Term::Nil
        | Term::Absurd => given.clone(),
        Term::Call(name, args) => Term::Call(name.clone(), guarded_terms(args, premises)),
        Term::Apply(name, args) => Term::Apply(name.clone(), guarded_terms(args, premises)),
        Term::Add(a, b) => Term::Add(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Power(inner) => Term::Power(repeat_guarded(inner, premises).boxed()),
        Term::Universe(inner) => Term::Universe(repeat_guarded(inner, premises).boxed()),
        Term::SUnion(inner) => Term::SUnion(repeat_guarded(inner, premises).boxed()),
        Term::PairSet(a, b) => Term::PairSet(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Pair(a, b) => Term::Pair(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: repeat_guarded(&bind.set, premises),
            body: repeat_guarded_formula(&bind.body, premises).boxed(),
        })),
        Term::Cons(a, b) => Term::Cons(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Product(inner) => Term::Product(repeat_guarded(inner, premises).boxed()),
        Term::Length(inner) => Term::Length(repeat_guarded(inner, premises).boxed()),
        Term::Nth(a, b, fallback) => Term::Nth(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
            repeat_guarded(fallback, premises).boxed(),
        ),
        Term::Append(a, b) => Term::Append(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
        ),
        Term::Repeat(head, count) => {
            let head = repeat_guarded(head, premises);
            let count = repeat_guarded(count, premises);
            let not_positive =
                Formula::Not(Formula::Atom(Atom::Lt(Term::Int(0), count.clone())).boxed());
            if guard(not_positive) {
                return Term::Nil;
            }
            if let Term::Add(inner, one) = &count
                && **one == Term::Int(1)
            {
                let nonneg = Formula::Or(
                    Formula::Atom(Atom::Lt(Term::Int(0), (**inner).clone())).boxed(),
                    Formula::Atom(Atom::Eq(Term::Int(0), (**inner).clone())).boxed(),
                );
                if guard(nonneg) {
                    return Term::Cons(
                        head.clone().boxed(),
                        Term::Repeat(head.boxed(), (**inner).clone().boxed()).boxed(),
                    );
                }
            }
            Term::Repeat(head.boxed(), count.boxed())
        }
        Term::Gfold(a, b, c, d) => Term::Gfold(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
            repeat_guarded(c, premises).boxed(),
            repeat_guarded(d, premises).boxed(),
        ),
        Term::Powers(a, b, c, d, e) => Term::Powers(
            repeat_guarded(a, premises).boxed(),
            repeat_guarded(b, premises).boxed(),
            repeat_guarded(c, premises).boxed(),
            repeat_guarded(d, premises).boxed(),
            repeat_guarded(e, premises).boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            repeat_guarded(count, premises).boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: repeat_guarded(&index.body, premises).boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            repeat_guarded(sequence, premises).boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: repeat_guarded_formula(&entry.body, premises).boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: repeat_guarded_formula(&described.body, premises).boxed(),
            }),
            repeat_guarded(fallback, premises).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            repeat_guarded(sequence, premises).boxed(),
            repeat_guarded(identity, premises).boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: repeat_guarded(&bind.body, premises).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            repeat_guarded(scrutinee, premises).boxed(),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: repeat_guarded(&arm.term, premises).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => {
            let value = repeat_guarded(&bind.value, premises);
            let body = repeat_guarded(&bind.body, premises);
            crate::subst::expand_term_let(
                &bind.pattern,
                &value,
                &body,
                &mut crate::subst::Fresh::default(),
            )
        }
        Term::Cond(condition, a, b) => {
            let condition = repeat_guarded_formula(condition, premises);
            let held = |formula: &Formula| {
                premises.iter().any(|premise| {
                    crate::subst::canonical_formula(premise)
                        == crate::subst::canonical_formula(formula)
                })
            };
            let fails = premises.iter().any(|premise| {
                matches!(premise, Formula::Not(inner) if
                    crate::subst::canonical_formula(inner)
                        == crate::subst::canonical_formula(&condition))
            });
            if held(&condition) {
                repeat_guarded(a, premises)
            } else if fails {
                repeat_guarded(b, premises)
            } else {
                Term::Cond(
                    condition.boxed(),
                    repeat_guarded(a, premises).boxed(),
                    repeat_guarded(b, premises).boxed(),
                )
            }
        }
    }
}

/// The formula with every `repeat(a, k)` the premises decide reduced by its two definition arms.
pub fn formula_repeat_guarded(given: &Formula, premises: &[Formula]) -> Formula {
    repeat_guarded_formula(given, premises)
}

fn guarded_terms(items: &[Term], premises: &[Formula]) -> Vec<Term> {
    items
        .iter()
        .map(|term| repeat_guarded(term, premises))
        .collect()
}

fn repeat_guarded_formula(given: &Formula, premises: &[Formula]) -> Formula {
    match given {
        Formula::Atom(Atom::Eq(a, b)) => Formula::Atom(Atom::Eq(
            repeat_guarded(a, premises),
            repeat_guarded(b, premises),
        )),
        Formula::Atom(Atom::Lt(a, b)) => Formula::Atom(Atom::Lt(
            repeat_guarded(a, premises),
            repeat_guarded(b, premises),
        )),
        Formula::Atom(Atom::In(a, b)) => Formula::Atom(Atom::In(
            repeat_guarded(a, premises),
            repeat_guarded(b, premises),
        )),
        Formula::Atom(Atom::Call(name, args)) => {
            Formula::Atom(Atom::Call(name.clone(), guarded_terms(args, premises)))
        }
        Formula::Atom(Atom::Falsum) => Formula::Atom(Atom::Falsum),
        Formula::Not(inner) => Formula::Not(repeat_guarded_formula(inner, premises).boxed()),
        Formula::And(a, b) => Formula::And(
            repeat_guarded_formula(a, premises).boxed(),
            repeat_guarded_formula(b, premises).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            repeat_guarded_formula(a, premises).boxed(),
            repeat_guarded_formula(b, premises).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            repeat_guarded_formula(a, premises).boxed(),
            repeat_guarded_formula(b, premises).boxed(),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: repeat_guarded(&bind.set, premises),
            body: repeat_guarded_formula(&bind.body, premises).boxed(),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: repeat_guarded(&bind.set, premises),
            body: repeat_guarded_formula(&bind.body, premises).boxed(),
        }),
        Formula::Let(bind) => {
            let value = repeat_guarded(&bind.value, premises);
            let body = repeat_guarded_formula(&bind.body, premises);
            crate::subst::expand_formula_let(
                &bind.pattern,
                &value,
                &body,
                &mut crate::subst::Fresh::default(),
            )
        }
    }
}
/// The term with every written `nth(nil, i, d)` replaced by its explicit fallback, and nothing else
/// reduced. A `nil` that appears only under an unfolding definition is left written, so its element
/// sort still anchors the declaration's `nil`s.
pub fn collapse_nth_nil_term(given: &Term) -> Term {
    match given {
        Term::Nth(list, index, fallback) => {
            let list = collapse_nth_nil_term(list);
            let index = collapse_nth_nil_term(index);
            let fallback = collapse_nth_nil_term(fallback);
            if matches!(list, Term::Nil) {
                fallback
            } else {
                Term::Nth(list.boxed(), index.boxed(), fallback.boxed())
            }
        }
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter().map(collapse_nth_nil_term).collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter().map(collapse_nth_nil_term).collect(),
        ),
        Term::Var(name) => Term::Var(name.clone()),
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
        Term::Add(left, right) => Term::Add(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Sub(left, right) => Term::Sub(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Mul(left, right) => Term::Mul(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Union(left, right) => Term::Union(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Inter(left, right) => Term::Inter(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Power(inner) => Term::Power(collapse_nth_nil_term(inner).boxed()),
        Term::Universe(inner) => Term::Universe(inner.clone()),
        Term::SUnion(inner) => Term::SUnion(collapse_nth_nil_term(inner).boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: collapse_nth_nil_term(&bind.set),
            body: collapse_nth_nil_formula(&bind.body).boxed(),
        })),
        Term::Seq(sort) => Term::Seq(sort.clone()),
        Term::Nil => Term::Nil,
        Term::Absurd => Term::Absurd,
        Term::Cons(head, tail) => Term::Cons(
            collapse_nth_nil_term(head).boxed(),
            collapse_nth_nil_term(tail).boxed(),
        ),
        Term::Product(inner) => Term::Product(collapse_nth_nil_term(inner).boxed()),
        Term::Length(inner) => Term::Length(collapse_nth_nil_term(inner).boxed()),
        Term::Append(left, right) => Term::Append(
            collapse_nth_nil_term(left).boxed(),
            collapse_nth_nil_term(right).boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            collapse_nth_nil_term(head).boxed(),
            collapse_nth_nil_term(count).boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            collapse_nth_nil_term(carrier).boxed(),
            collapse_nth_nil_term(op).boxed(),
            collapse_nth_nil_term(identity).boxed(),
            collapse_nth_nil_term(sequence).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            collapse_nth_nil_term(carrier).boxed(),
            collapse_nth_nil_term(op).boxed(),
            collapse_nth_nil_term(identity).boxed(),
            collapse_nth_nil_term(head).boxed(),
            collapse_nth_nil_term(count).boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            collapse_nth_nil_term(count).boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: collapse_nth_nil_term(&index.body).boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            collapse_nth_nil_term(sequence).boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: collapse_nth_nil_formula(&entry.body).boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: collapse_nth_nil_formula(&described.body).boxed(),
            }),
            collapse_nth_nil_term(fallback).boxed(),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            collapse_nth_nil_formula(condition).boxed(),
            collapse_nth_nil_term(first).boxed(),
            collapse_nth_nil_term(second).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            collapse_nth_nil_term(sequence).boxed(),
            collapse_nth_nil_term(identity).boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: collapse_nth_nil_term(&bind.body).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            collapse_nth_nil_term(scrutinee).boxed(),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: collapse_nth_nil_term(&arm.term).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(ast::TermLet {
            pattern: bind.pattern.clone(),
            value: collapse_nth_nil_term(&bind.value).boxed(),
            body: collapse_nth_nil_term(&bind.body).boxed(),
        })),
    }
}

/// The statement with every written `nth(nil, i, d)` replaced by its explicit fallback.
pub fn collapse_nth_nil_formula(given: &Formula) -> Formula {
    match given {
        Formula::Atom(Atom::Eq(left, right)) => Formula::Atom(Atom::Eq(
            collapse_nth_nil_term(left),
            collapse_nth_nil_term(right),
        )),
        Formula::Atom(Atom::Lt(left, right)) => Formula::Atom(Atom::Lt(
            collapse_nth_nil_term(left),
            collapse_nth_nil_term(right),
        )),
        Formula::Atom(Atom::In(left, right)) => Formula::Atom(Atom::In(
            collapse_nth_nil_term(left),
            collapse_nth_nil_term(right),
        )),
        Formula::Atom(Atom::Call(name, args)) => Formula::Atom(Atom::Call(
            name.clone(),
            args.iter().map(collapse_nth_nil_term).collect(),
        )),
        Formula::Atom(Atom::Falsum) => Formula::Atom(Atom::Falsum),
        Formula::Not(inner) => Formula::Not(collapse_nth_nil_formula(inner).boxed()),
        Formula::And(left, right) => Formula::And(
            collapse_nth_nil_formula(left).boxed(),
            collapse_nth_nil_formula(right).boxed(),
        ),
        Formula::Or(left, right) => Formula::Or(
            collapse_nth_nil_formula(left).boxed(),
            collapse_nth_nil_formula(right).boxed(),
        ),
        Formula::Imply(left, right) => Formula::Imply(
            collapse_nth_nil_formula(left).boxed(),
            collapse_nth_nil_formula(right).boxed(),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: collapse_nth_nil_term(&bind.set),
            body: collapse_nth_nil_formula(&bind.body).boxed(),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: collapse_nth_nil_term(&bind.set),
            body: collapse_nth_nil_formula(&bind.body).boxed(),
        }),
        Formula::Let(bind) => Formula::Let(Box::new(ast::FormulaLet {
            pattern: bind.pattern.clone(),
            value: collapse_nth_nil_term(&bind.value).boxed(),
            body: collapse_nth_nil_formula(&bind.body).boxed(),
        })),
    }
}

#[cfg(test)]
mod tests {
    use ast::Term;
    use ast::{Atom, FBind, Formula, TBind};

    use super::term;

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn repeated(count: Term) -> Term {
        Term::Repeat(var("a").boxed(), count.boxed())
    }

    /// `repeat` reduces at a literal count at most zero alone: no copies are `nil`, and a positive
    /// literal keeps the operator as a symbolic count does, because the successor step is false at
    /// `k = -1` and a `cons` spine would be a term as deep as the count.
    #[test]
    fn repeat_reduces_at_a_count_at_most_zero() {
        assert_eq!(term(&repeated(Term::Int(0))), Term::Nil);
        assert_eq!(term(&repeated(Term::Int(-1))), Term::Nil);
        assert_eq!(term(&repeated(Term::Int(3))), repeated(Term::Int(3)));
        assert_eq!(term(&repeated(var("k"))), repeated(var("k")));
    }

    fn powers(count: Term) -> Term {
        Term::Powers(
            var("A").boxed(),
            var("O").boxed(),
            var("e").boxed(),
            var("g").boxed(),
            count.boxed(),
        )
    }

    fn fold(index: Term) -> Term {
        Term::Gfold(
            var("A").boxed(),
            var("O").boxed(),
            var("e").boxed(),
            Term::Repeat(var("g").boxed(), index.boxed()).boxed(),
        )
    }

    /// The index-reading former is `nil` at a literal count at most zero, as `repeat` is, and a
    /// positive literal keeps the operator: a `cons` spine would be a term as deep as the count.
    #[test]
    fn powers_reduce_at_a_count_at_most_zero() {
        assert_eq!(term(&powers(Term::Int(0))), Term::Nil);
        assert_eq!(term(&powers(Term::Int(-2))), Term::Nil);
        assert_eq!(term(&powers(Term::Int(2))), powers(Term::Int(2)));
        assert_eq!(term(&powers(var("k"))), powers(var("k")));
    }

    /// Its length is the count it opens, and its entry at a literal index inside a literal count is
    /// the fold at that index: the two reductions its guarded laws state at a symbolic pair.
    #[test]
    fn the_length_and_the_entry_are_the_reductions() {
        assert_eq!(
            term(&Term::Length(powers(Term::Int(3)).boxed())),
            Term::Int(3)
        );
        assert_eq!(
            term(&Term::Length(powers(Term::Int(0)).boxed())),
            Term::Int(0)
        );
        assert_eq!(
            term(&Term::Nth(
                powers(Term::Int(3)).boxed(),
                Term::Int(1).boxed(),
                Term::Int(0).boxed()
            )),
            fold(Term::Int(1))
        );
        assert_eq!(
            term(&Term::Nth(
                powers(Term::Int(3)).boxed(),
                Term::Int(0).boxed(),
                Term::Int(0).boxed()
            )),
            var("e")
        );
    }

    /// An index outside the count is no entry, so the read stays written: the reduction at a
    /// literal pair is the one the guard states, and past the count there is nothing to reduce to.
    #[test]
    fn an_index_past_the_count_is_no_reduction() {
        let read = Term::Nth(
            powers(Term::Int(2)).boxed(),
            Term::Int(2).boxed(),
            Term::Int(0).boxed(),
        );
        assert_eq!(term(&read), read);
        let symbolic = Term::Nth(
            powers(var("k")).boxed(),
            var("i").boxed(),
            Term::Int(0).boxed(),
        );
        assert_eq!(term(&symbolic), symbolic);
        let counted = Term::Length(powers(var("k")).boxed());
        assert_eq!(term(&counted), counted);
    }

    fn filtered(sequence: Term) -> Term {
        Term::Filter(
            sequence.boxed(),
            Box::new(FBind {
                var: "y".to_owned(),
                body: Formula::Atom(Atom::In(var("y"), var("s"))).boxed(),
            }),
        )
    }

    /// A filter of `nil` keeps nothing, so it is `nil` and its length is `0`; over a spine the
    /// reducer waits on the guarded laws, since whether an entry is kept is a formula's question.
    #[test]
    fn a_filter_of_nil_is_nil() {
        assert_eq!(term(&filtered(Term::Nil)), Term::Nil);
        assert_eq!(
            term(&Term::Length(filtered(Term::Nil).boxed())),
            Term::Int(0)
        );
        assert_eq!(
            term(&filtered(var("xs"))),
            filtered(var("xs")),
            "a sequence the reducer cannot read stays written"
        );
    }

    fn of_fn(count: Term, body: Term) -> Term {
        Term::OfFn(
            count.boxed(),
            Box::new(TBind {
                var: "j".to_owned(),
                body: body.boxed(),
            }),
        )
    }

    /// The index-body former is `nil` at a literal count at most zero, and a positive literal keeps
    /// the operator: the entries are one body per index, so a `cons` spine would be as deep as the
    /// count.
    #[test]
    fn of_fn_reduces_at_a_count_at_most_zero() {
        let body = Term::Add(var("a").boxed(), var("j").boxed());
        assert_eq!(term(&of_fn(Term::Int(0), body.clone())), Term::Nil);
        assert_eq!(term(&of_fn(Term::Int(-1), body.clone())), Term::Nil);
        assert_eq!(
            term(&of_fn(Term::Int(2), body.clone())),
            of_fn(Term::Int(2), body.clone())
        );
        assert_eq!(term(&of_fn(var("k"), body.clone())), of_fn(var("k"), body));
    }

    /// Its length is the count it opens, and its entry at a literal index inside a literal count is
    /// the body at that index: the two reductions its guarded laws state at a symbolic pair.
    #[test]
    fn the_of_fn_length_and_entry_are_the_reductions() {
        let body = Term::Add(var("a").boxed(), var("j").boxed());
        assert_eq!(
            term(&Term::Length(of_fn(Term::Int(3), body.clone()).boxed())),
            Term::Int(3)
        );
        assert_eq!(
            term(&Term::Nth(
                of_fn(Term::Int(3), body.clone()).boxed(),
                Term::Int(1).boxed(),
                Term::Int(0).boxed()
            )),
            Term::Add(var("a").boxed(), Term::Int(1).boxed())
        );
        let past = Term::Nth(
            of_fn(Term::Int(2), body.clone()).boxed(),
            Term::Int(2).boxed(),
            Term::Int(0).boxed(),
        );
        assert_eq!(term(&past), past);
        let symbolic = Term::Nth(
            of_fn(var("k"), body).boxed(),
            var("i").boxed(),
            Term::Int(0).boxed(),
        );
        assert_eq!(term(&symbolic), symbolic);
    }
}
