//! The sequence operations reduced where a constructor meets them: `product`, `length`, `nth`,
//! `append` over `nil`, `cons` and a literal index, `repeat` at a count at most zero, `powers` and
//! `of_fn` with their length and their entry at a literal index.

use ast::{Atom, Bind, Formula, TBind, Term};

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
        Formula::All(bind) => Formula::All(bind_of(bind)),
        Formula::Some(bind) => Formula::Some(bind_of(bind)),
    }
}

/// The term with every sequence operation reduced.
pub fn term(given: &Term) -> Term {
    match given {
        Term::Var(name) => Term::Var(name.clone()),
        Term::Call(name, args) => Term::Call(name.clone(), terms(args)),
        Term::Apply(name, args) => Term::Apply(name.clone(), terms(args)),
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
        Term::Comprehend(bind) => Term::Comprehend(Box::new(bind_of(bind))),
        Term::Seq(sort) => Term::Seq(sort.clone()),
        Term::Nil => Term::Nil,
        Term::Cons(head, tail) => Term::Cons(term(head).boxed(), term(tail).boxed()),
        Term::Product(inner) => product(term(inner)),
        Term::Length(inner) => length(term(inner)),
        Term::Nth(list, index) => nth(term(list), term(index)),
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
    }
}

fn terms(items: &[Term]) -> Vec<Term> {
    items.iter().map(term).collect()
}

fn atom_of(atom: &Atom) -> Atom {
    match atom {
        Atom::Eq(left, right) => Atom::Eq(term(left), term(right)),
        Atom::Lt(left, right) => Atom::Lt(term(left), term(right)),
        Atom::In(left, right) => Atom::In(term(left), term(right)),
        Atom::Call(name, args) => Atom::Call(name.clone(), terms(args)),
        Atom::Falsum => Atom::Falsum,
    }
}

fn bind_of(bind: &Bind) -> Bind {
    Bind {
        var: bind.var.clone(),
        set: term(&bind.set),
        body: formula(&bind.body).boxed(),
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
/// it, and the index-reading former counts to its count. The argument is already reduced.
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

/// `nth(nil, i)` is the element sort's default, and this pass has no sort to pick it with, so the
/// `nth` is kept for `env::default_formula`. A `cons` at a literal nonnegative index sheds its head,
/// and the former's entry at a literal index inside a literal count is the fold at that index.
fn nth(list: Term, index: Term) -> Term {
    match list {
        Term::Cons(head, tail) => match index {
            Term::Int(0) => *head,
            Term::Int(n) if 0 < n => nth(*tail, Term::Int(n - 1)),
            index => Term::Nth(Term::Cons(head, tail).boxed(), index.boxed()),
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
                ),
            }
        }
        Term::OfFn(count, index_bind) => {
            let inside = match (count.as_ref(), &index) {
                (Term::Int(n), Term::Int(at)) if 0 <= *at && *at < *n => Some(Term::Int(*at)),
                _ => None,
            };
            match inside {
                Some(at) => at_index(&index_bind, &at),
                None => Term::Nth(Term::OfFn(count, index_bind).boxed(), index.boxed()),
            }
        }
        other => Term::Nth(other.boxed(), index.boxed()),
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

/// The entry at a literal index: the body with the binder's variable read as that index. The index
/// is a literal, so nothing it holds can be captured by a binder below it.
fn at_index(index: &TBind, at: &Term) -> Term {
    replace_at(&index.body, &index.var, at)
}

fn replace_at(term: &Term, var: &str, at: &Term) -> Term {
    match term {
        Term::Var(name) if name == var => at.clone(),
        Term::Var(_) | Term::Int(_) | Term::Rat(_) | Term::Imag(_) | Term::Ints | Term::Rats => {
            term.clone()
        }
        Term::Reals | Term::Complexes | Term::Any | Term::Opaque(_) => term.clone(),
        Term::Seq(_) | Term::Nil | Term::Empty => term.clone(),
        Term::Add(a, b) => Term::Add(
            replace_at(a, var, at).boxed(),
            replace_at(b, var, at).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            replace_at(a, var, at).boxed(),
            replace_at(b, var, at).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            replace_at(a, var, at).boxed(),
            replace_at(b, var, at).boxed(),
        ),
        Term::Union(a, b) => Term::Union(
            replace_at(a, var, at).boxed(),
            replace_at(b, var, at).boxed(),
        ),
        Term::Inter(a, b) => Term::Inter(
            replace_at(a, var, at).boxed(),
            replace_at(b, var, at).boxed(),
        ),
        Term::Power(inner) => Term::Power(replace_at(inner, var, at).boxed()),
        Term::Product(inner) => Term::Product(replace_at(inner, var, at).boxed()),
        Term::Length(inner) => Term::Length(replace_at(inner, var, at).boxed()),
        Term::Cons(head, tail) | Term::Nth(head, tail) | Term::Append(head, tail) => {
            let head = replace_at(head, var, at);
            let tail = replace_at(tail, var, at);
            match term {
                Term::Cons(..) => Term::Cons(head.boxed(), tail.boxed()),
                Term::Nth(..) => Term::Nth(head.boxed(), tail.boxed()),
                _ => Term::Append(head.boxed(), tail.boxed()),
            }
        }
        Term::Repeat(head, count) => Term::Repeat(
            replace_at(head, var, at).boxed(),
            replace_at(count, var, at).boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            replace_at(carrier, var, at).boxed(),
            replace_at(op, var, at).boxed(),
            replace_at(identity, var, at).boxed(),
            replace_at(sequence, var, at).boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            replace_at(carrier, var, at).boxed(),
            replace_at(op, var, at).boxed(),
            replace_at(identity, var, at).boxed(),
            replace_at(head, var, at).boxed(),
            replace_at(count, var, at).boxed(),
        ),
        Term::OfFn(count, index) => {
            let count = replace_at(count, var, at);
            if index.var == var {
                Term::OfFn(count.boxed(), index.clone())
            } else {
                let body = replace_at(&index.body, var, at);
                Term::OfFn(
                    count.boxed(),
                    Box::new(TBind {
                        var: index.var.clone(),
                        body: body.boxed(),
                    }),
                )
            }
        }
        Term::Call(name, args) => Term::Call(name.clone(), replace_in_all(args, var, at)),
        Term::Apply(name, args) => Term::Apply(name.clone(), replace_in_all(args, var, at)),
        Term::Comprehend(bind) => {
            let set = replace_at(&bind.set, var, at);
            if bind.var == var {
                Term::Comprehend(Box::new(Bind {
                    var: bind.var.clone(),
                    set,
                    body: bind.body.clone(),
                }))
            } else {
                Term::Comprehend(Box::new(Bind {
                    var: bind.var.clone(),
                    set,
                    body: formula_at(&bind.body, var, at).boxed(),
                }))
            }
        }
    }
}

fn replace_in_all(args: &[Term], var: &str, at: &Term) -> Vec<Term> {
    args.iter().map(|arg| replace_at(arg, var, at)).collect()
}

fn formula_at(formula: &Formula, var: &str, at: &Term) -> Formula {
    match formula {
        Formula::Atom(Atom::Eq(a, b)) => {
            Formula::Atom(Atom::Eq(replace_at(a, var, at), replace_at(b, var, at)))
        }
        Formula::Atom(Atom::Lt(a, b)) => {
            Formula::Atom(Atom::Lt(replace_at(a, var, at), replace_at(b, var, at)))
        }
        Formula::Atom(Atom::In(a, b)) => {
            Formula::Atom(Atom::In(replace_at(a, var, at), replace_at(b, var, at)))
        }
        Formula::Atom(Atom::Call(name, args)) => {
            Formula::Atom(Atom::Call(name.clone(), replace_in_all(args, var, at)))
        }
        Formula::Atom(Atom::Falsum) => Formula::falsum(),
        Formula::Not(inner) => Formula::Not(formula_at(inner, var, at).boxed()),
        Formula::And(a, b) => Formula::And(
            formula_at(a, var, at).boxed(),
            formula_at(b, var, at).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            formula_at(a, var, at).boxed(),
            formula_at(b, var, at).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            formula_at(a, var, at).boxed(),
            formula_at(b, var, at).boxed(),
        ),
        Formula::All(bind) | Formula::Some(bind) => {
            let set = replace_at(&bind.set, var, at);
            let body = if bind.var == var {
                bind.body.as_ref().clone()
            } else {
                formula_at(&bind.body, var, at)
            };
            let rebuilt = Bind {
                var: bind.var.clone(),
                set,
                body: body.boxed(),
            };
            match formula {
                Formula::All(_) => Formula::All(rebuilt),
                _ => Formula::Some(rebuilt),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use ast::TBind;
    use ast::Term;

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
                Term::Int(1).boxed()
            )),
            fold(Term::Int(1))
        );
        assert_eq!(
            term(&Term::Nth(
                powers(Term::Int(3)).boxed(),
                Term::Int(0).boxed()
            )),
            var("e")
        );
    }

    /// An index outside the count is no entry, so the read stays written: the reduction at a
    /// literal pair is the one the guard states, and past the count there is nothing to reduce to.
    #[test]
    fn an_index_past_the_count_is_no_reduction() {
        let read = Term::Nth(powers(Term::Int(2)).boxed(), Term::Int(2).boxed());
        assert_eq!(term(&read), read);
        let symbolic = Term::Nth(powers(var("k")).boxed(), var("i").boxed());
        assert_eq!(term(&symbolic), symbolic);
        let counted = Term::Length(powers(var("k")).boxed());
        assert_eq!(term(&counted), counted);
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
                Term::Int(1).boxed()
            )),
            Term::Add(var("a").boxed(), Term::Int(1).boxed())
        );
        let past = Term::Nth(
            of_fn(Term::Int(2), body.clone()).boxed(),
            Term::Int(2).boxed(),
        );
        assert_eq!(term(&past), past);
        let symbolic = Term::Nth(of_fn(var("k"), body).boxed(), var("i").boxed());
        assert_eq!(term(&symbolic), symbolic);
    }
}
