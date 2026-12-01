//! The sequence operations reduced where a constructor meets them: `product`, `length`, `nth` and
//! `append` over `nil`, `cons` and a literal index. A rule builds its instance by substitution, and
//! a statement is normalized before the rule reads it, so the instance is reduced here to meet it.

use ast::{Atom, Bind, Formula, Term};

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

/// `length(nil)` is `0`, `length(cons(_, xs))` is `1 + length(xs)`, and another list is the
/// operator on it. The argument is already reduced.
fn length(inner: Term) -> Term {
    match inner {
        Term::Nil => Term::Int(0),
        Term::Cons(_, tail) => Term::Add(Term::Int(1).boxed(), length(*tail).boxed()),
        other => Term::Length(other.boxed()),
    }
}

/// `nth(cons(a, xs), 0)` is `a` and `nth(cons(a, xs), n)` is `nth(xs, n - 1)` for a literal `n >
/// 0`; another list or index is the operator on them. A symbolic index is kept as written, because
/// `nth(cons(a, xs), k + 1) = nth(xs, k)` is false at `k = -1`; `std/seq/mod.ledger` guards it.
fn nth(list: Term, index: Term) -> Term {
    let Term::Cons(head, tail) = list else {
        return Term::Nth(list.boxed(), index.boxed());
    };
    match index {
        Term::Int(0) => *head,
        Term::Int(n) if 0 < n => nth(*tail, Term::Int(n - 1)),
        index => Term::Nth(Term::Cons(head, tail).boxed(), index.boxed()),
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

#[cfg(test)]
mod tests {
    use ast::Term;

    use super::term;

    fn cons(head: Term, tail: Term) -> Term {
        Term::Cons(head.boxed(), tail.boxed())
    }

    fn nth(list: Term, index: Term) -> Term {
        Term::Nth(list.boxed(), index.boxed())
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// The head is shed for a literal index alone: at `-1` the rewrite would state
    /// `nth(cons(t, xs), -1) = nth(xs, -2)`, and a symbolic `k + 1` states a law that is false at
    /// `k = -1`.
    #[test]
    fn a_nonnegative_literal_index_sheds_the_head_and_no_other_does() {
        let t = Term::Int(7);
        let xs = var("xs");
        assert_eq!(term(&nth(cons(t.clone(), xs.clone()), Term::Int(0))), t);
        assert_eq!(
            term(&nth(cons(t.clone(), xs.clone()), Term::Int(2))),
            nth(xs.clone(), Term::Int(1))
        );
        assert_eq!(
            term(&nth(cons(t.clone(), xs.clone()), Term::Int(-1))),
            nth(cons(t.clone(), xs.clone()), Term::Int(-1))
        );
        let successor = Term::Add(var("k").boxed(), Term::Int(1).boxed());
        assert_eq!(
            term(&nth(cons(t.clone(), xs.clone()), successor.clone())),
            nth(cons(t, xs), successor)
        );
    }
}
