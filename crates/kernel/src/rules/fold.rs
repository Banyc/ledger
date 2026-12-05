//! The guarded `gfold` laws. The fold's value at a `cons` is the product the operation names inside
//! the carrier, and the fold reads its sequence alone. Without the first the fold would name a value
//! no operation produced; without the second one sequence would fold to two values.

use ast::{Atom, Bind, Formula, Term};

use super::{Facts, same};

/// The four arguments of `gfold(A, O, e, xs)`.
struct Fold {
    carrier: Term,
    op: Term,
    identity: Term,
    sequence: Term,
}

fn fold(term: &Term) -> Option<Fold> {
    let Term::Gfold(carrier, op, identity, sequence) = term else {
        return None;
    };
    Some(Fold {
        carrier: carrier.as_ref().clone(),
        op: op.as_ref().clone(),
        identity: identity.as_ref().clone(),
        sequence: sequence.as_ref().clone(),
    })
}

/// The fold at one more sequence, with the carrier, the operation and the identity already read.
fn at(found: &Fold, sequence: Term) -> Term {
    Term::Gfold(
        found.carrier.clone().boxed(),
        found.op.clone().boxed(),
        found.identity.clone().boxed(),
        sequence.boxed(),
    )
}

/// The triple `[base, head, value]`.
fn spine(base: &Term, head: &Term, value: &Term) -> Term {
    Term::Cons(
        base.clone().boxed(),
        Term::Cons(
            head.clone().boxed(),
            Term::Cons(value.clone().boxed(), Term::Nil.boxed()).boxed(),
        )
        .boxed(),
    )
}

/// The three members of the triple `[x, y, z]`, and `None` for any other sequence.
fn triple(term: &Term) -> Option<(&Term, &Term, &Term)> {
    let Term::Cons(first, rest) = term else {
        return None;
    };
    let Term::Cons(second, rest) = rest.as_ref() else {
        return None;
    };
    let Term::Cons(third, rest) = rest.as_ref() else {
        return None;
    };
    if rest.as_ref() != &Term::Nil {
        return None;
    }
    Some((first, second, third))
}

/// `some z in A: Is_op(O, gfold(A, O, e, xs), x, z)` yields the triple the fold at `cons(x, xs)`
/// forms with the fold at `xs` and its membership in the carrier: the premise names a product the
/// carrier holds, and with no product the fold at the `cons` is the term alone.
pub fn gfold_cons(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let refused = || {
        format!(
            "gfold_cons concludes `Is_op(O, gfold(A, O, e, xs), x, gfold(A, O, e, cons(x, xs))) && \
             gfold(A, O, e, cons(x, xs)) in A`, and this line concludes `{statement}`"
        )
    };
    let Formula::And(triple_of, membership) = statement else {
        return Err(refused());
    };
    let Formula::Atom(Atom::In(held, op)) = triple_of.as_ref() else {
        return Err(refused());
    };
    let (base, head, value) = triple(held).ok_or_else(refused)?;
    let Formula::Atom(Atom::In(member, carrier)) = membership.as_ref() else {
        return Err(refused());
    };
    if member != value {
        return Err(refused());
    }
    let folded = fold(value).ok_or_else(refused)?;
    if &folded.op != op || &folded.carrier != carrier {
        return Err(refused());
    }
    let Term::Cons(entry, tail) = &folded.sequence else {
        return Err(refused());
    };
    if entry.as_ref() != head {
        return Err(refused());
    }
    let below = at(&folded, (**tail).clone());
    let premise = facts.reference(0)?;
    let Formula::Some(bind) = premise else {
        return Err(format!(
            "gfold_cons needs a `some` fact naming a product of the fold and its entry, and this \
             line cites `{premise}`"
        ));
    };
    let asked = Formula::Some(Bind {
        var: bind.var.clone(),
        set: folded.carrier.clone(),
        body: Formula::Atom(Atom::In(
            spine(&below, head, &Term::Var(bind.var.clone())),
            op.clone(),
        ))
        .boxed(),
    });
    if same(
        facts,
        &asked,
        premise,
        "the product the fold and its entry form",
    )
    .is_err()
    {
        return Err(format!(
            "gfold_cons reads `{asked}` as its premise, and this line cites `{premise}`"
        ));
    }
    if below != *base {
        return Err(format!(
            "gfold_cons reads `{below}` as the fold one entry before, and the triple names `{base}`"
        ));
    }
    Ok(())
}

/// `xs = ys` yields `gfold(A, O, e, xs) = gfold(A, O, e, ys)`: the fold is a function of its four
/// arguments, so two terms of one sequence sort that are one value fold to one value. It states
/// nothing about a product, so it never identifies the folds at two sequences no equality gives.
pub fn gfold_equal(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let refused = || {
        format!(
            "gfold_equal concludes `gfold(A, O, e, xs) = gfold(A, O, e, ys)` from `xs = ys`, and \
             this line concludes `{statement}`"
        )
    };
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let found = fold(left).or_else(|| fold(right)).ok_or_else(refused)?;
    let premise = facts.reference(0)?;
    let Formula::Atom(Atom::Eq(first, second)) = premise else {
        return Err(format!(
            "gfold_equal needs an equality of sequences, and this line cites `{premise}`"
        ));
    };
    for (from, to) in [(first, second), (second, first)] {
        let wanted = Formula::Atom(Atom::Eq(at(&found, from.clone()), at(&found, to.clone())));
        if same(facts, &wanted, statement, "the two folds of one sequence").is_ok() {
            return Ok(());
        }
    }
    Err(format!(
        "gfold_equal reads an equality of the folds' sequences, and this line cites `{premise}`"
    ))
}
