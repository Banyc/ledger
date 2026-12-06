//! The guarded `gfold` laws. The fold's value at a `cons` is the product the operation names inside
//! the carrier, and the fold reads its sequence alone. Without the first the fold would name a value
//! no operation produced; without the second one sequence would fold to two values.

use ast::{Atom, Bind, Formula, Term};

use super::{Facts, same, same_term};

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
    same_term(facts, &below, base, "the fold one entry before")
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
    let wanted = Formula::Atom(Atom::Eq(
        at(&found, first.clone()),
        at(&found, second.clone()),
    ));
    same(facts, &wanted, statement, "the two folds of one sequence").map_err(|_| {
        format!(
            "gfold_equal reads an equality of the folds' sequences, in the order the cited equality \
             states them, and this line concludes `{statement}`"
        )
    })
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, Formula, Rule, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sort, Sorts};

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// The carrier, the operation, the identity, the entry and the tail of a fold of sets.
    fn scope() -> Scope {
        let element = Sort::Set(Box::new(Sort::Int));
        let mut scope = Scope::default();
        scope.bind("A".to_owned(), Sort::Set(Box::new(element.clone())));
        scope.bind(
            "O".to_owned(),
            Sort::Set(Box::new(Sort::Seq(Box::new(element.clone())))),
        );
        scope.bind("e".to_owned(), element.clone());
        scope.bind("x".to_owned(), element.clone());
        scope.bind("xs".to_owned(), Sort::Seq(Box::new(element)));
        scope
    }

    fn fold(sequence: Term) -> Term {
        Term::Gfold(
            var("A").boxed(),
            var("O").boxed(),
            var("e").boxed(),
            sequence.boxed(),
        )
    }

    fn cons(head: Term, tail: Term) -> Term {
        Term::Cons(head.boxed(), tail.boxed())
    }

    fn triple(base: Term, head: Term, value: Term) -> Term {
        cons(base, cons(head, cons(value, Term::Nil)))
    }

    fn statement(base: Term, head: Term, value: Term) -> Formula {
        Formula::And(
            Formula::Atom(Atom::In(triple(base, head, value.clone()), var("O"))).boxed(),
            Formula::Atom(Atom::In(value, var("A"))).boxed(),
        )
    }

    fn premise(below: Term, head: Term) -> Formula {
        Formula::Some(Bind {
            var: "z".to_owned(),
            set: var("A"),
            body: Formula::Atom(Atom::In(triple(below, head, var("z")), var("O"))).boxed(),
        })
    }

    fn proves(premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                Rule::GfoldCons,
                premises,
                &[],
                &[],
                &Env::default(),
                &scope(),
                &Sorts::default(),
            ),
            statement,
        )
    }

    fn proves_equal(premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                Rule::GfoldEqual,
                premises,
                &[],
                &[],
                &Env::default(),
                &scope(),
                &Sorts::default(),
            ),
            statement,
        )
    }

    /// The fold one entry before the `cons` is read as the elaboration writes it: the attached rule
    /// reduces `gfold(A, O, e, nil)` to `e`, so a triple naming `e` there names that fold.
    #[test]
    fn the_fold_at_an_empty_tail_is_the_identity() {
        let held = premise(fold(Term::Nil), var("x"));
        let step = statement(var("e"), var("x"), fold(cons(var("x"), Term::Nil)));
        assert!(
            proves(&[held], &step).is_ok(),
            "gfold_cons refused the fold at `nil`, and its triple names the identity"
        );
    }

    /// And it reads the tail the fold names and no other: a triple whose first member is the fold at
    /// a longer sequence is not the step, and the reduction does not reach one.
    #[test]
    fn the_fold_one_entry_before_is_the_tail_alone() {
        let held = premise(fold(var("xs")), var("x"));
        let longer = fold(cons(var("x"), var("xs")));
        let step = statement(longer, var("x"), fold(cons(var("x"), Term::Nil)));
        let refused = proves(&[held], &step);
        assert!(
            refused.is_err(),
            "gfold_cons accepted a triple whose first member is not the fold at the tail"
        );
    }

    /// And it reads the sequences in the order the citation states them: a statement whose two
    /// sides are the citation's own reversed is the same equation read backwards, and the step that
    /// states it is `Eq_symm` of this one, not this rule.
    #[test]
    fn the_two_folds_are_stated_in_the_citations_order() {
        let tail = cons(var("x"), var("xs"));
        let held = Formula::Atom(Atom::Eq(var("xs"), tail.clone()));
        let forward = Formula::Atom(Atom::Eq(fold(var("xs")), fold(tail.clone())));
        let reversed = Formula::Atom(Atom::Eq(fold(tail), fold(var("xs"))));
        assert!(
            proves_equal(std::slice::from_ref(&held), &forward).is_ok(),
            "gfold_equal refused the fold at the cited equality's own order"
        );
        assert!(
            proves_equal(&[held], &reversed).is_err(),
            "gfold_equal accepted the reversed equation, which no emission writes"
        );
    }
}
