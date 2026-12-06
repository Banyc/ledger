//! The two laws of the index-reading former: its length, and the entry it reads at an index inside
//! its count. Each states at a symbolic count the equation the reducer reaches at a literal one, with
//! the premise that makes it true: below the count the entries are the folds at the indices below it.

use ast::{Atom, Formula, Rule, Term};

use super::nth;
use super::repeat;
use super::{Facts, same_term};

/// The five arguments of the former, and the count the equation counts to and the index it reads.
struct Powers {
    carrier: Term,
    op: Term,
    identity: Term,
    head: Term,
    count: Term,
}

impl Powers {
    /// The sequence the equation's head names, and the count it is read at.
    fn of(term: &Term) -> Option<(Powers, Term)> {
        let Term::Powers(carrier, op, identity, head, count) = term else {
            return None;
        };
        Some((
            Powers {
                carrier: carrier.as_ref().clone(),
                op: op.as_ref().clone(),
                identity: identity.as_ref().clone(),
                head: head.as_ref().clone(),
                count: count.as_ref().clone(),
            },
            count.as_ref().clone(),
        ))
    }

    /// The fold at `index` copies of the entry: the value the sequence names at that index.
    fn at(&self, index: &Term) -> Term {
        Term::Gfold(
            self.carrier.clone().boxed(),
            self.op.clone().boxed(),
            self.identity.clone().boxed(),
            Term::Repeat(self.head.clone().boxed(), index.clone().boxed()).boxed(),
        )
    }
}

/// `0 < k || 0 = k` yields `length(powers(A, O, e, g, k)) = k`: the sequence has one position per
/// count it opens, and at a count at most zero it is `nil` and no law counts it a negative length.
pub fn powers_length(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let refused = || {
        format!(
            "powers_length concludes `length(powers(A, O, e, g, k)) = k`, and this line concludes \
             `{statement}`"
        )
    };
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Length(inner) = left else {
        return Err(refused());
    };
    let (powers, count) = Powers::of(inner).ok_or_else(refused)?;
    if count != *right {
        return Err(refused());
    }
    let premise = facts.reference(0)?;
    repeat::nonnegative(Rule::PowersLength, premise, &powers.count)
}

/// `i in Range(k)` yields `nth(powers(A, O, e, g, k), i) = gfold(A, O, e, repeat(g, i))`: every
/// index below the count reads the fold at that index, and the entries past it are none.
pub fn powers_nth(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "nth(powers(A, O, e, g, k), i) = gfold(A, O, e, repeat(g, i))";
    let conclusion = nth::Concluded::read(Rule::PowersNth, shape, statement)?;
    let (powers, _) = Powers::of(conclusion.list).ok_or_else(|| {
        format!(
            "powers_nth concludes `{shape}`, and this line reads `{}`",
            conclusion.list
        )
    })?;
    let premise = facts.reference(0)?;
    let (guarded, bound) = nth::ranged(Rule::PowersNth, premise)?;
    if guarded != *conclusion.index || bound != powers.count {
        return Err(format!(
            "powers_nth's premise guards `{guarded}` below `{bound}`, and the sequence is read at \
             `{}` positions indexed by `{}`",
            powers.count, conclusion.index
        ));
    }
    same_term(
        facts,
        &powers.at(conclusion.index),
        conclusion.right,
        "the fold the sequence reads at that index",
    )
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

    /// The carrier, the operation, the identity, the entry and the count the former is read at.
    fn scope() -> Scope {
        let element = Sort::Set(Box::new(Sort::Int));
        let mut scope = Scope::default();
        scope.bind("A".to_owned(), Sort::Set(Box::new(element.clone())));
        scope.bind(
            "O".to_owned(),
            Sort::Set(Box::new(Sort::Seq(Box::new(element.clone())))),
        );
        scope.bind("e".to_owned(), element.clone());
        scope.bind("g".to_owned(), element.clone());
        scope.bind("k".to_owned(), Sort::Int);
        scope.bind("i".to_owned(), Sort::Int);
        scope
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

    fn equals(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    fn non_negative() -> Formula {
        Formula::Or(
            Formula::Atom(Atom::Lt(Term::Int(0), var("k"))).boxed(),
            Formula::Atom(Atom::Eq(Term::Int(0), var("k"))).boxed(),
        )
    }

    fn range(index: Term, bound: Term) -> Formula {
        Formula::Atom(Atom::In(
            index,
            Term::Comprehend(Box::new(Bind {
                var: "x".to_owned(),
                set: Term::Ints,
                body: Formula::And(
                    Formula::Or(
                        Formula::Atom(Atom::Lt(Term::Int(0), var("x"))).boxed(),
                        Formula::Atom(Atom::Eq(Term::Int(0), var("x"))).boxed(),
                    )
                    .boxed(),
                    Formula::Atom(Atom::Lt(var("x"), bound)).boxed(),
                )
                .boxed(),
            })),
        ))
    }

    fn proves(rule: Rule, premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                rule,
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

    /// The length law counts to the count it guards, and no other count.
    #[test]
    fn the_length_is_the_guarded_count() {
        let statement = equals(Term::Length(powers(var("k")).boxed()), var("k"));
        assert!(
            proves(Rule::PowersLength, &[non_negative()], &statement).is_ok(),
            "the guarded length of the sequence is its count"
        );
        let other = equals(Term::Length(powers(var("i")).boxed()), var("i"));
        assert!(
            proves(Rule::PowersLength, &[non_negative()], &other).is_err(),
            "a guard at `k` says nothing about the length at `i`"
        );
        let unguarded = equals(Term::Length(powers(var("k")).boxed()), var("k"));
        assert!(
            proves(Rule::PowersLength, &[], &unguarded).is_err(),
            "the length law reads a premise, and a line that cites none states it unguarded"
        );
    }

    /// The read law reads the index its premise guards, at the count the sequence opens, and the
    /// value it concludes is the fold at that index.
    #[test]
    fn the_entry_is_the_fold_at_the_guarded_index() {
        let statement = equals(
            Term::Nth(powers(var("k")).boxed(), var("i").boxed()),
            Term::Gfold(
                var("A").boxed(),
                var("O").boxed(),
                var("e").boxed(),
                Term::Repeat(var("g").boxed(), var("i").boxed()).boxed(),
            ),
        );
        assert!(
            proves(Rule::PowersNth, &[range(var("i"), var("k"))], &statement).is_ok(),
            "the entry below the count is the fold at that index"
        );
        assert!(
            proves(
                Rule::PowersNth,
                &[range(var("i"), var("k"))],
                &equals(
                    Term::Nth(powers(var("k")).boxed(), var("i").boxed()),
                    Term::Gfold(
                        var("A").boxed(),
                        var("O").boxed(),
                        var("e").boxed(),
                        Term::Repeat(var("g").boxed(), var("k").boxed()).boxed(),
                    ),
                ),
            )
            .is_err(),
            "the fold at the count is the entry one position past the sequence"
        );
    }
}
