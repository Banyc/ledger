//! The two laws of the index-body former: its length, and the body it reads at an index inside its
//! count. Each states at a symbolic count the equation the reducer reaches at a literal one, with the
//! premise that makes it true: below the count the entries are the body at those indices.

use ast::{Atom, Formula, Rule, TBind, Term};

use super::nth;
use super::repeat;
use super::{Facts, same_term};
/// The count a former writes, and the index binder whose body is its entry.
struct OfFn<'a> {
    count: &'a Term,
    index: &'a TBind,
}

impl<'a> OfFn<'a> {
    /// The two arguments a term writes, when it is the former.
    fn of(term: &'a Term) -> Option<OfFn<'a>> {
        let Term::OfFn(count, index) = term else {
            return None;
        };
        Some(OfFn { count, index })
    }
}

/// `0 < k || 0 = k` yields `length(of_fn(k, j, b)) = k`: the sequence has one position per count it
/// opens, and at a count at most zero it is `nil` and no law counts it a negative length.
pub fn of_fn_length(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let refused = || {
        format!(
            "of_fn_length concludes `length(of_fn(k, j, b)) = k`, and this line concludes \
             `{statement}`"
        )
    };
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Length(inner) = left else {
        return Err(refused());
    };
    let former = OfFn::of(inner).ok_or_else(refused)?;
    if former.count != right {
        return Err(refused());
    }
    let premise = facts.reference(0)?;
    repeat::nonnegative(Rule::OfFnLength, premise, former.count)
}

/// `i in Range(k)` yields `nth(of_fn(k, j, b), i) = b[j := i]`: every index below the count reads the
/// body at that index, and the entries past it are none.
pub fn of_fn_nth(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "nth(of_fn(k, j, b), i) = b[j := i]";
    let conclusion = nth::Concluded::read(Rule::OfFnNth, shape, statement)?;
    let former = OfFn::of(conclusion.list).ok_or_else(|| {
        format!(
            "of_fn_nth concludes `{shape}`, and this line reads `{}`",
            conclusion.list
        )
    })?;
    let premise = facts.reference(0)?;
    let (guarded, bound) = nth::ranged(Rule::OfFnNth, premise)?;
    if guarded != *conclusion.index || bound != *former.count {
        return Err(format!(
            "of_fn_nth's premise guards `{guarded}` below `{bound}`, and the sequence is read at \
             `{}` positions indexed by `{}`",
            former.count, conclusion.index
        ));
    }
    let entry = crate::subst::at_index(former.index, conclusion.index);
    same_term(
        facts,
        &entry,
        conclusion.right,
        "the body the sequence reads at that index",
    )
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Rule};
    use ast::{Bind, Formula, TBind, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sort, Sorts};

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// The count, the index and an arithmetic body over the index.
    fn scope() -> Scope {
        let mut scope = Scope::default();
        scope.bind("k".to_owned(), Sort::Int);
        scope.bind("i".to_owned(), Sort::Int);
        scope.bind("a".to_owned(), Sort::Int);
        scope
    }

    fn former(count: Term, body: Term) -> Term {
        Term::OfFn(
            count.boxed(),
            Box::new(TBind {
                var: "j".to_owned(),
                body: body.boxed(),
            }),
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
        let body = Term::Add(var("a").boxed(), var("j").boxed());
        let statement = equals(
            Term::Length(former(var("k"), body.clone()).boxed()),
            var("k"),
        );
        assert!(
            proves(Rule::OfFnLength, &[non_negative()], &statement).is_ok(),
            "the guarded length of the sequence is its count"
        );
        let other = equals(
            Term::Length(former(var("i"), body.clone()).boxed()),
            var("i"),
        );
        assert!(
            proves(Rule::OfFnLength, &[non_negative()], &other).is_err(),
            "a guard at `k` says nothing about the length at `i`"
        );
        let unguarded = equals(Term::Length(former(var("k"), body).boxed()), var("k"));
        assert!(
            proves(Rule::OfFnLength, &[], &unguarded).is_err(),
            "the length law reads a premise, and a line that cites none states it unguarded"
        );
    }

    /// The read law reads the index its premise guards, at the count the sequence opens, and the
    /// body it yields is the one with the index written for the binder.
    #[test]
    fn the_entry_is_the_body_at_the_index() {
        let body = Term::Add(var("a").boxed(), var("j").boxed());
        let entry = Term::Add(var("a").boxed(), var("i").boxed());
        let statement = equals(
            Term::Nth(former(var("k"), body.clone()).boxed(), var("i").boxed()),
            entry,
        );
        assert!(
            proves(Rule::OfFnNth, &[range(var("i"), var("k"))], &statement).is_ok(),
            "the guarded entry of the sequence is the body at that index"
        );
        let elsewhere = equals(
            Term::Nth(former(var("k"), body.clone()).boxed(), var("a").boxed()),
            Term::Add(var("a").boxed(), var("a").boxed()),
        );
        assert!(
            proves(Rule::OfFnNth, &[range(var("i"), var("k"))], &elsewhere).is_err(),
            "a guard at `i` says nothing about the entry at `a`"
        );
        let strays = equals(
            Term::Nth(former(var("k"), body.clone()).boxed(), var("i").boxed()),
            Term::Add(var("a").boxed(), var("a").boxed()),
        );
        assert!(
            proves(Rule::OfFnNth, &[range(var("i"), var("k"))], &strays).is_err(),
            "the entry is the body at that index, and not another body"
        );
        let unguarded = equals(
            Term::Nth(former(var("k"), body).boxed(), var("i").boxed()),
            Term::Add(var("a").boxed(), var("i").boxed()),
        );
        assert!(
            proves(Rule::OfFnNth, &[], &unguarded).is_err(),
            "the read law reads a premise, and a line that cites none reads past the count too"
        );
    }

    /// A count the premise does not bound is no count the law reads.
    #[test]
    fn a_guard_at_another_count_is_refused() {
        let body = Term::Add(var("a").boxed(), var("j").boxed());
        let statement = equals(
            Term::Nth(former(var("k"), body).boxed(), var("i").boxed()),
            Term::Add(var("a").boxed(), var("i").boxed()),
        );
        assert!(
            proves(Rule::OfFnNth, &[range(var("i"), var("a"))], &statement).is_err(),
            "the sequence opens `k` positions, and the premise guards `i` below `a`"
        );
    }
}
