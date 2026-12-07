//! The conditional's two laws: where the condition holds the term is its first arm, and where it
//! fails it is its second. They are the whole of its reading — no other rule mentions `cond` — so
//! the two conclusions are the definition, and Lean's `if` is what the emitter writes them as.

use ast::{Atom, Formula, Rule, Term};

use super::{Facts, same, same_term};

/// The three arguments a conditional conclusion writes: the condition, its two arms, and the arm
/// the stated equation reads.
struct Read<'a> {
    condition: &'a Formula,
    first: &'a Term,
    second: &'a Term,
    arm: &'a Term,
}

impl<'a> Read<'a> {
    /// `cond(c, a, b) = a` (or `= b`), read off one statement.
    fn of(rule: Rule, statement: &'a Formula) -> Result<Read<'a>, String> {
        let refused = || {
            format!(
                "{rule} concludes `cond(c, a, b) = a` or `cond(c, a, b) = b`, and this line \
                 concludes `{statement}`"
            )
        };
        let Formula::Atom(Atom::Eq(left, right)) = statement else {
            return Err(refused());
        };
        let Term::Cond(condition, first, second) = left else {
            return Err(refused());
        };
        Ok(Read {
            condition,
            first,
            second,
            arm: right,
        })
    }
}

/// `c` yields `cond(c, a, b) = a`: the first arm is the term wherever the condition holds.
pub fn cond_pos(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let read = Read::of(Rule::CondPos, statement)?;
    let premise = facts.reference(0)?;
    same(
        facts,
        premise,
        read.condition,
        "the condition the conclusion writes",
    )?;
    same_term(
        facts,
        read.arm,
        read.first,
        "the first arm the condition holds at",
    )
}

/// `!c` yields `cond(c, a, b) = b`: the second arm is the term wherever the condition fails.
pub fn cond_neg(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let read = Read::of(Rule::CondNeg, statement)?;
    let premise = facts.reference(0)?;
    let Formula::Not(inner) = premise else {
        return Err(format!(
            "cond_neg reads `!c` as its premise, and this line cites `{premise}`"
        ));
    };
    same(
        facts,
        inner,
        read.condition,
        "the condition the conclusion writes",
    )?;
    same_term(
        facts,
        read.arm,
        read.second,
        "the second arm the condition fails at",
    )
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Formula, Rule, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sort, Sorts};

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// The condition `0 < k`, the arm `a` and the arm `b`, at `Int`.
    fn condition() -> Formula {
        Formula::Atom(Atom::Lt(Term::Int(0), var("k")))
    }

    fn conditional() -> Term {
        Term::Cond(condition().boxed(), var("a").boxed(), var("b").boxed())
    }

    fn scope() -> Scope {
        let mut scope = Scope::default();
        scope.bind("k".to_owned(), Sort::Int);
        scope.bind("a".to_owned(), Sort::Int);
        scope.bind("b".to_owned(), Sort::Int);
        scope
    }

    fn equals(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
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

    /// Where the condition holds the term is its first arm, and the law reads that condition as its
    /// premise: another condition, another arm or no premise states something else.
    #[test]
    fn the_condition_holds_at_the_first_arm() {
        let at_first = equals(conditional(), var("a"));
        assert!(
            proves(Rule::CondPos, &[condition()], &at_first).is_ok(),
            "the first arm is the term where the condition holds"
        );
        let at_second = equals(conditional(), var("b"));
        assert!(
            proves(Rule::CondPos, &[condition()], &at_second).is_err(),
            "the second arm is not the term where the condition holds"
        );
        let unguarded = proves(Rule::CondPos, &[], &at_first);
        assert!(
            unguarded.is_err(),
            "the law reads a premise, and a line that cites none states it unguarded"
        );
        let elsewhere = Formula::Atom(Atom::Lt(Term::Int(0), var("a")));
        assert!(
            proves(Rule::CondPos, &[elsewhere], &at_first).is_err(),
            "a premise about another condition says nothing about this one"
        );
    }

    /// Where the condition fails the term is its second arm, and the premise is the negation of the
    /// condition the conclusion writes.
    #[test]
    fn the_condition_fails_at_the_second_arm() {
        let negated = Formula::Not(condition().boxed());
        let at_second = equals(conditional(), var("b"));
        assert!(
            proves(Rule::CondNeg, std::slice::from_ref(&negated), &at_second).is_ok(),
            "the second arm is the term where the condition fails"
        );
        let at_first = equals(conditional(), var("a"));
        assert!(
            proves(Rule::CondNeg, std::slice::from_ref(&negated), &at_first).is_err(),
            "the first arm is not the term where the condition fails"
        );
        assert!(
            proves(Rule::CondNeg, &[condition()], &at_second).is_err(),
            "the second arm's law reads the negation, not the condition"
        );
        assert!(
            proves(Rule::CondNeg, &[], &at_second).is_err(),
            "the second arm's law reads a premise"
        );
    }
}
