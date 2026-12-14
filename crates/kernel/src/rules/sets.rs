//! The rules that read membership: entering and leaving a union, a family union and a comprehension,
//! the empty set, and `Z`.

use ast::{Atom, Bind, Formula, Term};

use super::{Facts, same};
use crate::subst::{Fresh, substitute};

/// `t in A || t in B` yields `t in (A | B)`: a union has the members either side has.
pub fn union_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err("union_in concludes `t in (A | B)`".to_owned());
    };
    let Term::Union(left, right) = set else {
        return Err(format!("union_in needs a union, not `{set}`"));
    };
    let either = Formula::Or(
        Formula::Atom(Atom::In(element.clone(), left.as_ref().clone())).boxed(),
        Formula::Atom(Atom::In(element.clone(), right.as_ref().clone())).boxed(),
    );
    same(
        facts,
        &either,
        facts.reference(0)?,
        "the element is in one of the two sets",
    )
}

/// `t in (A | B)` yields `t in A || t in B`.
pub fn union_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(element, set)) = fact else {
        return Err(format!("union_out needs `t in (A | B)`, not `{fact}`"));
    };
    let Term::Union(left, right) = set else {
        return Err(format!("union_out needs a union, not `{set}`"));
    };
    let either = Formula::Or(
        Formula::Atom(Atom::In(element.clone(), left.as_ref().clone())).boxed(),
        Formula::Atom(Atom::In(element.clone(), right.as_ref().clone())).boxed(),
    );
    same(
        facts,
        &either,
        statement,
        "the element is in one of the two sets",
    )
}

/// The reading of a family union: some member of the family holds the element. It is one statement
/// whichever direction reads it, so the two rules share the one spelling of the law.
fn family_holds(element: &Term, family: &Term) -> Formula {
    let mut fresh = Fresh::default();
    let var = fresh.next("A");
    Formula::Some(Bind {
        var: var.clone(),
        set: family.clone(),
        body: Formula::Atom(Atom::In(element.clone(), Term::Var(var))).boxed(),
    })
}

/// `some A in S: t in A` yields `t in s_union(S)`: the members of a family's members are the
/// family union's members, and the empty family has none of either.
pub fn s_union_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err("s_union_in concludes `t in s_union(S)`".to_owned());
    };
    let Term::SUnion(inner) = set else {
        return Err(format!("s_union_in needs a family union, not `{set}`"));
    };
    same(
        facts,
        &family_holds(element, inner),
        facts.reference(0)?,
        "the element is in a member of the family",
    )
}

/// `t in s_union(S)` yields `some A in S: t in A`.
pub fn s_union_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(element, set)) = fact else {
        return Err(format!("s_union_out needs `t in s_union(S)`, not `{fact}`"));
    };
    let Term::SUnion(inner) = set else {
        return Err(format!("s_union_out needs a family union, not `{set}`"));
    };
    same(
        facts,
        &family_holds(element, inner),
        statement,
        "the element is in a member of the family",
    )
}

/// `t in a` and `F(t)` yield `t in {x in a: F(x)}`.
pub fn comprehend_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err("comprehend_in concludes `t in {x in a: F}`".to_owned());
    };
    let Term::Comprehend(bind) = set else {
        return Err(format!("comprehend_in needs a comprehension, not `{set}`"));
    };
    let inside = facts.reference(0)?;
    same(
        facts,
        &Formula::Atom(Atom::In(element.clone(), bind.set.clone())),
        inside,
        "the element is in the underlying set",
    )?;
    let mut fresh = Fresh::default();
    let condition = substitute(&bind.body, &bind.var, element, &mut fresh);
    same(facts, &condition, facts.reference(1)?, "the condition")
}

/// `t in {x in a: F(x)}` yields `t in a && F(t)`.
pub fn comprehend_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(element, set)) = fact else {
        return Err(format!("comprehend_out needs `t in {{..}}`, not `{fact}`"));
    };
    let Term::Comprehend(bind) = set else {
        return Err(format!("comprehend_out needs a comprehension, not `{set}`"));
    };
    let mut fresh = Fresh::default();
    let condition = substitute(&bind.body, &bind.var, element, &mut fresh);
    let both = Formula::And(
        Formula::Atom(Atom::In(element.clone(), bind.set.clone())).boxed(),
        condition.boxed(),
    );
    same(
        facts,
        &both,
        statement,
        "the underlying membership and the condition",
    )
}

/// `all x in X: x in A` yields `X in power_set(A)`: a subset is a member of the power set.
pub fn power_set_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = statement else {
        return Err("power_set_in concludes `X in power_set(A)`".to_owned());
    };
    let Term::Power(inner) = set else {
        return Err(format!("power_set_in needs a power set, not `{set}`"));
    };
    let Formula::All(bind) = facts.reference(0)? else {
        return Err("power_set_in needs `all x in X: x in A`".to_owned());
    };
    let var = Term::Var(bind.var.clone());
    same(
        facts,
        &Formula::Atom(Atom::In(var.clone(), element.clone())),
        &Formula::Atom(Atom::In(var.clone(), bind.set.clone())),
        "the subset the power set contains",
    )?;
    same(
        facts,
        &Formula::Atom(Atom::In(var, inner.as_ref().clone())),
        &bind.body,
        "every member of the subset is in the power set's base",
    )
}

/// `X in power_set(A)` yields `all x in X: x in A`: a member of the power set is a subset.
pub fn power_set_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(element, set)) = facts.reference(0)? else {
        return Err("power_set_out needs `X in power_set(A)`".to_owned());
    };
    let Term::Power(inner) = set else {
        return Err(format!("power_set_out needs a power set, not `{set}`"));
    };
    let Formula::All(bind) = statement else {
        return Err("power_set_out concludes `all x in X: x in A`".to_owned());
    };
    let var = Term::Var(bind.var.clone());
    same(
        facts,
        &Formula::Atom(Atom::In(var.clone(), element.clone())),
        &Formula::Atom(Atom::In(var.clone(), bind.set.clone())),
        "the subset the power set contains",
    )?;
    same(
        facts,
        &Formula::Atom(Atom::In(var, inner.as_ref().clone())),
        &bind.body,
        "every member of the subset is in the power set's base",
    )
}

/// `a in A` and `b in B` yield `pair(a, b) in pair_set(A, B)`: a pair is in the set of pairs exactly
/// when each component is in its own set.
pub fn pair_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(pair, set)) = statement else {
        return Err("pair_in concludes `pair(a, b) in pair_set(A, B)`".to_owned());
    };
    let Term::Pair(first, second) = pair else {
        return Err(format!("pair_in needs a pair, not `{pair}`"));
    };
    let Term::PairSet(left, right) = set else {
        return Err(format!("pair_in needs a pair set, not `{set}`"));
    };
    same(
        facts,
        &Formula::Atom(Atom::In(first.as_ref().clone(), left.as_ref().clone())),
        facts.reference(0)?,
        "the first component is in the first set",
    )?;
    same(
        facts,
        &Formula::Atom(Atom::In(second.as_ref().clone(), right.as_ref().clone())),
        facts.reference(1)?,
        "the second component is in the second set",
    )
}

/// The reading of a pair set: a member is the pair of two members. It is one statement whichever
/// direction reads it, so the two rules share the one spelling of the law.
fn pair_holds(element: &Term, left: &Term, right: &Term) -> Formula {
    let mut fresh = Fresh::default();
    let first = fresh.next("a");
    let second = fresh.next("b");
    let pair = Term::Pair(
        Term::Var(first.clone()).boxed(),
        Term::Var(second.clone()).boxed(),
    );
    Formula::Some(Bind {
        var: first,
        set: left.clone(),
        body: Formula::Some(Bind {
            var: second,
            set: right.clone(),
            body: Formula::Atom(Atom::Eq(element.clone(), pair)).boxed(),
        })
        .boxed(),
    })
}

/// `t in pair_set(A, B)` yields `some a in A: some b in B: t = pair(a, b)`: a member of a pair set is
/// a pair of its two members.
pub fn pair_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(element, set)) = fact else {
        return Err(format!(
            "pair_out needs `t in pair_set(A, B)`, not `{fact}`"
        ));
    };
    let Term::PairSet(left, right) = set else {
        return Err(format!("pair_out needs a pair set, not `{set}`"));
    };
    same(
        facts,
        &pair_holds(element, left, right),
        statement,
        "the pair its two components form",
    )
}

/// Nothing is an element of `{}`.
pub fn empty_elim(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let fact = facts.reference(0)?;
    let Formula::Atom(Atom::In(_, set)) = fact else {
        return Err(format!("empty_elim needs a membership, not `{fact}`"));
    };
    if *set != Term::Empty {
        return Err(format!(
            "empty_elim needs a membership in `{{}}`, not `{fact}`"
        ));
    }
    same(facts, &Formula::falsum(), statement, "false")
}

/// Every term is in the set constant of its own sort — `t in Z`, `t in Rat`, `t in Real`,
/// `t in Complex`, `t in Any`, `t in Seq T`, `t in Group` — and in the power set of one, which is
/// the constant of `Set T`. `well_sorted` has unified the element's sort with the constant's.
pub fn z_in(_facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let Formula::Atom(Atom::In(_, set)) = statement else {
        return Err(
            "z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned(),
        );
    };
    if is_set_constant(set) {
        return Ok(());
    }
    Err("z_in concludes `t in S`, where `S` is the set constant of `t`'s sort".to_owned())
}

/// Whether a term is the set constant a sort names: the term `ast::sort::constant` builds for it, or
/// the power set of one, since `power_set` of a whole universe is again a whole universe. `z_in`
/// concludes it and `data_induction` requires it of the step's `a`, so the two read one table.
pub(super) fn is_set_constant(term: &Term) -> bool {
    ast::sort::constant_sort(term).is_some()
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, Formula, Rule, SortName, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sorts};

    fn holds(set: Term) -> Result<(), String> {
        let statement = Formula::Atom(Atom::In(Term::Var("a".to_owned()), set));
        check(
            &Facts::new(
                Rule::ZIn,
                &[],
                &[],
                &[],
                &Env::default(),
                &Scope::default(),
                &Sorts::default(),
            ),
            &statement,
        )
    }

    fn proves(rule: Rule, premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                rule,
                premises,
                &[],
                &[],
                &Env::default(),
                &Scope::default(),
                &Sorts::default(),
            ),
            statement,
        )
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn member(element: Term, set: Term) -> Formula {
        Formula::Atom(Atom::In(element, set))
    }

    fn subset(of: Term, base: Term) -> Formula {
        Formula::All(Bind {
            var: "x".to_owned(),
            set: of,
            body: member(var("x"), base).boxed(),
        })
    }

    /// The rule concludes membership in the set constant a sort names: every row's constant, `Z`,
    /// `Rat`, `Real`, `Complex` and `Any` alike, and the constant each form derives, `power_set(Z)`,
    /// `Seq Int` and a carrier's own name. No other set: not a variable and not an intersection.
    #[test]
    fn z_in_reaches_the_set_constant_and_no_other_set() {
        let mut constants: Vec<Term> = ast::sort::ROWS
            .iter()
            .map(|row| row.constant.clone())
            .collect();
        for sort in [
            SortName::Set(Box::new(SortName::Int)),
            SortName::Seq(Box::new(SortName::Int)),
            SortName::Opaque("Group".to_owned()),
        ] {
            constants.push(ast::sort::constant(&sort));
        }
        for constant in constants {
            assert!(
                holds(constant.clone()).is_ok(),
                "z_in refused `a in {constant}`"
            );
        }
        for other in [
            Term::Empty,
            Term::Var("Group".to_owned()),
            Term::Inter(Term::Ints.boxed(), Term::Ints.boxed()),
        ] {
            assert!(
                holds(other.clone()).is_err(),
                "z_in concluded `a in {other}`"
            );
        }
    }

    /// `all x in X: x in A` is one direction of `Set.mem_powerset_iff`, and the rule reads the two
    /// terms it names: a subset of another set, and the same set under a different `all` binder, are
    /// not the rule's conclusion.
    #[test]
    fn power_set_in_reads_the_subset_it_concludes() {
        let conclusion = member(var("X"), Term::Power(var("A").boxed()));
        assert!(
            proves(Rule::PowerSetIn, &[subset(var("X"), var("A"))], &conclusion).is_ok(),
            "power_set_in refused `X in power_set(A)`"
        );
        for (premise, statement) in [
            (
                subset(var("X"), var("B")),
                member(var("X"), Term::Power(var("A").boxed())),
            ),
            (
                subset(var("Y"), var("A")),
                member(var("X"), Term::Power(var("A").boxed())),
            ),
            (subset(var("X"), var("A")), member(var("X"), var("A"))),
        ] {
            let refused = proves(Rule::PowerSetIn, std::slice::from_ref(&premise), &statement);
            assert!(refused.is_err(), "power_set_in concluded `{statement}`");
        }
    }

    /// The other direction: a member of a power set is a subset, and the binder the conclusion
    /// names is the one the fact's own set binds.
    #[test]
    fn power_set_out_reads_the_power_set_it_cites() {
        let fact = member(var("X"), Term::Power(var("A").boxed()));
        assert!(
            proves(
                Rule::PowerSetOut,
                std::slice::from_ref(&fact),
                &subset(var("X"), var("A"))
            )
            .is_ok(),
            "power_set_out refused `all x in X: x in A`"
        );
        for (premise, statement) in [
            (fact.clone(), subset(var("Y"), var("A"))),
            (fact.clone(), subset(var("X"), var("B"))),
            (member(var("X"), var("A")), subset(var("X"), var("A"))),
        ] {
            let refused = proves(Rule::PowerSetOut, &[premise], &statement);
            assert!(refused.is_err(), "power_set_out concluded `{statement}`");
        }
    }

    /// Either side of a union is a member of it, and leaving the union names the two sides; the
    /// reading is the term's own two operands, so a union of other sets is no reading of this one.
    #[test]
    fn the_union_rules_read_the_two_sets_the_term_names() {
        let either = Formula::Or(
            member(var("x"), var("A")).boxed(),
            member(var("x"), var("B")).boxed(),
        );
        let union = member(var("x"), Term::Union(var("A").boxed(), var("B").boxed()));
        assert!(
            proves(Rule::UnionIn, std::slice::from_ref(&either), &union).is_ok(),
            "union_in refused `x in (A | B)`"
        );
        assert!(
            proves(Rule::UnionOut, std::slice::from_ref(&union), &either).is_ok(),
            "union_out refused `x in A || x in B`"
        );
        let other = member(var("x"), Term::Union(var("A").boxed(), var("C").boxed()));
        let membership = member(var("x"), var("A"));
        for (rule, premise, statement) in [
            (Rule::UnionIn, either.clone(), other.clone()),
            (Rule::UnionIn, membership.clone(), union.clone()),
            (Rule::UnionOut, other, either.clone()),
            (Rule::UnionOut, membership, union.clone()),
        ] {
            assert!(
                proves(rule, std::slice::from_ref(&premise), &statement).is_err(),
                "{rule} concluded `{statement}` from `{premise}`"
            );
        }
    }

    /// A member of a member of a family is a member of the family union, and leaving the union names
    /// a member that holds the element. The law is the one `some` either direction states.
    #[test]
    fn the_family_union_rules_read_the_family_the_term_names() {
        let holds = |family: Term| {
            Formula::Some(Bind {
                var: "A".to_owned(),
                set: family,
                body: member(var("x"), var("A")).boxed(),
            })
        };
        let family = var("S");
        let union = member(var("x"), Term::SUnion(family.clone().boxed()));
        assert!(
            proves(Rule::SUnionIn, &[holds(family.clone())], &union).is_ok(),
            "s_union_in refused `x in s_union(S)`"
        );
        assert!(
            proves(
                Rule::SUnionOut,
                std::slice::from_ref(&union),
                &holds(family)
            )
            .is_ok(),
            "s_union_out refused `some A in S: x in A`"
        );
        let other = member(var("x"), Term::SUnion(var("T").boxed()));
        for (rule, premise, statement) in [
            (Rule::SUnionIn, holds(var("T")), union.clone()),
            (Rule::SUnionIn, member(var("x"), var("A")), union.clone()),
            (Rule::SUnionOut, other, holds(var("S"))),
            (Rule::SUnionOut, member(var("x"), var("A")), holds(var("S"))),
        ] {
            assert!(
                proves(rule, std::slice::from_ref(&premise), &statement).is_err(),
                "{rule} concluded `{statement}` from `{premise}`"
            );
        }
    }

    /// `pair_in` reads the two memberships the statement's pair names, and `pair_out` reads the two
    /// sets the cited pair set names: the pair is one statement either direction, so a step whose
    /// components or sets are other ones is no reading of the rule's.
    #[test]
    fn the_pair_rules_read_the_pair_and_the_two_sets_it_names() {
        let a = var("a");
        let b = var("b");
        let pair = |left: Term, right: Term| Term::Pair(left.boxed(), right.boxed());
        let sets = |left: Term, right: Term| Term::PairSet(left.boxed(), right.boxed());
        let into = member(pair(a.clone(), b.clone()), sets(var("A"), var("B")));
        assert!(
            proves(
                Rule::PairIn,
                &[member(a.clone(), var("A")), member(b.clone(), var("B"))],
                &into
            )
            .is_ok(),
            "pair_in refused `pair(a, b) in pair_set(A, B)`"
        );
        let out = Formula::Some(Bind {
            var: "x".to_owned(),
            set: var("A"),
            body: Formula::Some(Bind {
                var: "y".to_owned(),
                set: var("B"),
                body: Formula::Atom(Atom::Eq(var("p"), pair(var("x"), var("y")))).boxed(),
            })
            .boxed(),
        });
        assert!(
            proves(
                Rule::PairOut,
                &[member(var("p"), sets(var("A"), var("B")))],
                &out
            )
            .is_ok(),
            "pair_out refused `some x in A: some y in B: p = pair(x, y)`"
        );
        for (rule, premises, statement) in [
            (
                Rule::PairIn,
                vec![member(a.clone(), var("A")), member(b.clone(), var("A"))],
                into.clone(),
            ),
            (
                Rule::PairIn,
                vec![member(var("c"), var("A")), member(b.clone(), var("B"))],
                into.clone(),
            ),
            (
                Rule::PairIn,
                vec![member(a.clone(), var("A")), member(b.clone(), var("B"))],
                member(pair(a.clone(), b.clone()), sets(var("A"), var("C"))),
            ),
            (
                Rule::PairOut,
                vec![member(var("p"), sets(var("A"), var("C")))],
                out.clone(),
            ),
            (
                Rule::PairOut,
                vec![member(var("q"), sets(var("A"), var("B")))],
                out.clone(),
            ),
            (
                Rule::PairOut,
                vec![member(var("p"), sets(var("A"), var("B")))],
                Formula::Some(Bind {
                    var: "x".to_owned(),
                    set: var("A"),
                    body: Formula::Some(Bind {
                        var: "y".to_owned(),
                        set: var("B"),
                        body: Formula::Atom(Atom::Eq(var("p"), pair(var("y"), var("x")))).boxed(),
                    })
                    .boxed(),
                }),
            ),
        ] {
            let refused = proves(rule, &premises, &statement);
            assert!(refused.is_err(), "{rule} concluded `{statement}`");
        }
    }

    /// `z_in` reaches a product's constant the way it reaches every other one, `pair_set(Z, Rat)`
    /// for a term of sort `Int * Rat`, and not an arbitrary `pair_set(D, C)`: a subset is
    /// `pair_in`'s and `pair_out`'s.
    #[test]
    fn z_in_reaches_a_products_constant_and_no_other_pair_set() {
        for sort in [
            SortName::Product(Box::new(SortName::Int), Box::new(SortName::Rat)),
            SortName::Product(
                Box::new(SortName::Int),
                Box::new(SortName::Product(
                    Box::new(SortName::Rat),
                    Box::new(SortName::Real),
                )),
            ),
        ] {
            let constant = ast::sort::constant(&sort);
            assert!(
                holds(constant.clone()).is_ok(),
                "z_in refused `a in {constant}`"
            );
        }
        for (left, right) in [
            (Term::Var("D".to_owned()), Term::Rats),
            (Term::Ints, Term::Var("C".to_owned())),
            (Term::Empty, Term::Rats),
        ] {
            let set = Term::PairSet(left.boxed(), right.boxed());
            assert!(holds(set.clone()).is_err(), "z_in concluded `a in {set}`");
        }
    }

    /// The power set of a set constant is the constant of the sort `Set T`, so it holds every
    /// term of its element sort; the power set of anything else is a proper subset and holds only
    /// what the sort does not give away, so it is refused.
    #[test]
    fn z_in_reaches_the_power_set_of_a_constant_and_no_other_power_set() {
        for inner in [
            Term::Ints,
            Term::Seq(Box::new(SortName::Int)),
            Term::Opaque("Group".to_owned()),
            Term::Power(Term::Ints.boxed()),
        ] {
            let set = Term::Power(inner.boxed());
            assert!(holds(set.clone()).is_ok(), "z_in refused `a in {set}`");
        }
        for inner in [
            Term::Empty,
            Term::Var("Group".to_owned()),
            Term::Inter(Term::Ints.boxed(), Term::Ints.boxed()),
        ] {
            let set = Term::Power(inner.boxed());
            assert!(holds(set.clone()).is_err(), "z_in concluded `a in {set}`");
        }
    }
}
