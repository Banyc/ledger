//! The sequence sort's two structural laws: `seq_induction`, at the element sort the conclusion
//! names, and `cons_inj`, which reads the two halves of a spine back out of the equation that states
//! it.

use ast::{Atom, Formula, Term};

use super::sets::is_set_constant;
use super::{Facts, same};
use crate::sort::Sort;
use crate::subst::{Holes, at_site, predicate_holes};

/// `P(t)`, the argument's statement at one site: its hole read as `to`, its fixed names as they
/// stand. The rule's `P` takes one argument, so a site fills its one hole.
fn instance(body: &Formula, holes: &Holes, to: &Term) -> Result<Formula, String> {
    at_site("P", body, holes, std::slice::from_ref(to))
}

/// The refusal for a conclusion that is not `all xs in Seq T: P(xs)`.
fn concluded(statement: &Formula) -> String {
    format!(
        "seq_induction concludes `all xs in Seq T: P(xs)`, and this line concludes `{statement}`"
    )
}

/// The element sort `T` a conclusion's `Seq T` names, and `None` for a binder set the elaboration
/// sorts as anything else. A sequence sort is the set of its own sequences, so `T` is one layer
/// down the sort the elaboration already holds — the sort table states no second copy of it.
fn element_of(facts: &Facts<'_>, set: &Term) -> Result<Option<Sort>, String> {
    Ok(match facts.sort_of(set)? {
        Sort::Set(inner) => match *inner {
            Sort::Seq(element) => Some(*element),
            _ => None,
        },
        _ => None,
    })
}

/// The two premises and the conclusion are the same predicate at `nil`, at `cons(a, xs)` and at the
/// bound sequence, at the element sort the conclusion names: `xs` binds over that sort's own sequence
/// constant and `a` over its set constant, which `nil` and `cons` generate in full.
pub fn seq_induction(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let body = facts.predicate("P")?.clone();
    let holes = predicate_holes(
        "P",
        1,
        &body,
        &facts.bound(),
        &|nom| facts.defines(nom),
        &facts.holes("P"),
    )?
    .ok_or_else(|| {
        "the argument for P must have one free variable the scope does not bind, and this one is a \
         statement"
            .to_owned()
    })?;
    let nil = facts.reference(0)?.clone();
    same(
        facts,
        &instance(&body, &holes, &Term::Nil)?,
        &nil,
        "the `nil` premise",
    )?;
    let Formula::All(done) = statement else {
        return Err(concluded(statement));
    };
    let Some(element) = element_of(facts, &done.set)? else {
        return Err(concluded(statement));
    };
    if !is_set_constant(&done.set) {
        return Err(format!(
            "seq_induction's conclusion binds `xs` over the sort's own constant, and this line \
             binds it over `{}`",
            done.set
        ));
    }
    let constant = Sort::Set(Box::new(element.clone()));
    let step = facts.reference(1)?.clone();
    let Formula::All(head) = &step else {
        return Err(format!(
            "seq_induction's step ranges `a` over the set constant of {element}, and this line \
             states `{step}`"
        ));
    };
    if !is_set_constant(&head.set) || facts.sort_of(&head.set)? != constant {
        return Err(format!(
            "seq_induction's step ranges `a` over the set constant of {element}, and this line \
             states `a in {}`",
            head.set
        ));
    }
    let over = done.set.clone();
    let Formula::All(tail) = head.body.as_ref() else {
        return Err(format!(
            "seq_induction's step ranges `xs` over {over}, and this line states `{}`",
            head.body
        ));
    };
    if tail.set != over {
        return Err(format!(
            "seq_induction's step ranges `xs` over {over}, and this line states `{}`",
            tail.set
        ));
    }
    let Formula::Imply(assumed, built) = tail.body.as_ref() else {
        return Err(format!(
            "seq_induction's step is `P(xs) => P(cons(a, xs))`, and states `{}`",
            tail.body
        ));
    };
    if head.var == tail.var {
        return Err(format!(
            "seq_induction's step binds `{0}` twice, so it cannot name the `a` and the `xs` apart",
            head.var
        ));
    }
    let a = Term::Var(head.var.clone());
    let xs = Term::Var(tail.var.clone());
    same(
        facts,
        &instance(&body, &holes, &xs)?,
        &assumed.clone(),
        "the step's hypothesis",
    )?;
    let extended = Term::Cons(a.boxed(), xs.boxed());
    same(
        facts,
        &instance(&body, &holes, &extended)?,
        &built.clone(),
        "the step's conclusion",
    )?;
    let done_var = Term::Var(done.var.clone());
    same(
        facts,
        &instance(&body, &holes, &done_var)?,
        &done.body,
        "the conclusion",
    )
}

/// The one shape `cons_inj` reads, for the message every premise that is not a spine shares.
const SPINE: &str = "cons(a, xs) = cons(b, ys)";

/// The premise's two sides as the four halves of one spine, or the refusal naming the shape the rule
/// reads. A premise that is not an equation, or whose side is not a `cons`, states no spine: `nil` has
/// no head and no tail, and a sequence variable is not known to be a `cons` at all.
fn spine(premise: &Formula) -> Result<(Term, Term, Term, Term), String> {
    let refused =
        || format!("cons_inj reads `{SPINE}` as its premise, and this line cites `{premise}`");
    let Formula::Atom(Atom::Eq(left, right)) = premise else {
        return Err(refused());
    };
    let (Term::Cons(a, xs), Term::Cons(b, ys)) = (left, right) else {
        return Err(refused());
    };
    Ok(((**a).clone(), (**xs).clone(), (**b).clone(), (**ys).clone()))
}

/// `cons(a, xs) = cons(b, ys)` yields `a = b && xs = ys`: `Seq T` is a free datatype whose one
/// constructor with arguments is `cons`, and the reducer identifies no two distinct spines, so the
/// rule reads the assumption the premise states and adds none. It is Lean's `List.cons.injEq`.
pub fn cons_inj(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let (a, xs, b, ys) = spine(facts.reference(0)?)?;
    let halves = Formula::And(
        Formula::Atom(Atom::Eq(a, b)).boxed(),
        Formula::Atom(Atom::Eq(xs, ys)).boxed(),
    );
    same(facts, &halves, statement, "the two halves of the spine")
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

    fn cons(head: Term, tail: Term) -> Term {
        Term::Cons(head.boxed(), tail.boxed())
    }

    fn sequence(name: &str) -> Term {
        var(name)
    }

    fn equals(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    fn both(first: Formula, second: Formula) -> Formula {
        Formula::And(first.boxed(), second.boxed())
    }

    fn scope() -> Scope {
        let mut scope = Scope::default();
        for name in ["a", "b", "c"] {
            scope.bind(name.to_owned(), Sort::Int);
        }
        for name in ["xs", "ys"] {
            scope.bind(name.to_owned(), Sort::Seq(Box::new(Sort::Int)));
        }
        scope
    }

    fn proves(premises: &[Formula], statement: &Formula) -> Result<(), String> {
        check(
            &Facts::new(
                Rule::ConsInj,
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

    /// The equation's own two spines are the ones the step reads back, in the order it writes them.
    #[test]
    fn the_two_halves_read_back_in_the_citations_order() {
        let held = equals(
            cons(var("a"), sequence("xs")),
            cons(var("b"), sequence("ys")),
        );
        let step = both(
            equals(var("a"), var("b")),
            equals(sequence("xs"), sequence("ys")),
        );
        assert!(
            proves(&[held], &step).is_ok(),
            "cons_inj refused the two halves of the spine it is stated at"
        );
    }

    /// A spine is a `cons` on both sides: a variable or a `nil` on either side states no head and no
    /// tail, so nothing is read back.
    #[test]
    fn a_premise_that_is_not_two_spines_states_nothing() {
        let step = both(
            equals(var("a"), var("b")),
            equals(sequence("xs"), sequence("ys")),
        );
        for held in [
            equals(cons(var("a"), sequence("xs")), sequence("ys")),
            equals(Term::Nil, cons(var("b"), sequence("ys"))),
            equals(sequence("xs"), sequence("ys")),
        ] {
            assert!(
                proves(std::slice::from_ref(&held), &step).is_err(),
                "cons_inj read a head and a tail off `{held}`"
            );
        }
    }

    /// The conclusion is the conjunction and both halves of it: one conjunct alone is half the
    /// equation, and a pair the premise does not name is another equation.
    #[test]
    fn a_narrowed_or_another_conclusion_is_refused() {
        let held = equals(
            cons(var("a"), sequence("xs")),
            cons(var("b"), sequence("ys")),
        );
        for step in [
            equals(var("a"), var("b")),
            both(
                equals(var("a"), var("c")),
                equals(sequence("xs"), sequence("ys")),
            ),
            both(
                equals(var("a"), var("b")),
                equals(sequence("xs"), sequence("xs")),
            ),
        ] {
            assert!(
                proves(std::slice::from_ref(&held), &step).is_err(),
                "cons_inj accepted `{step}`"
            );
        }
    }

    /// A deeper spine is still one spine: the heads are equal and the tails are equal as sequences,
    /// whether or not the tail is itself a `cons`.
    #[test]
    fn a_deep_spine_reads_one_layer_at_a_time() {
        let held = equals(
            cons(var("a"), cons(var("b"), sequence("xs"))),
            cons(var("c"), sequence("ys")),
        );
        let step = both(
            equals(var("a"), var("c")),
            equals(cons(var("b"), sequence("xs")), sequence("ys")),
        );
        assert!(
            proves(&[held], &step).is_ok(),
            "cons_inj read a spine one layer down as anything but its head and its tail"
        );
    }
}
