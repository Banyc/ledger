//! `seq_induction`: the structural law of `Seq T`, at the element sort the conclusion names.

use ast::{Formula, Term};

use super::sets::is_set_constant;
use super::{Facts, same};
use crate::sort::Sort;
use crate::subst::{Hole, at_site, predicate_hole};

/// `P(t)`, the argument's statement at one site: its hole read as `to`, its fixed names as they
/// stand.
fn instance(body: &Formula, hole: &Hole, to: &Term) -> Result<Formula, String> {
    at_site("P", body, hole, to)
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
    let hole = predicate_hole("P", 1, &body, &facts.bound())?.ok_or_else(|| {
        "the argument for P must have one free variable the scope does not bind, and this one is a \
         statement"
            .to_owned()
    })?;
    let nil = facts.reference(0)?.clone();
    same(
        facts,
        &instance(&body, &hole, &Term::Nil)?,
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
        &instance(&body, &hole, &xs)?,
        &assumed.clone(),
        "the step's hypothesis",
    )?;
    let extended = Term::Cons(a.boxed(), xs.boxed());
    same(
        facts,
        &instance(&body, &hole, &extended)?,
        &built.clone(),
        "the step's conclusion",
    )?;
    let done_var = Term::Var(done.var.clone());
    same(
        facts,
        &instance(&body, &hole, &done_var)?,
        &done.body,
        "the conclusion",
    )
}
