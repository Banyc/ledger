//! `seq_induction`: the structural law of `Seq Int`, from `nil` and the `cons` step.

use ast::{Formula, SortName, Term};

use super::{Facts, same};
use crate::subst::{Fresh, predicate_hole, substitute};

/// The sequence sort `Seq Int` the rule quantifies over.
fn integers() -> Term {
    Term::Seq(Box::new(SortName::Int))
}

/// `P(t)`, the argument's statement with its one free variable replaced.
fn instance(body: &Formula, hole: &str, to: &Term) -> Formula {
    substitute(body, hole, to, &mut Fresh::default())
}

/// The two premises and the conclusion are the same predicate at `nil`, at `cons(a, xs)` and at the
/// bound sequence, so nothing but the argument's own shape is assumed. Each instance is built by
/// substitution, so `same` reads it back through the elaboration that writes its `nth` defaults.
pub fn seq_induction(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let body = facts.predicate("P")?.clone();
    let hole = predicate_hole("P", 1, &body)?.ok_or_else(|| {
        "the argument for P must have one free variable, and this one is a statement".to_owned()
    })?;
    let nil = facts.reference(0)?.clone();
    same(
        facts,
        &instance(&body, &hole, &Term::Nil),
        &nil,
        "the `nil` premise",
    )?;
    let over = integers();
    let step = facts.reference(1)?.clone();
    let Formula::All(element) = &step else {
        return Err(format!(
            "seq_induction needs `all a in Z: all xs in Seq Int: P(xs) => P(cons(a, xs))`, not `{step}`"
        ));
    };
    if element.set != Term::Ints {
        return Err(format!(
            "seq_induction's step ranges `a` over Z, and states `{}`",
            element.set
        ));
    }
    let Formula::All(tail) = element.body.as_ref() else {
        return Err(format!(
            "seq_induction's step ranges `xs` over Seq Int, and states `{}`",
            element.body
        ));
    };
    if tail.set != over {
        return Err(format!(
            "seq_induction's step ranges `xs` over Seq Int, and states `{}`",
            tail.set
        ));
    }
    let Formula::Imply(assumed, built) = tail.body.as_ref() else {
        return Err(format!(
            "seq_induction's step is `P(xs) => P(cons(a, xs))`, and states `{}`",
            tail.body
        ));
    };
    if element.var == tail.var {
        return Err(format!(
            "seq_induction's step binds `{0}` twice, so it cannot name the `a` and the `xs` apart",
            element.var
        ));
    }
    let a = Term::Var(element.var.clone());
    let xs = Term::Var(tail.var.clone());
    same(
        facts,
        &instance(&body, &hole, &xs),
        &assumed.clone(),
        "the step's hypothesis",
    )?;
    let extended = Term::Cons(a.boxed(), xs.boxed());
    same(
        facts,
        &instance(&body, &hole, &extended),
        &built.clone(),
        "the step's conclusion",
    )?;
    let Formula::All(done) = statement else {
        return Err(format!(
            "seq_induction concludes `all xs in Seq Int: P(xs)`, not `{statement}`"
        ));
    };
    if done.set != over {
        return Err(format!(
            "seq_induction concludes over Seq Int, and states `{}`",
            done.set
        ));
    }
    let done_var = Term::Var(done.var.clone());
    same(
        facts,
        &instance(&body, &hole, &done_var),
        &done.body,
        "the conclusion",
    )
}
