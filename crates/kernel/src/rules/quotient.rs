//! `quotient_lift`: a term family `F(x)` respecting `R` computes at `q(a)` as `F(a)` through the
//! description `the(y, some x in X: q(a) = q(x) && y = F(x))`; the proof is Lean's `Quot.lift`.

use ast::{Atom, Bind, Formula, Term};

use super::Facts;
use crate::subst::{Fresh, substitute, substitute_term};

/// Read an equality `q(a) = q(x)` of class-map applications, returning the map, the outer
/// representative variable, the description's own variable, and whether the written order is
/// `q(a) = q(x)`.
fn class_pair(term: &Formula, x: &str, facts: &Facts<'_>) -> Option<(String, String, bool)> {
    let Formula::Atom(Atom::Eq(left, right)) = term else {
        return None;
    };
    let head = |side: &Term| match side {
        Term::Call(name, args) if args.len() == 1 && facts.quotient_of_map(name).is_some() => {
            match &args[0] {
                Term::Var(var) => Some((name.clone(), var.clone())),
                _ => None,
            }
        }
        _ => None,
    };
    let (q1, u1) = head(left)?;
    let (q2, u2) = head(right)?;
    if q1 != q2 {
        return None;
    }
    if u2 == x && u1 != x {
        Some((q1, u1, true))
    } else if u1 == x && u2 != x {
        Some((q1, u2, false))
    } else {
        None
    }
}

pub fn quotient_lift(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    let written = facts.stated()?;
    let Formula::Atom(Atom::Eq(lhs, rhs)) = written else {
        return Err(format!(
            "quotient_lift concludes `the(y, some x in X: q(a) = q(x) && y = F(x)) = F(a)`, and this line concludes `{written}`"
        ));
    };
    let Term::The(described, _) = lhs else {
        return Err(format!(
            "quotient_lift concludes the description on the quotient on its left, and `{lhs}` is not one"
        ));
    };
    let y = described.var.clone();
    let Formula::Some(inner) = described.body.as_ref() else {
        return Err(
            "quotient_lift reads `the(y, some x in X: q(a) = q(x) && y = F(x))`, and the left side is not that description"
                .to_owned(),
        );
    };
    let x = inner.var.clone();
    let Formula::And(first, second) = inner.body.as_ref() else {
        return Err(format!(
            "quotient_lift reads two conjuncts in the description, and `{}` has no conjunction",
            inner.body
        ));
    };
    let (class_term, other) = if class_pair(first, &x, facts).is_some() {
        (first.as_ref().clone(), second.as_ref().clone())
    } else if class_pair(second, &x, facts).is_some() {
        (second.as_ref().clone(), first.as_ref().clone())
    } else {
        return Err(format!(
            "quotient_lift reads `q(a) = q(x)` in the description, and `{first} && {second}` has no such conjunct"
        ));
    };
    let (map, a, _forward) =
        class_pair(&class_term, &x, facts).expect("the class conjunct matched");
    let quotient = facts
        .quotient_of_map(&map)
        .ok_or_else(|| format!("{map} is no quotient class map"))?;
    let Some((actual_base, actual_set)) =
        facts.quotient_base(&quotient.base, &quotient.params, &inner.set)?
    else {
        return Err(format!(
            "quotient_lift's description ranges over {}, and `{}` is another set",
            quotient.base, inner.set
        ));
    };
    let rows = |term: &Term| substitute_term(term, "Int", &Term::Ints, &mut Fresh::default());
    let found = facts.normalize_term(&inner.set)?;
    let expected = facts.normalize_term(&actual_set)?;
    if crate::subst::canonical(&rows(&found)) != crate::subst::canonical(&rows(&expected)) {
        return Err(format!(
            "quotient_lift's description ranges over {}, and `{}` is another set",
            actual_base, inner.set
        ));
    }
    let other_text = other.to_string();
    let Formula::Atom(Atom::Eq(left, right)) = other else {
        return Err(format!(
            "quotient_lift reads `y = F(x)` in the description, and `{other_text}` is not an equality"
        ));
    };
    let template = if left == Term::Var(y.clone()) {
        right
    } else if right == Term::Var(y.clone()) {
        left
    } else {
        return Err(format!(
            "quotient_lift reads `y = F(x)` in the description, and `{other_text}` names no `{y}`"
        ));
    };
    let instantiate = |to: &str| {
        substitute_term(
            &template,
            &x,
            &Term::Var(to.to_owned()),
            &mut Fresh::default(),
        )
    };
    let at_a = instantiate(&a);
    let lhs_check = facts.normalize_term(&at_a)?;
    let rhs_check = facts.normalize_term(rhs)?;
    if crate::subst::canonical(&lhs_check) != crate::subst::canonical(&rhs_check) {
        return Err(format!(
            "quotient_lift concludes `{rhs}`, and the description's family instantiated at {a} is `{at_a}`"
        ));
    }
    let mut fresh = Fresh::default();
    fresh.seed(crate::subst::term_names(&template));
    fresh.seed([a.clone(), x.clone(), y.clone()]);
    let u = fresh.next("u");
    let v = fresh.next("v");
    let at_u = instantiate(&u);
    let at_v = instantiate(&v);
    let mut relation_arguments: Vec<Term> = match &actual_base {
        ast::SortName::Indexed(_, _, terms) => terms.clone(),
        _ => quotient
            .value_params
            .iter()
            .map(|parameter| Term::Var(parameter.name.clone()))
            .collect(),
    };
    relation_arguments.push(Term::Var(u.clone()));
    relation_arguments.push(Term::Var(v.clone()));
    let related = Formula::Atom(Atom::Call(quotient.relation.clone(), relation_arguments));
    let equal = Formula::Atom(Atom::Eq(at_u, at_v));
    let respect = Formula::All(Bind {
        var: u,
        set: actual_set.clone(),
        body: Formula::All(Bind {
            var: v,
            set: actual_set.clone(),
            body: Formula::Imply(related.boxed(), equal.boxed()).boxed(),
        })
        .boxed(),
    });
    let expected = facts.elaborate(&respect)?;
    let given = facts.elaborate(facts.reference(0)?)?;
    let rows = |formula: &Formula| substitute(formula, "Int", &Term::Ints, &mut Fresh::default());
    if crate::subst::canonical_formula(&rows(&expected))
        != crate::subst::canonical_formula(&rows(&given))
    {
        return Err(format!(
            "the respect condition for the term family is `{expected}`, and the step says `{given}`"
        ));
    }
    Ok(())
}
