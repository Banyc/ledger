//! The guarded `repeat` laws and the `product` laws: each states an equation the reducer cannot reach
//! at a symbolic count or a symbolic sequence, with the premise that makes it true. Without the
//! premise the successor reads a `cons` off `repeat(a, 0)` and the length counts `-1` positions.

use ast::{Atom, Formula, Rule, SortName, Term};

use super::{Facts, same};
use crate::subst::{Fresh, substitute};

/// The refusal that names the equation a rule reduces.
fn equation(rule: Rule, statement: &Formula) -> String {
    let shape = match rule {
        Rule::RepeatSucc => "repeat(a, k + 1) = cons(a, repeat(a, k))",
        Rule::RepeatLength => "length(repeat(a, k)) = k",
        Rule::RepeatNonpos => "repeat(a, k) = nil",
        Rule::ProductRepeatSucc => "product(repeat(a, k + 1)) = a * product(repeat(a, k))",
        _ => "nth(repeat(a, j), i) = a",
    };
    format!("{rule} concludes `{shape}`, and this line concludes `{statement}`")
}

/// `product(repeat(a, k + 1)) = a * product(repeat(a, k))` at the count `k` the repeated sequence
/// steps from and to: the product of one more copy is the entry times the `k`-copy product.
fn product(statement: &Formula) -> Result<Term, String> {
    let refused = || equation(Rule::ProductRepeatSucc, statement);
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Product(inner) = left else {
        return Err(refused());
    };
    let Term::Repeat(head, count) = inner.as_ref() else {
        return Err(refused());
    };
    let Term::Add(step, one) = count.as_ref() else {
        return Err(refused());
    };
    let Term::Mul(held, rest) = right else {
        return Err(refused());
    };
    let Term::Product(base) = rest.as_ref() else {
        return Err(refused());
    };
    let Term::Repeat(again, from) = base.as_ref() else {
        return Err(refused());
    };
    if one.as_ref() != &Term::Int(1) || held != head || again != head || from != step {
        return Err(refused());
    }
    Ok(step.as_ref().clone())
}

/// The count the equation states: the summand `k` of the successor law's `k + 1`, and the count the
/// length law counts to. The count a non-negative premise guards is this one.
fn counted(rule: Rule, statement: &Formula) -> Result<Term, String> {
    let refused = || equation(rule, statement);
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    match (rule, left, right) {
        (Rule::RepeatSucc, Term::Repeat(head, count), Term::Cons(held, tail)) => {
            let Term::Add(step, one) = count.as_ref() else {
                return Err(refused());
            };
            let Term::Repeat(again, base) = tail.as_ref() else {
                return Err(refused());
            };
            if one.as_ref() == &Term::Int(1) && step == base && head == held && head == again {
                Ok(step.as_ref().clone())
            } else {
                Err(refused())
            }
        }
        (Rule::RepeatLength, Term::Length(inner), stated) => {
            let Term::Repeat(_, count) = inner.as_ref() else {
                return Err(refused());
            };
            if count.as_ref() == stated {
                Ok(stated.clone())
            } else {
                Err(refused())
            }
        }
        _ => Err(refused()),
    }
}

/// `repeat(a, k + 1) = cons(a, repeat(a, k))` at the count `k` the equation writes on both sides:
/// the step and the tail state the same count, and the head is the repeated entry.
fn successor(statement: &Formula) -> Result<Term, String> {
    counted(Rule::RepeatSucc, statement)
}

/// `length(repeat(a, k)) = k` at the count `k` the equation counts to.
fn length(statement: &Formula) -> Result<Term, String> {
    counted(Rule::RepeatLength, statement)
}

/// `nth(repeat(a, j), i) = a` at the count `j` the sequence repeats and the index `i` it reads.
fn read(statement: &Formula) -> Result<(Term, Term), String> {
    let refused = || equation(Rule::RepeatNth, statement);
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Nth(list, index) = left else {
        return Err(refused());
    };
    let Term::Repeat(head, count) = list.as_ref() else {
        return Err(refused());
    };
    if head.as_ref() != right {
        return Err(refused());
    }
    Ok((count.as_ref().clone(), index.as_ref().clone()))
}

/// The count a `0 < k || 0 = k` premise guards, which is what makes the successor and the length
/// laws true: at `k = -1` they read a `cons` and a length off a sequence of none.
fn nonnegative(rule: Rule, premise: &Formula, count: &Term) -> Result<(), String> {
    let expected = Formula::Or(
        Formula::Atom(Atom::Lt(Term::Int(0), count.clone())).boxed(),
        Formula::Atom(Atom::Eq(Term::Int(0), count.clone())).boxed(),
    );
    if *premise == expected {
        Ok(())
    } else {
        Err(format!(
            "{rule} reads `0 < k || 0 = k` as its premise, and this line cites `{premise}`"
        ))
    }
}

/// The index a range premise is in and the count it is below: the elaborated `Range(j)`, which is
/// `{i in Z: (0 < i || 0 = i) && i < j}`. The replay unfolds a premise before any rule reads it, so
/// the rule reads that comprehension and not the name `Range`.
fn ranged(rule: Rule, premise: &Formula, count: &Term, index: &Term) -> Result<(), String> {
    let Formula::Atom(Atom::In(held, Term::Comprehend(bind))) = premise else {
        return Err(format!(
            "{rule} reads `i in Range(j)` as its premise, and this line cites `{premise}`"
        ));
    };
    if ast::sort::constant_sort(&bind.set) != Some(SortName::Int) {
        return Err(format!(
            "{rule} reads a count's range, which `def Range` comprehends over Z, and this premise \
             comprehends over `{}`",
            bind.set
        ));
    }
    let mut fresh = Fresh::default();
    let condition = substitute(&bind.body, &bind.var, held, &mut fresh);
    let Formula::And(at_least, bounded) = &condition else {
        return Err(format!(
            "{rule} reads a range membership `(0 < i || 0 = i) && i < j`, and this premise states \
             `{condition}`"
        ));
    };
    let in_bounds = Formula::Or(
        Formula::Atom(Atom::Lt(Term::Int(0), held.clone())).boxed(),
        Formula::Atom(Atom::Eq(Term::Int(0), held.clone())).boxed(),
    );
    let Formula::Atom(Atom::Lt(bounded_index, bound)) = &**bounded else {
        return Err(format!(
            "{rule} reads a range membership `i < j`, and this premise states `{condition}`"
        ));
    };
    if **at_least != in_bounds || bounded_index != index {
        return Err(format!(
            "{rule} reads the range `(0 < i || 0 = i) && i < j` of the index its equation reads, \
             and this premise states `{condition}`"
        ));
    }
    if held != index || bound != count {
        return Err(format!(
            "{rule}'s premise guards `{held}` below `{bound}`, and the sequence is \
             `repeat(a, {count})` read at `{index}`"
        ));
    }
    Ok(())
}

/// `0 < k || 0 = k` yields `repeat(a, k + 1) = cons(a, repeat(a, k))`: one more copy is the entry
/// consed onto the `k`-copy sequence, and below zero there is no copy to add one to.
pub fn repeat_succ(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let count = successor(statement)?;
    let premise = facts.reference(0)?;
    nonnegative(Rule::RepeatSucc, premise, &count)
}

/// `0 < k || 0 = k` yields `length(repeat(a, k)) = k`: the sequence has as many positions as it
/// repeats its entry, and at a negative count it is empty and no law counts it.
pub fn repeat_length(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let count = length(statement)?;
    let premise = facts.reference(0)?;
    nonnegative(Rule::RepeatLength, premise, &count)
}

/// `i in Range(j)` yields `nth(repeat(a, j), i) = a`: every position the count opens reads the one
/// entry the sequence repeats.
pub fn repeat_nth(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let (count, index) = read(statement)?;
    let premise = facts.reference(0)?;
    ranged(Rule::RepeatNth, premise, &count, &index)
}

/// `!(0 < k)` yields `repeat(a, k) = nil`: a count at most zero opens no copy, which is the same
/// fact the reducer states at a literal count and the guard that keeps `nth` and `length` total.
pub fn repeat_nonpos(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let refused = || equation(Rule::RepeatNonpos, statement);
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Repeat(_, count) = left else {
        return Err(refused());
    };
    if right != &Term::Nil {
        return Err(refused());
    }
    let premise = facts.reference(0)?;
    let expected =
        Formula::Not(Formula::Atom(Atom::Lt(Term::Int(0), count.as_ref().clone())).boxed());
    if *premise == expected {
        Ok(())
    } else {
        Err(format!(
            "{rule} reads `!(0 < k)` as its premise, and this line cites `{premise}`",
            rule = Rule::RepeatNonpos
        ))
    }
}

/// `0 < k || 0 = k` yields `product(repeat(a, k + 1)) = a * product(repeat(a, k))`: the fold of one
/// more copy is the entry times the fold of the rest, at every count the guard admits. It is a law of
/// its own because a rewrite cannot reach the `cons` the composition with `product`'s step would use.
pub fn product_repeat_succ(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let count = product(statement)?;
    let premise = facts.reference(0)?;
    nonnegative(Rule::ProductRepeatSucc, premise, &count)
}

/// `xs = ys` yields `product(xs) = product(ys)`: the fold is a function of its sequence, so two
/// sequences that are one value fold to one value, and no other equality reaches it. It reads no
/// count, so it identifies no two products the sequences do not, and no fold of another carrier.
pub fn product_equal(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let refused = || {
        format!(
            "product_equal concludes `product(xs) = product(ys)` from `xs = ys`, and this line \
             concludes `{statement}`"
        )
    };
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    if !matches!(left, Term::Product(_)) && !matches!(right, Term::Product(_)) {
        return Err(refused());
    }
    let premise = facts.reference(0)?;
    let Formula::Atom(Atom::Eq(first, second)) = premise else {
        return Err(format!(
            "product_equal needs an equality of sequences, and this line cites `{premise}`"
        ));
    };
    for (from, to) in [(first, second), (second, first)] {
        let wanted = Formula::Atom(Atom::Eq(
            Term::Product(from.clone().boxed()),
            Term::Product(to.clone().boxed()),
        ));
        if same(
            facts,
            &wanted,
            statement,
            "the two products of one sequence",
        )
        .is_ok()
        {
            return Ok(());
        }
    }
    Err(format!(
        "product_equal reads an equality of the products' sequences, and this line cites \
         `{premise}`"
    ))
}
