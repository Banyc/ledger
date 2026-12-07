//! The guarded `nth` laws — the equations the reducer does not reach at a symbolic index, each
//! carrying the premise that makes it true — and the count of a concatenation. Without the guard the
//! successor forces `t = nth(xs, -1)`, each append reads the other sequence, and the zero law reads a
//! head off a `nil`.

use ast::{Atom, Formula, Rule, SortName, Term};

use super::Facts;
use crate::subst::{Fresh, substitute};

/// The refusal that names the equation a rule reduces.
fn equation(rule: Rule, shape: &str, statement: &Formula) -> String {
    format!("{rule} concludes `{shape}`, and this line concludes `{statement}`")
}

/// The equation's index, and the sequence whose length the guard bounds: the tail of the `cons` the
/// successor law sheds, the first sequence of an `append` read on the left, and the second read at the
/// first length plus an index.
struct Indexed {
    sequence: Term,
    index: Term,
}

/// The equation a law concludes, `nth(list, index) = right`, as the elaboration wrote it. Every shape
/// the law does not state is refused here, so what the rule accepts is exactly what it concludes.
pub(super) struct Concluded<'a> {
    pub(super) list: &'a Term,
    pub(super) index: &'a Term,
    pub(super) right: &'a Term,
}

impl<'a> Concluded<'a> {
    pub(super) fn read(
        rule: Rule,
        shape: &str,
        statement: &'a Formula,
    ) -> Result<Concluded<'a>, String> {
        let refused = || equation(rule, shape, statement);
        let Formula::Atom(Atom::Eq(left, right)) = statement else {
            return Err(refused());
        };
        let Term::Nth(list, index) = left else {
            return Err(refused());
        };
        Ok(Concluded { list, index, right })
    }
}

/// The sequence and index of the equation the successor and append laws reduce. Every shape those
/// laws do not state is refused here, so what each accepts is exactly what it concludes.
fn sides(rule: Rule, shape: &str, statement: &Formula) -> Result<Indexed, String> {
    let refused = || equation(rule, shape, statement);
    let conclusion = Concluded::read(rule, shape, statement)?;
    let Term::Nth(sequence, read) = conclusion.right else {
        return Err(refused());
    };
    match (rule, conclusion.list) {
        (Rule::NthConsSucc, Term::Cons(_, tail)) => {
            let Term::Add(step, one) = conclusion.index else {
                return Err(refused());
            };
            if step == read && **one == Term::Int(1) && sequence == tail {
                Ok(Indexed {
                    sequence: (**tail).clone(),
                    index: (**step).clone(),
                })
            } else {
                Err(refused())
            }
        }
        (Rule::NthAppendLeft, Term::Append(first, _)) => {
            if conclusion.index == &**read && sequence == first {
                Ok(Indexed {
                    sequence: (**first).clone(),
                    index: conclusion.index.clone(),
                })
            } else {
                Err(refused())
            }
        }
        (Rule::NthAppendRight, Term::Append(first, second)) => {
            let Term::Add(length, step) = conclusion.index else {
                return Err(refused());
            };
            let Term::Length(counted) = &**length else {
                return Err(refused());
            };
            if counted == first && step == read && sequence == second {
                Ok(Indexed {
                    sequence: (**second).clone(),
                    index: (**step).clone(),
                })
            } else {
                Err(refused())
            }
        }
        _ => Err(refused()),
    }
}

/// The index a range premise is in, and the bound it is below: the elaborated `Range(n)`, which is
/// `{k in Z: (0 < k || 0 = k) && k < n}`. The replay unfolds a premise before any rule reads it, so
/// the rule reads that comprehension and not the name `Range`.
pub(super) fn ranged(rule: Rule, premise: &Formula) -> Result<(Term, Term), String> {
    let Formula::Atom(Atom::In(index, Term::Comprehend(bind))) = premise else {
        return Err(format!(
            "{rule} reads `k in Range(length(xs))` as its premise, and this line cites `{premise}`"
        ));
    };
    if ast::sort::constant_sort(&bind.set) != Some(SortName::Int) {
        return Err(format!(
            "{rule} reads a sequence's range, which `def Range` comprehends over Z, and this premise \
             comprehends over `{}`",
            bind.set
        ));
    }
    let mut fresh = Fresh::default();
    let condition = substitute(&bind.body, &bind.var, index, &mut fresh);
    let Formula::And(at_least, bounded) = &condition else {
        return Err(format!(
            "{rule} reads a range membership `(0 < k || 0 = k) && k < n`, and this premise states \
             `{condition}`"
        ));
    };
    let in_bounds = Formula::Or(
        Formula::Atom(Atom::Lt(Term::Int(0), index.clone())).boxed(),
        Formula::Atom(Atom::Eq(Term::Int(0), index.clone())).boxed(),
    );
    let Formula::Atom(Atom::Lt(bounded_index, bound)) = &**bounded else {
        return Err(format!(
            "{rule} reads a range membership `k < length(xs)`, and this premise states `{condition}`"
        ));
    };
    if **at_least != in_bounds || bounded_index != index {
        return Err(format!(
            "{rule} reads the range `(0 < k || 0 = k) && k < n` of the index its equation reduces \
             at, and this premise states `{condition}`"
        ));
    }
    Ok((index.clone(), bound.clone()))
}

/// The premise's range is the one the equation needs: its index is the equation's, and its bound is
/// the length of the sequence `nth` reads.
fn guard(facts: &Facts<'_>, rule: Rule, shape: &str, statement: &Formula) -> Result<(), String> {
    let read = sides(rule, shape, statement)?;
    let premise = facts.reference(0)?;
    let (guarded, bound) = ranged(rule, premise)?;
    if guarded != read.index {
        return Err(format!(
            "{rule}'s premise guards `{guarded}`, and the equation it concludes indexes `{}`",
            read.index
        ));
    }
    let length = Term::Length(read.sequence.clone().boxed());
    if bound != length {
        return Err(format!(
            "{rule}'s premise guards `{guarded}` below `{bound}`, and the index is inside the \
             sequence only below `{length}`"
        ));
    }
    Ok(())
}

/// `k in Range(length(xs))` yields `nth(cons(t, xs), k + 1) = nth(xs, k)`: the head is `k + 1` steps
/// from the index, so the successor sheds it and the tail is the same sequence one shorter.
pub fn nth_cons_succ(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "nth(cons(t, xs), k + 1) = nth(xs, k)";
    guard(facts, Rule::NthConsSucc, shape, statement)
}

/// `0 = k` yields `nth(cons(t, xs), k) = t`: the guard fixes the index at the literal the reducer
/// reads a `cons`'s head at, so the rule states that reduction at a symbolic index. Another list or
/// right side has no such head, and an index the premise does not fix at zero is another law's.
pub fn nth_cons_zero(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "nth(cons(t, xs), k) = t";
    let refused = || equation(Rule::NthConsZero, shape, statement);
    let conclusion = Concluded::read(Rule::NthConsZero, shape, statement)?;
    let Term::Cons(head, _) = conclusion.list else {
        return Err(refused());
    };
    if conclusion.right != &**head {
        return Err(refused());
    }
    let premise = facts.reference(0)?;
    let Formula::Atom(Atom::Eq(zero, guarded)) = premise else {
        return Err(format!(
            "{} reads `0 = k` as its premise, and this line cites `{premise}`",
            Rule::NthConsZero
        ));
    };
    if *zero != Term::Int(0) {
        return Err(format!(
            "{} reads `0 = k` as its premise, and this premise states `{zero} = {guarded}`",
            Rule::NthConsZero
        ));
    }
    if *guarded != *conclusion.index {
        return Err(format!(
            "{}'s premise fixes `{guarded}` at zero, and the equation it concludes indexes `{}`",
            Rule::NthConsZero,
            conclusion.index
        ));
    }
    Ok(())
}

/// `k in Range(length(xs))` yields `nth(append(xs, ys), k) = nth(xs, k)`: below the first length the
/// concatenation reads the first sequence.
pub fn nth_append_left(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "nth(append(xs, ys), k) = nth(xs, k)";
    guard(facts, Rule::NthAppendLeft, shape, statement)
}

/// `k in Range(length(ys))` yields `nth(append(xs, ys), length(xs) + k) = nth(ys, k)`: at the first
/// length plus an index of the second, the concatenation reads the second sequence.
pub fn nth_append_right(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "nth(append(xs, ys), length(xs) + k) = nth(ys, k)";
    guard(facts, Rule::NthAppendRight, shape, statement)
}

/// `length(append(xs, ys)) = length(xs) + length(ys)`: the count of a concatenation is the sum of the
/// counts, at every element sort. `seq_induction` induces at the one sort its conclusion names, and a
/// `Seq T` law is no instance of a `Seq U` one, so the law is the kernel's and not a lemma per sort.
pub fn append_length(_facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "length(append(xs, ys)) = length(xs) + length(ys)";
    let refused =
        || format!("append_length concludes `{shape}`, and this line concludes `{statement}`");
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return Err(refused());
    };
    let Term::Length(appended) = left else {
        return Err(refused());
    };
    let Term::Append(first, second) = appended.as_ref() else {
        return Err(refused());
    };
    let sum = Term::Add(
        Term::Length(first.clone()).boxed(),
        Term::Length(second.clone()).boxed(),
    );
    if *right != sum {
        return Err(refused());
    }
    Ok(())
}
