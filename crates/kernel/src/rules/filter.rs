//! The filter former's three laws: an entry a sequence reads and its formula accepts sits at an index
//! of the filter, an entry of the filter is such an entry, and a filter of a sequence without repeats
//! has none. They are the whole of its reading, and it reduces nothing but `filter(nil, y, F)`.

use ast::{Atom, Bind, FBind, Formula, Name, Rule, Term};

use super::nth;
use super::{Facts, same, same_term};
use crate::subst::{Fresh, substitute};

/// The sequence a filter reads, and the formula its entries are kept by.
struct Filtered<'a> {
    sequence: &'a Term,
    entry: &'a FBind,
}

impl<'a> Filtered<'a> {
    /// The two arguments a term writes, when it is the former.
    fn of(term: &'a Term) -> Option<Filtered<'a>> {
        let Term::Filter(sequence, entry) = term else {
            return None;
        };
        Some(Filtered { sequence, entry })
    }

    /// The formula that holds of an entry the filter keeps.
    fn accepts(&self, element: &Term) -> Formula {
        let mut fresh = Fresh::default();
        substitute(&self.entry.body, &self.entry.var, element, &mut fresh)
    }
}

/// The bound of the range a quantifier ranges over: the `k` a `some` or `all` binds is a member of
/// the elaborated `Range(n)`, and `n` is what a law reads it against.
fn guarded(rule: Rule, variable: &Name, set: &Term) -> Result<Term, String> {
    let membership = Formula::Atom(Atom::In(Term::Var(variable.clone()), set.clone()));
    nth::ranged(rule, &membership).map(|(_, bound)| bound)
}

/// A range says how long its sequence is: `Range(length(xs))` and no other range.
fn counts(facts: &Facts<'_>, bound: &Term, sequence: &Term) -> Result<(), String> {
    same_term(
        facts,
        bound,
        &Term::Length(sequence.clone().boxed()),
        "the range the statement writes bounds its index by",
    )
}

/// A `some j in Range(length(xs)): nth(xs, j) = t` reading: the sequence the index reads, the index
/// the statement binds, the bound of its range, and the entry read there.
struct Read<'a> {
    list: &'a Term,
    bound: Term,
    element: &'a Term,
}

impl<'a> Read<'a> {
    /// The shape, read off one statement.
    fn of(rule: Rule, shape: &str, statement: &'a Formula) -> Result<Read<'a>, String> {
        let refused =
            || format!("{rule} concludes `{shape}`, and this line concludes `{statement}`");
        let Formula::Some(bind) = statement else {
            return Err(refused());
        };
        let bound = guarded(rule, &bind.var, &bind.set).map_err(|_| refused())?;
        let Formula::Atom(Atom::Eq(left, right)) = bind.body.as_ref() else {
            return Err(refused());
        };
        let Term::Nth(list, index) = left else {
            return Err(refused());
        };
        if index.as_ref() != &Term::Var(bind.var.clone()) {
            return Err(refused());
        }
        Ok(Read {
            list,
            bound,
            element: right,
        })
    }
}

/// A `some j in Range(length(xs)): nth(xs, j) = t && F(t)` reading: the same four, and the formula
/// the filter keeps the entry by.
struct Accepted<'a> {
    list: &'a Term,
    bound: Term,
    element: &'a Term,
    condition: &'a Formula,
}

impl<'a> Accepted<'a> {
    /// The shape, read off one statement.
    fn of(rule: Rule, shape: &str, statement: &'a Formula) -> Result<Accepted<'a>, String> {
        let refused = || format!("{rule} reads `{shape}`, and this line states `{statement}`");
        let Formula::Some(bind) = statement else {
            return Err(refused());
        };
        let bound = guarded(rule, &bind.var, &bind.set).map_err(|_| refused())?;
        let Formula::And(read, condition) = bind.body.as_ref() else {
            return Err(refused());
        };
        let Formula::Atom(Atom::Eq(left, right)) = read.as_ref() else {
            return Err(refused());
        };
        let Term::Nth(list, index) = left else {
            return Err(refused());
        };
        if index.as_ref() != &Term::Var(bind.var.clone()) {
            return Err(refused());
        }
        Ok(Accepted {
            list,
            bound,
            element: right,
            condition,
        })
    }
}

/// `some j in Range(length(xs)): nth(xs, j) = t && F(t)` yields
/// `some k in Range(length(filter(xs, y, F))): nth(filter(xs, y, F), k) = t`: the entry a sequence
/// reads at an index its formula accepts is an entry of the filter.
pub fn filter_in(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "some k in Range(length(filter(xs, y, F))): nth(filter(xs, y, F), k) = t";
    let conclusion = Read::of(Rule::FilterIn, shape, statement)?;
    let filtered = Filtered::of(conclusion.list).ok_or_else(|| {
        format!(
            "filter_in concludes `{shape}`, and this line reads `{}`",
            conclusion.list
        )
    })?;
    counts(facts, &conclusion.bound, conclusion.list)?;
    let premise = facts.reference(0)?.clone();
    let accepted = Accepted::of(
        Rule::FilterIn,
        "some j in Range(length(xs)): nth(xs, j) = t && F(t)",
        &premise,
    )
    .map_err(|_| {
        format!("filter_in reads `some j in Range(length(xs)): nth(xs, j) = t && F(t)`, and this line cites `{premise}`")
    })?;
    same_term(
        facts,
        accepted.list,
        filtered.sequence,
        "the sequence the filter reads",
    )?;
    counts(facts, &accepted.bound, accepted.list)?;
    same_term(
        facts,
        accepted.element,
        conclusion.element,
        "the entry the sequence reads at that index",
    )?;
    same(
        facts,
        &filtered.accepts(accepted.element),
        accepted.condition,
        "the formula the filter keeps the entry by",
    )
}

/// `some k in Range(length(filter(xs, y, F))): nth(filter(xs, y, F), k) = t` yields
/// `some j in Range(length(xs)): nth(xs, j) = t && F(t)`: an entry of the filter is an entry the
/// sequence reads at an index its formula accepts.
pub fn filter_out(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let shape = "some j in Range(length(xs)): nth(xs, j) = t && F(t)";
    let conclusion = Accepted::of(Rule::FilterOut, shape, statement)?;
    let premise = facts.reference(0)?.clone();
    let read = Read::of(
        Rule::FilterOut,
        "some k in Range(length(filter(xs, y, F))): nth(filter(xs, y, F), k) = t",
        &premise,
    )
    .map_err(|_| {
        format!("filter_out reads `some k in Range(length(filter(xs, y, F))): nth(filter(xs, y, F), k) = t`, and this line cites `{premise}`")
    })?;
    let filtered = Filtered::of(read.list).ok_or_else(|| {
        format!(
            "filter_out reads `filter(xs, y, F)`, and this line reads `{}`",
            read.list
        )
    })?;
    same_term(
        facts,
        filtered.sequence,
        conclusion.list,
        "the sequence the filter reads",
    )?;
    counts(facts, &read.bound, read.list)?;
    counts(facts, &conclusion.bound, conclusion.list)?;
    same_term(
        facts,
        read.element,
        conclusion.element,
        "the entry the filter reads at that index",
    )?;
    same(
        facts,
        &filtered.accepts(conclusion.element),
        conclusion.condition,
        "the formula the filter keeps the entry by",
    )
}

/// A sequence that reads no entry twice, stated at the range a statement writes.
fn distinct(term: &Term, set: &Term) -> Formula {
    let mut fresh = Fresh::default();
    let outer = fresh.next("k");
    let inner = fresh.next("j");
    let nested = Formula::All(Bind {
        var: inner.clone(),
        set: set.clone(),
        body: Formula::Imply(
            Formula::Atom(Atom::Eq(
                Term::Nth(term.clone().boxed(), Term::Var(outer.clone()).boxed()),
                Term::Nth(term.clone().boxed(), Term::Var(inner.clone()).boxed()),
            ))
            .boxed(),
            Formula::Atom(Atom::Eq(Term::Var(outer.clone()), Term::Var(inner))).boxed(),
        )
        .boxed(),
    });
    Formula::All(Bind {
        var: outer,
        set: set.clone(),
        body: nested.boxed(),
    })
}

/// The sequence a distinctness statement reads, and the range it reads it at.
struct Twice<'a> {
    sequence: &'a Term,
    variable: &'a Name,
    set: &'a Term,
}

impl<'a> Twice<'a> {
    /// The shape, read off one statement.
    fn of(rule: Rule, statement: &'a Formula) -> Result<Twice<'a>, String> {
        let shape = "all k in Range(length(xs)): all j in Range(length(xs)): \
                     nth(xs, k) = nth(xs, j) => k = j";
        let refused = || format!("{rule} reads `{shape}`, and this line states `{statement}`");
        let Formula::All(outer) = statement else {
            return Err(refused());
        };
        let Formula::All(inner) = outer.body.as_ref() else {
            return Err(refused());
        };
        let Formula::Imply(left, right) = inner.body.as_ref() else {
            return Err(refused());
        };
        let Formula::Atom(Atom::Eq(read, _)) = left.as_ref() else {
            return Err(refused());
        };
        let Term::Nth(sequence, index) = read else {
            return Err(refused());
        };
        if index.as_ref() != &Term::Var(outer.var.clone()) {
            return Err(refused());
        }
        let Formula::Atom(Atom::Eq(step, _)) = right.as_ref() else {
            return Err(refused());
        };
        if *step != Term::Var(outer.var.clone()) {
            return Err(refused());
        }
        Ok(Twice {
            sequence,
            variable: &outer.var,
            set: &outer.set,
        })
    }
}

/// `all k in Range(length(xs)): all j in Range(length(xs)): nth(xs, k) = nth(xs, j) => k = j` yields
/// the same at `filter(xs, y, F)`: a subsequence reads no entry twice either.
pub fn filter_distinct(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let stated = Twice::of(Rule::FilterDistinct, statement)?;
    let filtered = Filtered::of(stated.sequence).ok_or_else(|| {
        format!(
            "filter_distinct concludes a distinctness of `filter(xs, y, F)`, and this line reads \
             `{}`",
            stated.sequence
        )
    })?;
    let premise = facts.reference(0)?.clone();
    let held = Twice::of(Rule::FilterDistinct, &premise).map_err(|_| {
        format!(
            "filter_distinct reads a distinctness of the sequence the filter reads, and this line \
             cites `{premise}`"
        )
    })?;
    same_term(
        facts,
        filtered.sequence,
        held.sequence,
        "the sequence the filter reads",
    )?;
    let stated_bound = guarded(Rule::FilterDistinct, stated.variable, stated.set)?;
    counts(facts, &stated_bound, stated.sequence)?;
    let held_bound = guarded(Rule::FilterDistinct, held.variable, held.set)?;
    counts(facts, &held_bound, held.sequence)?;
    same(
        facts,
        &distinct(held.sequence, held.set),
        &premise,
        "the sequence reads no entry twice",
    )?;
    same(
        facts,
        &distinct(stated.sequence, stated.set),
        statement,
        "the filter reads no entry twice",
    )
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Bind, FBind, Formula, Rule, Term};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sort, Sorts};

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// Two sequences of sets, the entry they read, and the formula an entry is kept by.
    fn scope() -> Scope {
        let mut scope = Scope::default();
        scope.bind(
            "xs".to_owned(),
            Sort::Seq(Box::new(Sort::Set(Box::new(Sort::Int)))),
        );
        scope.bind(
            "ys".to_owned(),
            Sort::Seq(Box::new(Sort::Set(Box::new(Sort::Int)))),
        );
        scope.bind("t".to_owned(), Sort::Set(Box::new(Sort::Int)));
        scope.bind("n".to_owned(), Sort::Int);
        scope.bind("y".to_owned(), Sort::Set(Box::new(Sort::Int)));
        scope.bind(
            "s".to_owned(),
            Sort::Set(Box::new(Sort::Set(Box::new(Sort::Int)))),
        );
        scope
    }

    fn filtered(sequence: Term) -> Term {
        Term::Filter(
            sequence.boxed(),
            Box::new(FBind {
                var: "y".to_owned(),
                body: Formula::Atom(Atom::In(var("y"), var("s"))).boxed(),
            }),
        )
    }

    /// `{k in Z: (0 < k || 0 = k) && k < bound}`: the range the stream rule reads.
    fn range(bound: Term) -> Term {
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
        }))
    }

    /// `some k in Range(length(list)): nth(list, k) = t`.
    fn reads(list: Term) -> Formula {
        Formula::Some(Bind {
            var: "k".to_owned(),
            set: range(Term::Length(list.clone().boxed())),
            body: Formula::Atom(Atom::Eq(
                Term::Nth(list.boxed(), var("k").boxed()),
                var("t"),
            ))
            .boxed(),
        })
    }

    /// `some j in Range(length(list)): nth(list, j) = t && y in t`.
    fn accepts(list: Term) -> Formula {
        Formula::Some(Bind {
            var: "j".to_owned(),
            set: range(Term::Length(list.clone().boxed())),
            body: Formula::And(
                Formula::Atom(Atom::Eq(
                    Term::Nth(list.boxed(), var("j").boxed()),
                    var("t"),
                ))
                .boxed(),
                Formula::Atom(Atom::In(var("t"), var("s"))).boxed(),
            )
            .boxed(),
        })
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

    /// An entry the sequence reads and the formula keeps is an entry of the filter, and no other
    /// entry is.
    #[test]
    fn the_filter_keeps_exactly_the_entries_the_formula_accepts() {
        let first = proves(
            Rule::FilterIn,
            &[accepts(var("xs"))],
            &reads(filtered(var("xs"))),
        );
        assert!(
            first.is_ok(),
            "an accepted entry of the sequence is an entry of the filter: {first:?}"
        );
        let second = proves(
            Rule::FilterOut,
            &[reads(filtered(var("xs")))],
            &accepts(var("xs")),
        );
        assert!(
            second.is_ok(),
            "an entry of the filter is an accepted entry of the sequence: {second:?}"
        );
        assert!(
            proves(
                Rule::FilterIn,
                &[accepts(var("ys"))],
                &reads(filtered(var("xs")))
            )
            .is_err(),
            "a filter of `xs` keeps no entry another sequence reads"
        );
        assert!(
            proves(
                Rule::FilterIn,
                &[accepts(var("xs"))],
                &reads(filtered(var("ys")))
            )
            .is_err(),
            "the sequence the premise reads is the filter's own"
        );
        assert!(
            proves(Rule::FilterIn, &[], &reads(filtered(var("xs")))).is_err(),
            "the law reads a premise, and a line that cites none keeps every entry"
        );
        assert!(
            proves(
                Rule::FilterOut,
                &[reads(filtered(var("xs")))],
                &reads(var("xs"))
            )
            .is_err(),
            "an entry of the filter is an entry the formula accepts, not every entry"
        );
    }

    /// A distinctness of the sequence is a distinctness of its filter, and a distinctness of another
    /// sequence says nothing about it.
    #[test]
    fn the_filter_reads_no_entry_twice() {
        let premise = distinct_of(var("xs"));
        let kept = proves(
            Rule::FilterDistinct,
            std::slice::from_ref(&premise),
            &distinct_of(filtered(var("xs"))),
        );
        assert!(
            kept.is_ok(),
            "a subsequence of a sequence without repeats has none: {kept:?}"
        );
        assert!(
            proves(
                Rule::FilterDistinct,
                std::slice::from_ref(&premise),
                &distinct_of(filtered(var("ys")))
            )
            .is_err(),
            "the filter's sequence is the one the premise counts"
        );
    }

    /// `all k in Range(length(list)): all j in Range(length(list)): nth(list, k) = nth(list, j) =>
    /// k = j`, the distinctness the second law reads.
    fn distinct_of(list: Term) -> Formula {
        Formula::All(Bind {
            var: "k".to_owned(),
            set: range(Term::Length(list.clone().boxed())),
            body: Formula::All(Bind {
                var: "j".to_owned(),
                set: range(Term::Length(list.clone().boxed())),
                body: Formula::Imply(
                    Formula::Atom(Atom::Eq(
                        Term::Nth(list.clone().boxed(), var("k").boxed()),
                        Term::Nth(list.boxed(), var("j").boxed()),
                    ))
                    .boxed(),
                    Formula::Atom(Atom::Eq(var("k"), var("j"))).boxed(),
                )
                .boxed(),
            })
            .boxed(),
        })
    }
}
