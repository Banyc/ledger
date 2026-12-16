//! The `nth` shape shared by the filter and `of_fn` laws: an equation `nth(list, index) = right`
//! and the range premise that bounds its index.

use ast::{Atom, Formula, Rule, SortName, Term};

use crate::subst::{Fresh, substitute};

/// The refusal that names the equation a rule reads.
fn equation(rule: Rule, shape: &str, statement: &Formula) -> String {
    format!("{rule} concludes `{shape}`, and this line concludes `{statement}`")
}

/// The equation a law concludes, `nth(list, index) = right`, as the elaboration wrote it. Every shape
/// the law does not state is refused here, so what the rule accepts is exactly what it concludes.
pub(super) struct Concluded<'a> {
    pub(super) list: &'a Term,
    pub(super) index: &'a Term,
    pub(super) right: &'a Term,
}

/// The list and index of a `nth` reading, whether the step writes the keyword form or the
/// definition's application `Nth(list, index, default)` the elaboration made of it.
pub(super) fn parts(term: &Term) -> Option<(&Term, &Term)> {
    match term {
        Term::Nth(list, index) => Some((list, index)),
        Term::Call(name, args) if name == "Nth" && args.len() == 3 => Some((&args[0], &args[1])),
        _ => None,
    }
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
        let Some((list, index)) = parts(left) else {
            return Err(refused());
        };
        Ok(Concluded { list, index, right })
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
