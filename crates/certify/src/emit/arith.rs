//! The arithmetic rules: `omega` over the integers, `linarith` over `ℚ` and over the two coordinates
//! of `ℂ`, `ring` for an identity and `nlinarith` for a polynomial constraint, and the `Nat.find`
//! witness `well_ordering` needs.

use ast::{Atom, Formula};
use kernel::sort::Sort;

/// A cited fact: the name it is emitted under, what it states, and the sort its comparison was
/// embedded at. `ℂ` is not ordered, so a step over it is read one coordinate at a time.
pub(super) struct Cited {
    pub(super) name: String,
    pub(super) formula: Formula,
    pub(super) at: Option<Sort>,
}

impl Cited {
    fn complex(&self) -> bool {
        matches!(self.at, Some(Sort::Complex))
    }
}

/// `arith` decides one integer, and `omega` is Lean's decision procedure for the integers.
pub(super) fn arith() -> Vec<String> {
    vec!["omega".to_owned()]
}

/// `rat_arith`: `linarith` over `ℚ`, and over `ℂ` the two coordinates `Complex.ext` splits it into.
pub(super) fn rat_arith(
    goal: &Formula,
    at: Option<Sort>,
    cited: &[Cited],
) -> Result<Vec<String>, String> {
    if matches!(at, Some(Sort::Complex)) || cited.iter().any(Cited::complex) {
        return coordinates(goal, cited);
    }
    let mut lines = rewrites(cited);
    lines.extend(goal_rewrite(goal));
    lines.push("linarith".to_owned());
    Ok(lines)
}

/// `ring`: `ring` proves a polynomial identity, and `nlinarith` a polynomial constraint. An identity
/// is the goal an equality states with no cited fact to feed it; every step that reads one is a
/// constraint, and `nlinarith` decides it from the facts `linarith` can read.
pub(super) fn ring(goal: &Formula, cited: &[Cited]) -> Vec<String> {
    if cited.is_empty() && matches!(goal, Formula::Atom(Atom::Eq(..))) {
        return vec!["ring".to_owned()];
    }
    constraint(goal, cited)
}

/// `nlinarith`: the two shapes `kernel::nlinarith` reads, each written as the tactic Lean checks; a
/// shape it did not read is the bare tactic, so the release gate decides it. `simpa` matches the
/// ledger's literal zero to the product law's: `0/1` is a division.
pub(super) fn nlinarith(goal: &Formula, cited: &[Cited]) -> Vec<String> {
    let premises: Vec<Formula> = cited.iter().map(|fact| fact.formula.clone()).collect();
    if let Ok(kernel::nlinarith::Step::ZeroProduct {
        nonzero,
        product,
        side,
    }) = kernel::nlinarith::read(&premises, goal)
    {
        let resolve = match side {
            kernel::nlinarith::Side::Left => "resolve_right",
            kernel::nlinarith::Side::Right => "resolve_left",
        };
        return vec![format!(
            "simpa using (mul_eq_zero.mp (by simpa using {})).{resolve} (by simpa using {})",
            cited[product].name, cited[nonzero].name
        )];
    }
    constraint(goal, cited)
}

/// The `nlinarith` a polynomial constraint writes: the cited facts restated as the `≤` the tactic
/// reads, the goal's own restatement, and the tactic. Both a `ring` step's constraint and the
/// `nlinarith` primitive's sign shape are this text.
fn constraint(goal: &Formula, cited: &[Cited]) -> Vec<String> {
    let mut lines = rewrites(cited);
    lines.extend(goal_rewrite(goal));
    lines.push("nlinarith".to_owned());
    lines
}

/// `well_ordering`: the least element of a set of integers that the bound puts at or above zero.
/// `Nat.find` needs the predicate over `ℕ` to be decidable, an inhabitant, and `Nat.find_min'` for
/// the minimality the conclusion's comparison is read off. `ℕ` is no ledger sort; `int` is `Int`'s row.
pub(super) fn well_ordering(
    set: &str,
    element: &str,
    membership: &str,
    bound: &str,
) -> Vec<String> {
    let int = Sort::Int.row().expect("a named sort is one row").lean;
    let found = format!("((Nat.find hex : ℕ) : {int})");
    vec![
        "classical".to_owned(),
        format!("letI : DecidablePred (fun n : ℕ => ((n : {int}) ∈ {set})) := Classical.decPred _"),
        format!(
            "have h0 : (0 : {int}) ≤ {element} := le_iff_lt_or_eq.mpr ({bound} {element} {membership})"
        ),
        format!("have h1' : ((({element}).toNat : ℕ) : {int}) = {element} := by omega"),
        format!(
            "have hex : ∃ n : ℕ, ((n : {int}) ∈ {set}) := \
             ⟨({element}).toNat, by rw [h1']; exact {membership}⟩"
        ),
        format!("refine ⟨{found}, Nat.find_spec hex, ?_⟩"),
        "intro n hn".to_owned(),
        format!("have h2' : (0 : {int}) ≤ n := le_iff_lt_or_eq.mpr ({bound} n hn)"),
        format!("have h3' : ((n.toNat : ℕ) : {int}) = n := by omega"),
        "have hle : Nat.find hex ≤ n.toNat := Nat.find_min' hex (by rw [h3']; exact hn)".to_owned(),
        format!("have h4' : {found} ≤ n := by omega"),
        "omega".to_owned(),
    ]
}

/// The coordinate lemma of every constructor the translation emits: a coordinate of a product, of a
/// numeral, of `i` or of a negation is not linear until it is rewritten, and an unsplit premise is
/// an atom of type `ℂ` that `linarith` cannot read.
const COORDINATES: &str = "Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, \
     Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, \
     Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, Complex.intCast_re, \
     Complex.intCast_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, \
     Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im";

/// A step over `ℂ`: each cited equality splits into its two coordinates, and each coordinate of the
/// goal is one `linarith`, which closes on the coordinate the premises contradict when the goal is
/// `false`.
fn coordinates(goal: &Formula, cited: &[Cited]) -> Result<Vec<String>, String> {
    let mut lines = Vec::new();
    for fact in cited {
        if !matches!(&fact.formula, Formula::Atom(Atom::Eq(..))) {
            return Err(format!(
                "rat_arith over ℂ reads a complex equality, and `{}` is not one",
                fact.formula
            ));
        }
        lines.push(format!(
            "obtain ⟨{name}re, {name}im⟩ := Complex.ext_iff.mp {name}",
            name = fact.name
        ));
    }
    let mut names = Vec::new();
    for fact in cited {
        names.push(format!("{}re", fact.name));
        names.push(format!("{}im", fact.name));
    }
    names.push("⊢".to_owned());
    let close = format!(
        "simp only [{COORDINATES}] at {} <;> linarith",
        names.join(" ")
    );
    match goal {
        Formula::Atom(Atom::Falsum) => lines.push(close),
        Formula::Atom(Atom::Eq(..)) => {
            lines.push("apply Complex.ext".to_owned());
            for _ in 0..2 {
                lines.push("·".to_owned());
                lines.push(format!("  {close}"));
            }
        }
        other => {
            return Err(format!(
                "rat_arith over ℂ reads a complex equality or `false`, and `{other}` is neither"
            ));
        }
    }
    Ok(lines)
}

/// The cited facts whose shape is not the `≤` `linarith` and `nlinarith` read, restated as one.
fn rewrites(cited: &[Cited]) -> Vec<String> {
    cited
        .iter()
        .filter_map(|fact| Reading::of(&fact.formula).fact(&fact.name))
        .collect()
}

/// The rewrite that turns the goal into the `≤` the tactic reads.
fn goal_rewrite(goal: &Formula) -> Option<String> {
    Reading::of(goal).goal().map(ToOwned::to_owned)
}

/// The comparison shapes the kernel writes, read as the `≤` `linarith` and `nlinarith` need:
/// `a < b || a = b` and `a = b || a < b` are `a ≤ b`, `!(a < b)` is `b ≤ a`, and the relations and
/// `false` are read as they stand.
enum Reading {
    Comparison,
    LessOrEqual,
    EqualOrLess,
    NotLess,
    Other,
}

impl Reading {
    fn of(formula: &Formula) -> Reading {
        match formula {
            Formula::Atom(Atom::Eq(..) | Atom::Lt(..)) => Reading::Comparison,
            Formula::Or(left, right) => match (left.as_ref(), right.as_ref()) {
                (Formula::Atom(Atom::Lt(..)), Formula::Atom(Atom::Eq(..))) => Reading::LessOrEqual,
                (Formula::Atom(Atom::Eq(..)), Formula::Atom(Atom::Lt(..))) => Reading::EqualOrLess,
                _ => Reading::Other,
            },
            Formula::Not(inner) => match inner.as_ref() {
                Formula::Atom(Atom::Lt(..)) => Reading::NotLess,
                _ => Reading::Other,
            },
            _ => Reading::Other,
        }
    }

    /// The `≤` a cited fact is restated as, when its shape is not a comparison.
    fn fact(&self, name: &str) -> Option<String> {
        match self {
            Reading::LessOrEqual => Some(format!("have {name}' := le_iff_lt_or_eq.mpr {name}")),
            Reading::EqualOrLess => Some(format!("have {name}' := le_iff_eq_or_lt.mpr {name}")),
            Reading::NotLess => Some(format!("have {name}' := not_lt.mp {name}")),
            Reading::Comparison | Reading::Other => None,
        }
    }

    /// The rewrite that turns the goal into the `≤` the tactic reads.
    fn goal(&self) -> Option<&'static str> {
        match self {
            Reading::LessOrEqual => Some("rw [← le_iff_lt_or_eq]"),
            Reading::EqualOrLess => Some("rw [← le_iff_eq_or_lt]"),
            Reading::NotLess => Some("rw [not_lt]"),
            Reading::Comparison | Reading::Other => None,
        }
    }
}
