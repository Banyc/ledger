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
    if splits(goal, at, cited) {
        return coordinates("rat_arith", goal, cited);
    }
    let mut lines = rewrites(cited);
    lines.extend(goal_rewrite(goal));
    lines.push("linarith".to_owned());
    Ok(lines)
}

/// Whether the goal is the one two coordinates are split from: a goal at `ℂ`, or a `false` goal, which
/// has no sort of its own and takes the split when a cited fact compares at `ℂ`.
fn splits(goal: &Formula, at: Option<Sort>, cited: &[Cited]) -> bool {
    match goal {
        Formula::Atom(Atom::Falsum) => cited.iter().any(Cited::complex),
        _ => matches!(at, Some(Sort::Complex)),
    }
}

/// `ring`: `ring` proves a polynomial identity, and `nlinarith` a polynomial constraint; a goal at
/// `ℂ` takes the two coordinates `rat_arith` splits it into. An identity is the goal an equality states
/// with no cited fact, and `ring` reads `↑(a + b)` and `↑a + ↑b` as atoms, so the casts are pushed first.
pub(super) fn ring(
    goal: &Formula,
    at: Option<Sort>,
    cited: &[Cited],
) -> Result<Vec<String>, String> {
    if cited.is_empty() && matches!(goal, Formula::Atom(Atom::Eq(..))) {
        return Ok(vec![normalise_goal(), "ring".to_owned()]);
    }
    if splits(goal, at, cited) {
        return coordinates("ring", goal, cited);
    }
    Ok(constraint(goal, cited))
}

/// The elaboration's casts and the ledger's `0/1`, pushed to the literal `0` and the multiplication
/// the derivation splits. An explicit list and not `simp`, which rewrites `a * b = 0` into a
/// disjunction `mul_eq_zero.mp` cannot read and decides a literal goal the step below has to close.
const NORMALISATION: &str = "zero_div, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_zero, \
     Int.cast_one, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_zero, \
     Rat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one";

/// One fact, written the way the product law and a sign lemma read it.
fn normalise(name: &str) -> String {
    format!("try simp only [{NORMALISATION}] at {name}")
}

/// The goal, normalised as a fact is.
fn normalise_goal() -> String {
    format!("try simp only [{NORMALISATION}]")
}

/// `nlinarith`: the two shapes `kernel::nlinarith` reads, each written as the term Lean checks; a
/// shape it did not read is the bare tactic. `kernel::nlinarith::gate` gates this writer too.
pub(super) fn nlinarith(
    goal: &Formula,
    at: Option<Sort>,
    cited: &[Cited],
) -> Result<Vec<String>, String> {
    let premises: Vec<Formula> = cited.iter().map(|fact| fact.formula.clone()).collect();
    let compared: Option<Vec<Sort>> = cited
        .iter()
        .map(|fact| fact.at.clone())
        .chain(std::iter::once(at))
        .collect();
    let step = kernel::nlinarith::read(&premises, goal);
    match (&step, &compared) {
        (Ok(step), Some(compared)) => kernel::nlinarith::gate(step, compared)?,
        // A shape the fragment did not read has no certificate of this writer's: gate the sort only.
        (Err(_), Some(compared)) => kernel::nlinarith::one_sort(compared)?,
        (_, None) => {}
    }
    Ok(match step {
        Ok(kernel::nlinarith::Step::ZeroProduct {
            nonzero,
            product,
            side,
        }) => zero_product(goal, cited, nonzero, product, side),
        Ok(kernel::nlinarith::Step::Sign(signed)) => sign(goal, cited, &signed),
        Err(_) => constraint(goal, cited),
    })
}

/// The sign step's certificate: every premise the derivation states restated at Lean's literal zero,
/// and the derivation itself, which multiplies once per factor it splits. `0/1` is the ledger's zero
/// and Lean's `mul_pos` and `mul_neg` read `0`, so a fact is normalised before it is used.
fn sign(goal: &Formula, cited: &[Cited], signed: &kernel::nlinarith::Signed) -> Vec<String> {
    let mut lines = Vec::new();
    for premise in stated(signed) {
        let name = &cited[premise].name;
        let oriented = match mirrored(&cited[premise].formula) {
            true => format!("{name}.symm"),
            false => name.clone(),
        };
        lines.push(format!("have {name}' := {oriented}"));
        lines.push(normalise(&format!("{name}'")));
    }
    lines.push(normalise_goal());
    let proof = derivation(cited, signed);
    lines.push(match mirrored(goal) {
        true => format!("exact ({proof}).symm"),
        false => format!("exact {proof}"),
    });
    lines
}

/// The premises a derivation reads, in the order it first states one, each named once: a factor
/// stated twice is one `have`.
fn stated(signed: &kernel::nlinarith::Signed) -> Vec<usize> {
    fn walk(signed: &kernel::nlinarith::Signed, found: &mut Vec<usize>) {
        match signed {
            kernel::nlinarith::Signed::Literal(_) => {}
            kernel::nlinarith::Signed::Stated { premise, .. } => {
                if !found.contains(premise) {
                    found.push(*premise);
                }
            }
            kernel::nlinarith::Signed::Product { left, right, .. } => {
                walk(left, found);
                walk(right, found);
            }
        }
    }
    let mut found = Vec::new();
    walk(signed, &mut found);
    found
}

/// One node of a sign derivation: a literal's own sign, the premise that states one, or the two
/// factors' proofs combined by the sign lemma multiplication names.
fn derivation(cited: &[Cited], signed: &kernel::nlinarith::Signed) -> String {
    use kernel::nlinarith::{Sign, Signed};
    match signed {
        Signed::Literal(_) => "by norm_num".to_owned(),
        Signed::Stated { premise, .. } => format!("{}'", cited[*premise].name),
        Signed::Product { left, right, .. } => {
            let left_proof = derivation(cited, left);
            let right_proof = derivation(cited, right);
            match (left.sign(), right.sign()) {
                (Sign::Zero, _) => format!("mul_eq_zero.mpr (Or.inl ({left_proof}))"),
                (_, Sign::Zero) => format!("mul_eq_zero.mpr (Or.inr ({right_proof}))"),
                (Sign::Positive, Sign::Positive) => {
                    format!("mul_pos ({left_proof}) ({right_proof})")
                }
                (Sign::Negative, Sign::Negative) => {
                    format!("mul_pos_of_neg_of_neg ({left_proof}) ({right_proof})")
                }
                (Sign::Positive, Sign::Negative) => {
                    format!("mul_neg_of_pos_of_neg ({left_proof}) ({right_proof})")
                }
                (Sign::Negative, Sign::Positive) => {
                    format!("mul_neg_of_neg_of_pos ({left_proof}) ({right_proof})")
                }
            }
        }
    }
}

/// The product law at the premise's own product, one disjunct killed by the premise that states the
/// factor not zero. Each fact is restated as a `have` at Lean's normal form, so `mul_eq_zero.mp` reads
/// a product whose factors are fixed, and each fact's direction is read off its own formula.
fn zero_product(
    goal: &Formula,
    cited: &[Cited],
    nonzero: usize,
    product: usize,
    side: kernel::nlinarith::Side,
) -> Vec<String> {
    let product_fact = &cited[product].name;
    let nonzero_fact = &cited[nonzero].name;
    let product_read = match mirrored(&cited[product].formula) {
        true => format!("{product_fact}.symm"),
        false => product_fact.clone(),
    };
    let nonzero_read = match mirrored(&cited[nonzero].formula) {
        true => format!("fun h => {nonzero_fact} (Eq.symm h)"),
        false => nonzero_fact.clone(),
    };
    let mut lines = vec![format!("have hmul := {product_read}")];
    lines.push(normalise("hmul"));
    lines.push(format!("have hne := {nonzero_read}"));
    lines.push(normalise("hne"));
    lines.push(normalise_goal());
    let resolve = match side {
        kernel::nlinarith::Side::Left => "resolve_right",
        kernel::nlinarith::Side::Right => "resolve_left",
    };
    let resolved = format!("(mul_eq_zero.mp hmul).{resolve} hne");
    lines.push(match mirrored(goal) {
        true => format!("exact ({resolved}).symm"),
        false => format!("exact {resolved}"),
    });
    lines
}

/// Whether a formula the kernel read as `t = 0` writes the zero on the left, which Lean's product law
/// states the other way round: `0 = t` is `t = 0` read backwards, and `!(0 = t)` is not `!(t = 0)`.
fn mirrored(formula: &Formula) -> bool {
    let eq = match formula {
        Formula::Atom(Atom::Eq(left, right)) => Some((left, right)),
        Formula::Not(inner) => match inner.as_ref() {
            Formula::Atom(Atom::Eq(left, right)) => Some((left, right)),
            _ => None,
        },
        _ => None,
    };
    match eq {
        Some((left, right)) => {
            kernel::nlinarith::is_zero(left) && !kernel::nlinarith::is_zero(right)
        }
        None => false,
    }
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

/// A step over `ℂ`: each cited equality whose comparison is at `ℂ` splits into its two coordinates,
/// and each coordinate of the goal is one `linarith`, which closes on the coordinate the premises
/// contradict when the goal is `false`. `rule` names the caller a refusal answers to.
fn coordinates(rule: &str, goal: &Formula, cited: &[Cited]) -> Result<Vec<String>, String> {
    let mut lines = Vec::new();
    let mut names = Vec::new();
    for fact in cited.iter().filter(|fact| fact.complex()) {
        if !matches!(&fact.formula, Formula::Atom(Atom::Eq(..))) {
            return Err(format!(
                "{rule} over ℂ reads a complex equality, and `{}` is not one",
                fact.formula
            ));
        }
        lines.push(format!(
            "obtain ⟨{name}re, {name}im⟩ := Complex.ext_iff.mp {name}",
            name = fact.name
        ));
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
                "{rule} over ℂ reads a complex equality or `false`, and `{other}` is neither"
            ));
        }
    }
    Ok(lines)
}

/// The cited facts whose shape is not the `≤` `linarith` and `nlinarith` read, restated as one.
fn rewrites(cited: &[Cited]) -> Vec<String> {
    cited
        .iter()
        .filter_map(|fact| Reading::of(&fact.formula).fact(&fact.formula, &fact.name))
        .collect()
}

/// The rewrite that turns the goal into the `≤` the tactic reads.
fn goal_rewrite(goal: &Formula) -> Option<String> {
    Reading::of(goal).goal(goal)
}

/// The cut a formula's negations hold: whether the strict half stands on the left of the `||`, and
/// whether the equality writes the cut's two terms the other way round.
fn cut(formula: &Formula) -> Option<(bool, bool)> {
    let Formula::Or(left, right) = beneath(formula) else {
        return None;
    };
    match (left.as_ref(), right.as_ref()) {
        (Formula::Atom(Atom::Lt(less, more)), Formula::Atom(Atom::Eq(from, to))) => {
            Some((true, from == more && to == less))
        }
        (Formula::Atom(Atom::Eq(from, to)), Formula::Atom(Atom::Lt(less, more))) => {
            Some((false, from == more && to == less))
        }
        _ => None,
    }
}

/// The formula a negation holds, with the negations peeled off.
fn beneath(formula: &Formula) -> &Formula {
    match formula {
        Formula::Not(inner) => beneath(inner),
        other => other,
    }
}

/// The comparison shapes the kernel writes, read as the `≤` `linarith` and `nlinarith` need: the two
/// disjunctive cuts, `!(a < b)` as `b ≤ a`, `!(a ≤ b)` as `b < a`, and a doubled negation as the
/// statement it doubles.
enum Reading {
    Comparison,
    LessOrEqual,
    EqualOrLess,
    NotLess,
    NotAtMost,
    NotNotLess,
    NotNotAtMost,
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
                Formula::Or(..) => Reading::NotAtMost,
                Formula::Not(deep) => match deep.as_ref() {
                    Formula::Atom(Atom::Lt(..)) => Reading::NotNotLess,
                    Formula::Or(..) => Reading::NotNotAtMost,
                    _ => Reading::Other,
                },
                _ => Reading::Other,
            },
            _ => Reading::Other,
        }
    }

    /// The `≤` a cited fact is restated as, when its shape is not a comparison.
    fn fact(&self, formula: &Formula, name: &str) -> Option<String> {
        match self {
            Reading::LessOrEqual => Some(format!("have {name}' := le_iff_lt_or_eq.mpr {name}")),
            Reading::EqualOrLess => Some(format!("have {name}' := le_iff_eq_or_lt.mpr {name}")),
            Reading::NotLess => Some(format!("have {name}' := not_lt.mp {name}")),
            Reading::NotAtMost => {
                let (cut_first, mirrored) = cut(formula)?;
                let (strict, equality) = match cut_first {
                    true => (1, 2),
                    false => (2, 1),
                };
                let apart = match mirrored {
                    true => format!("(not_or.mp {name}).{equality}"),
                    false => format!("Ne.symm (not_or.mp {name}).{equality}"),
                };
                Some(format!(
                    "have {name}' := lt_of_le_of_ne (not_lt.mp (not_or.mp {name}).{strict}) ({apart})"
                ))
            }
            Reading::NotNotLess => Some(format!("have {name}' := not_not.mp {name}")),
            Reading::NotNotAtMost => {
                let (cut_first, mirrored) = cut(formula)?;
                let equal = match mirrored {
                    true => "fun equal => le_of_eq equal.symm",
                    false => "le_of_eq",
                };
                let (first, second) = match cut_first {
                    true => ("le_of_lt", equal),
                    false => (equal, "le_of_lt"),
                };
                Some(format!(
                    "have {name}' := Or.elim (not_not.mp {name}) {first} {second}"
                ))
            }
            Reading::Comparison | Reading::Other => None,
        }
    }

    /// The rewrite that turns the goal into the `≤` the tactic reads.
    fn goal(&self, formula: &Formula) -> Option<String> {
        let chain: String = match self {
            Reading::LessOrEqual => "rw [← le_iff_lt_or_eq]".to_owned(),
            Reading::EqualOrLess => "rw [← le_iff_eq_or_lt]".to_owned(),
            Reading::NotLess => "rw [not_lt]".to_owned(),
            Reading::NotAtMost | Reading::NotNotAtMost => {
                let (cut_first, mirrored) = cut(formula)?;
                let cut = match cut_first {
                    true => "← le_iff_lt_or_eq",
                    false => "← le_iff_eq_or_lt",
                };
                let bridge = match (self, mirrored) {
                    (Reading::NotAtMost, false) => format!("{cut}, not_le"),
                    (Reading::NotAtMost, true) => format!("eq_comm, {cut}, not_le"),
                    (Reading::NotNotAtMost, false) => format!("not_not, {cut}"),
                    (Reading::NotNotAtMost, true) => format!("not_not, eq_comm, {cut}"),
                    _ => return None,
                };
                format!("rw [{bridge}]")
            }
            Reading::NotNotLess => "rw [not_not]".to_owned(),
            Reading::Comparison | Reading::Other => return None,
        };
        Some(chain)
    }
}
