//! `nlinarith`, the one primitive no rule reads: not a solver but one step, a sign or a zero product,
//! that a single certificate states, so it reads a term and not the family's operator (`linear.rs`).
//! `certify` writes the certificate `gate` admits, so the two refuse the same shapes at the same sorts.

use ast::{Atom, Formula, Ratio, Term};

use crate::linear::Scalar;
use crate::rational::Rational;
use crate::sort::Sort;

/// The shape the fragment read: the two premises a zero-product step reads, or a sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// The two premises read, and the side the concluded factor stands on.
    ZeroProduct {
        nonzero: usize,
        product: usize,
        side: Side,
    },
    /// The signs the premises state, multiplied out over the concluded term: `mul_pos`'s shape.
    Sign(Signed),
}

/// The derivation behind a sign, which is the certificate `certify` writes for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Signed {
    Literal(Sign),
    /// The sign the premise at this index states.
    Stated {
        premise: usize,
        sign: Sign,
    },
    /// Two factors' signs multiplied.
    Product {
        left: Box<Signed>,
        right: Box<Signed>,
    },
}

impl Signed {
    /// The sign this derivation reaches, which is the sign the term has: a product multiplies its
    /// factors' signs, so no node states a sign the tree below it does not reach.
    pub fn sign(&self) -> Sign {
        match self {
            Signed::Literal(sign) | Signed::Stated { sign, .. } => *sign,
            Signed::Product { left, right } => left.sign().product(right.sign()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

/// The sign a term is stated or computed to have, which is what a product multiplies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    Negative,
    Zero,
    Positive,
}

impl Sign {
    /// The sign of a literal, which no premise has to state: a numeral is the number it denotes, read
    /// by the one scalar that reads a numeral.
    fn of_literal(term: &Term) -> Option<Sign> {
        Some(sign_of(&Rational::literal(term)?))
    }

    /// The sign of a product of two terms of these signs, which is what multiplication does to a
    /// sign in every ordered ring: a zero factor makes the product zero, and two negations cancel.
    fn product(self, other: Sign) -> Sign {
        match (self, other) {
            (Sign::Zero, _) | (_, Sign::Zero) => Sign::Zero,
            (Sign::Positive, Sign::Positive) | (Sign::Negative, Sign::Negative) => Sign::Positive,
            (Sign::Positive, Sign::Negative) | (Sign::Negative, Sign::Positive) => Sign::Negative,
        }
    }
}

/// Where a value stands against zero.
fn sign_of(value: &Rational) -> Sign {
    let zero = Rational::zero();
    match value.cmp(&zero) {
        std::cmp::Ordering::Less => Sign::Negative,
        std::cmp::Ordering::Equal => Sign::Zero,
        std::cmp::Ordering::Greater => Sign::Positive,
    }
}

/// What a premise states about one term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Premise {
    Zero,
    Positive,
    Negative,
    Nonzero,
}

impl Premise {
    /// The sign the premise states, for the three shapes that state one.
    fn sign(self) -> Option<Sign> {
        match self {
            Premise::Zero => Some(Sign::Zero),
            Premise::Positive => Some(Sign::Positive),
            Premise::Negative => Some(Sign::Negative),
            Premise::Nonzero => None,
        }
    }
}

/// The shapes a premise may have, spelled once, so a refusal names the whole list.
const PREMISES: &str = "`t = 0`, `0 < t`, `t < 0` or `!(t = 0)`";

/// The shapes a step may conclude, spelled once.
const CONCLUSIONS: &str = "`t = 0`, `0 < t` or `t < 0`";

/// The one sort a step compares at, or the refusal naming the two that differ. Lean's product law and
/// sign lemmas are stated per sort, so one certificate cannot span two: a step that compares at one
/// sort and concludes at another reads across a cast, which the tree below writes and Lean refuses.
pub fn one_sort(compared: &[Sort]) -> Result<(), String> {
    let Some((first, rest)) = compared.split_first() else {
        return Ok(());
    };
    match rest.iter().find(|sort| **sort != *first) {
        None => Ok(()),
        Some(other) => Err(format!(
            "nlinarith reads one sort, and the step compares at {first} and {other}"
        )),
    }
}

/// The gate `check` and the emitter share, so a step the first accepts is one the second certifies:
/// the one sort the certificate is stated at, and the shapes that sort can state. `one_sort` is the
/// first half, and the second is the order a sign reads and a zero product does not.
pub fn gate(step: &Step, compared: &[Sort]) -> Result<(), String> {
    one_sort(compared)?;
    match step {
        Step::ZeroProduct { .. } => Ok(()),
        Step::Sign(_) => ordered(compared),
    }
}

/// A sign is `<`'s fact — `mul_pos` and its three mirrors are stated at a linearly ordered ring — so
/// a number sort no row orders has no sign lemma to spend: `Complex` states no `<`, and refuses the
/// shape. The product law is no sign, so `gate`'s other arm never asks this.
fn ordered(compared: &[Sort]) -> Result<(), String> {
    match compared
        .iter()
        .find(|sort| sort.is_number() && !sort.is_ordered())
    {
        None => Ok(()),
        Some(sort) => Err(format!(
            "nlinarith reads a sign only where `<` orders the terms, and {sort} is not ordered"
        )),
    }
}

/// The step the premises justify, or the refusal naming what the fragment could not read.
pub fn read(premises: &[Formula], statement: &Formula) -> Result<Step, String> {
    let mut read = Vec::with_capacity(premises.len());
    for premise in premises {
        let shape = shape(premise)
            .ok_or_else(|| format!("nlinarith cannot read `{premise}`: a premise is {PREMISES}"))?;
        read.push(shape);
    }
    let (wanted, goal) = conclude(statement).ok_or_else(|| {
        format!("nlinarith cannot read `{statement}`: it concludes {CONCLUSIONS}")
    })?;
    if let Some(signed) = signed(goal, &read)
        && signed.sign() == wanted
    {
        return Ok(Step::Sign(signed));
    }
    if wanted == Sign::Zero
        && let Some(step) = zero_product(&read, goal)
    {
        return Ok(step);
    }
    Err(format!(
        "nlinarith cannot read `{statement}`: no sign of `{goal}` follows from the {} premise(s), \
         and no factor of a stated product equal to zero is stated not zero",
        read.len()
    ))
}

/// One premise, as the shape it states and the term it states it about.
fn shape(formula: &Formula) -> Option<(Premise, &Term)> {
    match formula {
        Formula::Atom(Atom::Eq(left, right)) => zero(left, right).map(|term| (Premise::Zero, term)),
        Formula::Atom(Atom::Lt(left, right)) => match (is_zero(left), is_zero(right)) {
            (true, false) => Some((Premise::Positive, right)),
            (false, true) => Some((Premise::Negative, left)),
            _ => None,
        },
        Formula::Not(inner) => match inner.as_ref() {
            Formula::Atom(Atom::Eq(left, right)) => {
                zero(left, right).map(|term| (Premise::Nonzero, term))
            }
            _ => None,
        },
        _ => None,
    }
}

/// One conclusion, as the sign it asserts and the term it asserts it about.
fn conclude(formula: &Formula) -> Option<(Sign, &Term)> {
    match formula {
        Formula::Atom(Atom::Eq(left, right)) => zero(left, right).map(|term| (Sign::Zero, term)),
        Formula::Atom(Atom::Lt(left, right)) => match (is_zero(left), is_zero(right)) {
            (true, false) => Some((Sign::Positive, right)),
            (false, true) => Some((Sign::Negative, left)),
            _ => None,
        },
        _ => None,
    }
}

/// The term an equation says is zero, when one side of it is the literal zero and the other is not.
fn zero<'a>(left: &'a Term, right: &'a Term) -> Option<&'a Term> {
    match (is_zero(left), is_zero(right)) {
        (false, true) => Some(left),
        (true, false) => Some(right),
        _ => None,
    }
}

/// The sign a term has and the derivation that reaches it: a product multiplies its factors' signs,
/// and every other term has a sign only when a premise states it. `certify` writes this tree, so the
/// shape the fragment reads and the proof Lean checks are one.
fn signed(term: &Term, read: &[(Premise, &Term)]) -> Option<Signed> {
    if let Some(literal) = Sign::of_literal(term) {
        return Some(Signed::Literal(literal));
    }
    let stated = read
        .iter()
        .enumerate()
        .find_map(|(premise, (shape, held))| {
            let sign = shape.sign()?;
            (*held == term).then_some((premise, sign))
        });
    if let Some((premise, sign)) = stated {
        return Some(Signed::Stated { premise, sign });
    }
    match term {
        Term::Mul(left, right) => {
            let left = signed(left, read)?;
            let right = signed(right, read)?;
            Some(Signed::Product {
                left: Box::new(left),
                right: Box::new(right),
            })
        }
        _ => None,
    }
}

/// The integral-domain step: a product equal to zero with one factor stated not zero concludes the
/// other, as `mul_eq_zero` does at every integral domain including `Complex`. One premise pair is
/// read, so the certificate is one line and not a search.
fn zero_product(read: &[(Premise, &Term)], goal: &Term) -> Option<Step> {
    for (product, (stated, term)) in read.iter().enumerate() {
        if *stated != Premise::Zero {
            continue;
        }
        let Term::Mul(left, right) = term else {
            continue;
        };
        for (nonzero, (other, factor)) in read.iter().enumerate() {
            if *other != Premise::Nonzero {
                continue;
            }
            let side = if *factor == &**left && goal == &**right {
                Side::Right
            } else if *factor == &**right && goal == &**left {
                Side::Left
            } else {
                continue;
            };
            return Some(Step::ZeroProduct {
                nonzero,
                product,
                side,
            });
        }
    }
    None
}

/// Whether a term is the zero, at any of the sorts the primitive reads: an embedded `Int` and a `Rat`
/// are the same number, and `Complex` writes it `0/1 i`, a zero factor before `i`, which is the zero
/// of every ring. A zero is no sign, so this asks no order.
pub fn is_zero(term: &Term) -> bool {
    match term {
        Term::Imag(ratio) => *ratio == Ratio::ZERO,
        _ => Rational::literal(term).is_some_and(|literal| literal == Rational::zero()),
    }
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Formula, Ratio, Term};

    use super::{Side, Sign, Signed, Step, gate, is_zero, one_sort, read};
    use crate::sort::Sort;

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn zero() -> Term {
        Term::Rat(Ratio::ZERO)
    }

    fn times(left: Term, right: Term) -> Term {
        Term::Mul(left.boxed(), right.boxed())
    }

    fn equals(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    fn less(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Lt(left, right))
    }

    #[test]
    fn a_factor_stated_not_zero_concludes_the_other() {
        let premises = [
            Formula::Not(equals(var("x"), zero()).boxed()),
            equals(times(var("x"), var("y")), zero()),
        ];
        assert_eq!(
            read(&premises, &equals(var("y"), zero())),
            Ok(Step::ZeroProduct {
                nonzero: 0,
                product: 1,
                side: Side::Right,
            })
        );
        // The factor stated not zero is the one premise, so it is not the one a product equal to
        // zero concludes.
        assert!(read(&premises, &equals(var("x"), zero())).is_err());
    }

    #[test]
    fn the_mirrored_step_concludes_the_left_factor() {
        let premises = [
            Formula::Not(equals(var("y"), zero()).boxed()),
            equals(times(var("x"), var("y")), zero()),
        ];
        assert_eq!(
            read(&premises, &equals(var("x"), zero())),
            Ok(Step::ZeroProduct {
                nonzero: 0,
                product: 1,
                side: Side::Left,
            })
        );
    }

    #[test]
    fn a_sign_multiplies_out_of_the_factors() {
        let premises = [less(zero(), var("x")), less(var("y"), zero())];
        let product = times(var("x"), var("y"));
        assert_eq!(
            read(&premises, &less(product.clone(), zero())),
            Ok(Step::Sign(Signed::Product {
                left: Box::new(Signed::Stated {
                    premise: 0,
                    sign: Sign::Positive,
                }),
                right: Box::new(Signed::Stated {
                    premise: 1,
                    sign: Sign::Negative,
                }),
            }))
        );
        assert!(read(&premises, &less(zero(), product)).is_err());
    }

    /// The derivation is a tree and the certificate is that tree: a product of three factors is
    /// read as a product of two, one factor a product of the other two, so a certificate written
    /// from it multiplies twice and not once.
    #[test]
    fn a_nested_product_multiplies_each_factor_in_turn() {
        let premises = [
            less(zero(), var("x")),
            less(zero(), var("y")),
            less(zero(), var("z")),
        ];
        let nested = times(var("x"), times(var("y"), var("z")));
        let positive = |premise| Signed::Stated {
            premise,
            sign: Sign::Positive,
        };
        assert_eq!(
            read(&premises, &less(zero(), nested)),
            Ok(Step::Sign(Signed::Product {
                left: Box::new(positive(0)),
                right: Box::new(Signed::Product {
                    left: Box::new(positive(1)),
                    right: Box::new(positive(2)),
                }),
            }))
        );
    }

    #[test]
    fn a_premise_outside_the_shapes_is_named() {
        let premises = [Formula::Not(
            Formula::Atom(Atom::Lt(var("x"), var("y"))).boxed(),
        )];
        let refusal =
            read(&premises, &less(var("x"), zero())).expect_err("a premise outside the shapes");
        assert!(
            refusal.starts_with("nlinarith cannot read `!(x < y)`"),
            "{refusal}"
        );
    }

    #[test]
    fn a_conclusion_outside_the_shapes_is_named() {
        let refusal = read(&[less(zero(), var("x"))], &equals(var("x"), var("y")))
            .expect_err("a conclusion outside the shapes");
        assert!(
            refusal.starts_with("nlinarith cannot read `x = y`"),
            "{refusal}"
        );
    }

    #[test]
    fn a_literal_carries_its_own_sign() {
        assert_eq!(
            read(&[], &less(zero(), Term::Rat(Ratio::ONE))),
            Ok(Step::Sign(Signed::Literal(Sign::Positive)))
        );
        assert_eq!(Sign::of_literal(&Term::Int(-1)), Some(Sign::Negative));
        assert_eq!(Sign::of_literal(&zero()), Some(Sign::Zero));
    }

    /// The product law and the sign lemmas are Lean's at one sort, so a step whose formulas sit at two
    /// has no certificate: the rule names the two, and one sort or none is read.
    #[test]
    fn a_step_reads_one_sort() {
        assert_eq!(one_sort(&[]), Ok(()));
        assert_eq!(one_sort(&[Sort::Rat, Sort::Rat]), Ok(()));
        assert_eq!(
            one_sort(&[Sort::Rat, Sort::Int]),
            Err("nlinarith reads one sort, and the step compares at Rat and Int".to_owned())
        );
    }

    /// A zero is the number it denotes, and `0/1 i` denotes `Complex`'s: a zero factor times `i` is
    /// the zero of every ring, so a product law reads it and a sign does not.
    #[test]
    fn a_zero_before_i_is_the_complex_zero() {
        assert!(is_zero(&Term::Imag(Ratio::ZERO)));
        assert!(!is_zero(&Term::Imag(Ratio::ONE)));
    }

    /// The two shapes are two laws and so two sets of sorts: the product law is every integral
    /// domain's and the sign lemmas are an ordered ring's. A zero product is admitted at `Complex`
    /// and a sign there is refused with the words `<` refuses the sort by.
    #[test]
    fn a_sign_is_read_only_where_an_order_is() {
        let zero = zero();
        let product = read(
            &[
                Formula::Not(equals(var("x"), zero.clone()).boxed()),
                equals(times(var("x"), var("y")), zero.clone()),
            ],
            &equals(var("y"), zero.clone()),
        )
        .expect("a zero product");
        assert_eq!(gate(&product, &[Sort::Complex, Sort::Complex]), Ok(()));
        let sign = read(
            &[
                equals(var("x"), zero.clone()),
                equals(var("y"), zero.clone()),
            ],
            &equals(times(var("x"), var("y")), zero),
        )
        .expect("a product of two zero factors is a sign of zero");
        assert_eq!(
            gate(&sign, &[Sort::Complex]),
            Err(
                "nlinarith reads a sign only where `<` orders the terms, and Complex is not \
                 ordered"
                    .to_owned()
            )
        );
        assert_eq!(gate(&sign, &[Sort::Rat]), Ok(()));
    }
}
