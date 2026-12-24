//! The exact rational scalar: `i128` fields, reduced, with a positive denominator. Every operation
//! that can overflow refuses, because a wrapped value is a verdict about a different number.

use ast::{Ratio, Term};

use crate::linear::Scalar;

/// A checked rational, built only from `Ratio`, so reduction has one authority.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Rational(Ratio);

impl Rational {
    pub fn ratio(&self) -> Ratio {
        self.0
    }

    /// The reciprocal of a nonzero rational, which is the one operation a field has and a scalar need
    /// not: `Scalar` is what `Z` and `Q` share, so it names no division a scalar cannot take.
    pub(crate) fn reciprocal(&self) -> Option<Rational> {
        Rational::of(self.0.den(), self.0.num())
    }

    fn of(num: i128, den: i128) -> Option<Rational> {
        Ratio::new(num, den).map(Rational)
    }
}

impl Scalar for Rational {
    fn zero() -> Rational {
        Rational(Ratio::ZERO)
    }

    fn one() -> Rational {
        Rational(Ratio::ONE)
    }

    fn literal(term: &Term) -> Option<Rational> {
        match term {
            Term::Int(value) => Some(Rational(Ratio::integer(*value))),
            Term::Rat(ratio) => Some(Rational(*ratio)),
            Term::Imag(_)
            | Term::Call(..)
            | Term::Apply(..)
            | Term::Var(_)
            | Term::Ints
            | Term::Rats
            | Term::Reals
            | Term::Complexes
            | Term::Any
            | Term::Opaque(_)
            | Term::Empty
            | Term::Add(..)
            | Term::Sub(..)
            | Term::Mul(..)
            | Term::Union(..)
            | Term::Inter(..)
            | Term::Power(_)
            | Term::Universe(_)
            | Term::SUnion(_)
            | Term::PairSet(..)
            | Term::Pair(..)
            | Term::Comprehend(_)
            | Term::Seq(_)
            | Term::Nil
            | Term::Cons(..)
            | Term::Product(_)
            | Term::Length(_)
            | Term::Nth(..)
            | Term::Append(..) => None,
            Term::Repeat(..)
            | Term::Gfold(..)
            | Term::Powers(..)
            | Term::OfFn(..)
            | Term::Filter(..)
            | Term::The(..)
            | Term::Cond(..)
            | Term::Fold(..)
            | Term::Match(..)
            | Term::Let(..)
            | Term::Absurd => None,
        }
    }

    fn checked_add(&self, other: &Rational) -> Option<Rational> {
        let (a, b) = (self.0.num(), self.0.den());
        let (c, d) = (other.0.num(), other.0.den());
        Rational::of(
            a.checked_mul(d)?.checked_add(c.checked_mul(b)?)?,
            b.checked_mul(d)?,
        )
    }

    fn checked_mul(&self, other: &Rational) -> Option<Rational> {
        Rational::of(
            self.0.num().checked_mul(other.0.num())?,
            self.0.den().checked_mul(other.0.den())?,
        )
    }

    fn checked_neg(&self) -> Option<Rational> {
        Rational::of(self.0.num().checked_neg()?, self.0.den())
    }

    fn floor_quotient(constant: &Rational, coefficient: &Rational) -> Option<Rational> {
        Rational::of(
            constant
                .0
                .num()
                .checked_mul(coefficient.0.den())?
                .checked_neg()?,
            constant.0.den().checked_mul(coefficient.0.num())?,
        )
    }

    fn ceil_quotient(constant: &Rational, coefficient: &Rational) -> Option<Rational> {
        Rational::floor_quotient(constant, coefficient)
    }

    fn divides(_constant: &Rational, _coefficient: &Rational) -> bool {
        true
    }

    fn below_end(value: &Rational, excluded: bool, cut: &Rational, cut_excluded: bool) -> bool {
        match (excluded, cut_excluded) {
            (false, true) => value < cut,
            _ => value <= cut,
        }
    }

    fn above_end(value: &Rational, excluded: bool, cut: &Rational, cut_excluded: bool) -> bool {
        match (excluded, cut_excluded) {
            (false, true) => value > cut,
            _ => value >= cut,
        }
    }
}
