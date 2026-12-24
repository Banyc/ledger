//! The integer instantiation of the linear solver: `Int` constraints, decided in `Z`.

use ast::{Formula, Term};

use crate::linear::{self, Scalar};

impl Scalar for i64 {
    fn zero() -> i64 {
        0
    }

    fn one() -> i64 {
        1
    }

    fn literal(term: &Term) -> Option<i64> {
        match term {
            Term::Int(value) => Some(*value),
            Term::Rat(_)
            | Term::Imag(_)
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

    fn checked_add(&self, other: &i64) -> Option<i64> {
        i64::checked_add(*self, *other)
    }

    fn checked_mul(&self, other: &i64) -> Option<i64> {
        i64::checked_mul(*self, *other)
    }

    fn checked_neg(&self) -> Option<i64> {
        i64::checked_neg(*self)
    }

    fn floor_quotient(constant: &i64, coefficient: &i64) -> Option<i64> {
        floor_div(constant.checked_neg()?, *coefficient)
    }

    fn ceil_quotient(constant: &i64, coefficient: &i64) -> Option<i64> {
        ceil_div(constant.checked_neg()?, *coefficient)
    }

    fn divides(constant: &i64, coefficient: &i64) -> bool {
        constant
            .checked_neg()
            .is_some_and(|negated| negated % coefficient == 0)
    }

    fn below_end(value: &i64, excluded: bool, cut: &i64, cut_excluded: bool) -> bool {
        let admitted = i64::checked_sub(*value, i64::from(excluded));
        let limit = i64::checked_sub(*cut, i64::from(cut_excluded));
        admitted.is_some_and(|admitted| limit.is_some_and(|limit| admitted <= limit))
    }

    fn above_end(value: &i64, excluded: bool, cut: &i64, cut_excluded: bool) -> bool {
        let admitted = i64::checked_add(*value, i64::from(excluded));
        let limit = i64::checked_add(*cut, i64::from(cut_excluded));
        admitted.is_some_and(|admitted| limit.is_some_and(|limit| admitted >= limit))
    }
}

fn floor_div(numerator: i64, denominator: i64) -> Option<i64> {
    let quotient = numerator / denominator;
    if numerator % denominator != 0 && (numerator < 0) != (denominator < 0) {
        quotient.checked_sub(1)
    } else {
        Some(quotient)
    }
}

fn ceil_div(numerator: i64, denominator: i64) -> Option<i64> {
    let quotient = numerator / denominator;
    if numerator % denominator != 0 && (numerator < 0) == (denominator < 0) {
        quotient.checked_add(1)
    } else {
        Some(quotient)
    }
}

/// Decide a constraint on one integer from constraints as premises.
pub fn entails(hypotheses: &[Formula], goal: &Formula) -> bool {
    linear::entails::<i64>(hypotheses, goal)
}
