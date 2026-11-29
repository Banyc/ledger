use std::collections::BTreeMap;

use ast::{Atom, Formula, Term};

/// A linear integer form: coefficients by variable, and a constant.
#[derive(Default, PartialEq, Eq)]
struct Linear {
    coefficients: BTreeMap<String, i64>,
    constant: i64,
}

impl Linear {
    fn scale(&self, factor: i64) -> Linear {
        Linear {
            coefficients: self
                .coefficients
                .iter()
                .map(|(name, coefficient)| (name.clone(), coefficient * factor))
                .collect(),
            constant: self.constant * factor,
        }
    }

    fn add(&self, other: &Linear) -> Linear {
        let mut coefficients = self.coefficients.clone();
        for (name, coefficient) in &other.coefficients {
            *coefficients.entry(name.clone()).or_insert(0) += coefficient;
        }
        coefficients.retain(|_, coefficient| *coefficient != 0);
        Linear {
            coefficients,
            constant: self.constant + other.constant,
        }
    }

    fn sub(&self, other: &Linear) -> Linear {
        self.add(&other.scale(-1))
    }

    fn is_constant(&self) -> bool {
        self.coefficients.is_empty()
    }
}

fn linear(term: &Term) -> Option<Linear> {
    match term {
        Term::Int(value) => Some(Linear {
            coefficients: BTreeMap::new(),
            constant: *value,
        }),
        Term::Var(name) => Some(Linear {
            coefficients: [(name.clone(), 1)].into_iter().collect(),
            constant: 0,
        }),
        Term::Add(a, b) => Some(linear(a)?.add(&linear(b)?)),
        Term::Sub(a, b) => Some(linear(a)?.sub(&linear(b)?)),
        Term::Mul(a, b) => match (linear(a)?, linear(b)?) {
            (a, b) if b.is_constant() => Some(a.scale(b.constant)),
            (a, b) if a.is_constant() => Some(b.scale(a.constant)),
            _ => None,
        },
        _ => None,
    }
}

fn difference(left: &Term, right: &Term) -> Option<Linear> {
    Some(linear(left)?.sub(&linear(right)?))
}

/// Decide a linear statement over the integers, by cancelling to a constant.
pub fn valid(formula: &Formula) -> bool {
    match formula {
        Formula::Atom(Atom::Lt(left, right)) => difference(left, right)
            .is_some_and(|dither| dither.is_constant() && dither.constant < 0),
        Formula::Atom(Atom::Eq(left, right)) => {
            difference(left, right).is_some_and(|value| value.is_constant() && value.constant == 0)
        }
        Formula::Not(inner) => match &**inner {
            Formula::Atom(Atom::Lt(left, right)) => difference(left, right)
                .is_some_and(|value| value.is_constant() && value.constant >= 0),
            Formula::Atom(Atom::Eq(left, right)) => difference(left, right)
                .is_some_and(|value| value.is_constant() && value.constant != 0),
            _ => false,
        },
        _ => false,
    }
}
