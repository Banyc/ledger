use std::collections::BTreeMap;

use ast::{Atom, Formula, Term};

/// A linear integer form: coefficients by variable, and a constant.
#[derive(Clone, Default, PartialEq, Eq)]
struct Linear {
    coefficients: BTreeMap<String, i64>,
    constant: i64,
}

impl Linear {
    /// Every operation is checked: an overflow refuses the step, because a wrapped constant is a
    /// verdict about a different number.
    fn scale(&self, factor: i64) -> Option<Linear> {
        Some(Linear {
            coefficients: self
                .coefficients
                .iter()
                .map(|(name, coefficient)| Some((name.clone(), coefficient.checked_mul(factor)?)))
                .collect::<Option<_>>()?,
            constant: self.constant.checked_mul(factor)?,
        })
    }

    fn add(&self, other: &Linear) -> Option<Linear> {
        let mut coefficients = self.coefficients.clone();
        for (name, coefficient) in &other.coefficients {
            let held = coefficients.entry(name.clone()).or_insert(0);
            *held = held.checked_add(*coefficient)?;
        }
        coefficients.retain(|_, coefficient| *coefficient != 0);
        Some(Linear {
            coefficients,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    fn sub(&self, other: &Linear) -> Option<Linear> {
        self.add(&other.scale(-1)?)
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
        Term::Add(a, b) => linear(a)?.add(&linear(b)?),
        Term::Sub(a, b) => linear(a)?.sub(&linear(b)?),
        Term::Mul(a, b) => match (linear(a)?, linear(b)?) {
            (left, right) if right.coefficients.is_empty() => left.scale(right.constant),
            (left, right) if left.coefficients.is_empty() => right.scale(left.constant),
            _ => None,
        },
        _ => None,
    }
}

/// `left - right`, when it is linear in at most one variable.
fn difference(left: &Term, right: &Term) -> Option<Linear> {
    let form = linear(left)?.sub(&linear(right)?)?;
    match form.coefficients.len() {
        0 | 1 => Some(form),
        _ => None,
    }
}

/// A constraint's shape over its single variable: `coefficient * x + constant ⋈ 0`.
#[derive(Clone, Copy)]
enum Shape {
    Less,
    AtMost,
    Equal,
}

/// An integer interval, closed, with either end open to infinity.
#[derive(Clone, Copy)]
struct Interval {
    low: Option<i64>,
    high: Option<i64>,
}

impl Interval {
    fn everything() -> Interval {
        Interval {
            low: None,
            high: None,
        }
    }

    fn is_empty(&self) -> bool {
        match (self.low, self.high) {
            (Some(low), Some(high)) => low > high,
            _ => false,
        }
    }
}

fn floor_div(numerator: i64, denominator: i64) -> i64 {
    let quotient = numerator / denominator;
    if numerator % denominator != 0 && (numerator < 0) != (denominator < 0) {
        quotient - 1
    } else {
        quotient
    }
}

fn ceil_div(numerator: i64, denominator: i64) -> i64 {
    let quotient = numerator / denominator;
    if numerator % denominator != 0 && (numerator < 0) == (denominator < 0) {
        quotient + 1
    } else {
        quotient
    }
}

/// The variable and coefficients of `coefficient * x + constant ⋈ 0`.
fn split(form: &Linear) -> (Option<(String, i64)>, i64) {
    match form.coefficients.iter().next() {
        Some((name, coefficient)) => (Some((name.clone(), *coefficient)), form.constant),
        None => (None, form.constant),
    }
}

/// Reading an atom as a constraint, in both of the direction that keeps it convex.
fn atom_shape(atom: &Atom) -> Option<(Shape, Linear)> {
    match atom {
        Atom::Lt(left, right) => Some((Shape::Less, difference(left, right)?)),
        Atom::Eq(left, right) => Some((Shape::Equal, difference(left, right)?)),
        _ => None,
    }
}

fn formula_shape(formula: &Formula) -> Option<(Shape, Linear)> {
    match formula {
        Formula::Atom(atom) => atom_shape(atom),
        Formula::Not(inner) => match formula_shape(inner)? {
            (Shape::Less, form) => Some((Shape::AtMost, form.scale(-1)?)),
            _ => None,
        },
        Formula::Or(left, right) => match (formula_shape(left)?, formula_shape(right)?) {
            ((Shape::Less, first), (Shape::Equal, second)) if first == second => {
                Some((Shape::AtMost, first))
            }
            ((Shape::Equal, first), (Shape::Less, second)) if first == second => {
                Some((Shape::AtMost, first))
            }
            ((Shape::Less, first), (Shape::Equal, second))
                if Some(first.clone()) == second.scale(-1) =>
            {
                Some((Shape::AtMost, first))
            }
            ((Shape::Equal, first), (Shape::Less, second))
                if Some(first.clone()) == second.scale(-1) =>
            {
                Some((Shape::AtMost, first))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Narrow an interval by one hypothesis.
fn narrow(interval: Interval, shape: Shape, form: &Linear) -> Interval {
    let Some((_, coefficient)) = split(form).0 else {
        let constant = form.constant;
        let holds = match shape {
            Shape::Less => constant < 0,
            Shape::AtMost => constant <= 0,
            Shape::Equal => constant == 0,
        };
        return if holds {
            interval
        } else {
            Interval {
                low: Some(1),
                high: Some(0),
            }
        };
    };
    let constant = form.constant;
    let (low, high) = match (shape, coefficient > 0) {
        (Shape::Less, true) => (interval.low, Some(ceil_div(-constant, coefficient) - 1)),
        (Shape::Less, false) => (Some(floor_div(-constant, coefficient) + 1), interval.high),
        (Shape::AtMost, true) => (interval.low, Some(floor_div(-constant, coefficient))),
        (Shape::AtMost, false) => (Some(ceil_div(-constant, coefficient)), interval.high),
        (Shape::Equal, _) if (-constant) % coefficient != 0 => (Some(1), Some(0)),
        (Shape::Equal, _) => {
            let value = -constant / coefficient;
            (Some(value), Some(value))
        }
    };
    Interval {
        low: match (interval.low, low) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) => Some(a),
            (None, other) => other,
        },
        high: match (interval.high, high) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, other) => other,
        },
    }
}

/// Whether every integer in the interval satisfies the goal.
fn within(interval: Interval, shape: Shape, form: &Linear) -> bool {
    if interval.is_empty() {
        return true;
    }
    let Some((_, coefficient)) = split(form).0 else {
        let constant = form.constant;
        return match shape {
            Shape::Less => constant < 0,
            Shape::AtMost => constant <= 0,
            Shape::Equal => constant == 0,
        };
    };
    let constant = form.constant;
    match (shape, coefficient > 0) {
        (Shape::Less, true) => interval
            .high
            .is_some_and(|high| high < ceil_div(-constant, coefficient)),
        (Shape::Less, false) => interval
            .low
            .is_some_and(|low| low > floor_div(-constant, coefficient)),
        (Shape::AtMost, true) => interval
            .high
            .is_some_and(|high| high <= floor_div(-constant, coefficient)),
        (Shape::AtMost, false) => interval
            .low
            .is_some_and(|low| low >= ceil_div(-constant, coefficient)),
        (Shape::Equal, _) => {
            if (-constant) % coefficient != 0 {
                return false;
            }
            let value = -constant / coefficient;
            interval.low == Some(value) && interval.high == Some(value)
        }
    }
}

/// Decide a constraint on one integer from constraints as premises: `0 < l` entails
/// `0 < l - 1 || 0 = l - 1`, and the closed integer range keeps the answer exact.
pub fn entails(hypotheses: &[Formula], goal: &Formula) -> bool {
    let mut interval = Interval::everything();
    for hypothesis in hypotheses {
        let Some((shape, form)) = formula_shape(hypothesis) else {
            return false;
        };
        interval = narrow(interval, shape, &form);
        if interval.is_empty() {
            return true;
        }
    }
    if matches!(goal, Formula::Atom(Atom::Falsum)) {
        return interval.is_empty();
    }
    match formula_shape(goal) {
        Some((shape, form)) => within(interval, shape, &form),
        None => false,
    }
}
