//! The arithmetic family: one constraint operator, one checked scalar, and three decisions over them
//! — the interval solver below, the polynomial elimination in `ring.rs`, and `nlinarith.rs`, which
//! runs no solver and states a certificate. All three read the scalar, the two solvers the operator.

use std::collections::BTreeMap;

use ast::{Atom, Formula, Term};

/// A checked scalar: arithmetic that refuses overflow, and the rounding its own domain needs. `Z` and
/// `Q` instantiate it, and `Q` is the whole of `ring`'s coefficients, so the family's arithmetic is
/// written once.
pub trait Scalar: Clone + PartialEq + PartialOrd {
    fn zero() -> Self;
    fn one() -> Self;
    /// The constant a term writes in this scalar, if the term writes one.
    fn literal(term: &Term) -> Option<Self>;
    fn checked_add(&self, other: &Self) -> Option<Self>;
    fn checked_mul(&self, other: &Self) -> Option<Self>;
    fn checked_neg(&self) -> Option<Self>;
    /// The greatest value of the domain at most `-constant / coefficient`.
    fn floor_quotient(constant: &Self, coefficient: &Self) -> Option<Self>;
    /// The smallest value of the domain at least `-constant / coefficient`.
    fn ceil_quotient(constant: &Self, coefficient: &Self) -> Option<Self>;
    /// Whether `coefficient` divides `-constant` exactly.
    fn divides(constant: &Self, coefficient: &Self) -> bool;
    /// Whether every value at or below this end lies under the goal's cut, where an excluded end
    /// leaves out its own value.
    fn below_end(value: &Self, excluded: bool, cut: &Self, cut_excluded: bool) -> bool;
    /// Whether every value at or above this end lies over the goal's cut.
    fn above_end(value: &Self, excluded: bool, cut: &Self, cut_excluded: bool) -> bool;
}

/// A constraint's shape: its form is less than zero, at most zero, or zero. It and `Form` are the one
/// operator the two solvers read, and the three decisions differ in what they do with a shape, not in
/// how they read one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    Less,
    AtMost,
    Equal,
}

/// A constraint's form, as the operator reads it: the difference an atom states, and a negation for
/// the two readings that keep a formula one constraint. Two forms that one polynomial spells the same
/// way must be `==`, which is what each oracle's own normalization gives.
pub(crate) trait Form: PartialEq + Sized {
    /// `left - right`, or `None` when a term is outside what the oracle reads.
    fn difference(left: &Term, right: &Term) -> Option<Self>;
    /// The form's own negation, or `None` when the arithmetic refuses it.
    fn negate(&self) -> Option<Self>;
}

/// A linear form: coefficients by variable, and a constant.
#[derive(Clone, PartialEq)]
struct Linear<S> {
    coefficients: BTreeMap<String, S>,
    constant: S,
}

impl<S: Scalar> Linear<S> {
    fn constant(value: S) -> Linear<S> {
        Linear {
            coefficients: BTreeMap::new(),
            constant: value,
        }
    }

    fn scale(&self, factor: &S) -> Option<Linear<S>> {
        Some(Linear {
            coefficients: self
                .coefficients
                .iter()
                .map(|(name, coefficient)| Some((name.clone(), coefficient.checked_mul(factor)?)))
                .collect::<Option<_>>()?,
            constant: self.constant.checked_mul(factor)?,
        })
    }

    fn add(&self, other: &Linear<S>) -> Option<Linear<S>> {
        let mut coefficients = self.coefficients.clone();
        for (name, coefficient) in &other.coefficients {
            let held = coefficients.entry(name.clone()).or_insert_with(S::zero);
            *held = held.checked_add(coefficient)?;
        }
        let zero = S::zero();
        coefficients.retain(|_, coefficient| *coefficient != zero);
        Some(Linear {
            coefficients,
            constant: self.constant.checked_add(&other.constant)?,
        })
    }

    fn sub(&self, other: &Linear<S>) -> Option<Linear<S>> {
        self.add(&other.scale(&S::one().checked_neg()?)?)
    }
}

fn linear<S: Scalar>(term: &Term) -> Option<Linear<S>> {
    if let Some(literal) = S::literal(term) {
        return Some(Linear::constant(literal));
    }
    match term {
        Term::Var(name) => Some(Linear {
            coefficients: [(name.clone(), S::one())].into_iter().collect(),
            constant: S::zero(),
        }),
        Term::Add(a, b) => linear(a)?.add(&linear(b)?),
        Term::Sub(a, b) => linear(a)?.sub(&linear(b)?),
        Term::Mul(a, b) => match (linear(a)?, linear(b)?) {
            (left, right) if right.coefficients.is_empty() => left.scale(&right.constant),
            (left, right) if left.coefficients.is_empty() => right.scale(&left.constant),
            _ => None,
        },
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Call(..)
        | Term::Apply(..)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Comprehend(_)
        | Term::Union(..)
        | Term::Inter(..)
        | Term::Power(_)
        | Term::Universe(_)
        | Term::SUnion(_)
        | Term::PairSet(..)
        | Term::Pair(..)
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

/// One end of an interval: a value, and whether the end itself is excluded.
struct Bound<S> {
    value: S,
    strict: bool,
}

/// An interval over the scalar's domain, with either end open to infinity.
struct Interval<S> {
    low: Option<Bound<S>>,
    high: Option<Bound<S>>,
}

impl<S: Scalar> Interval<S> {
    fn everything() -> Interval<S> {
        Interval {
            low: None,
            high: None,
        }
    }

    fn empty() -> Interval<S> {
        let (zero, one) = (S::zero(), S::one());
        Interval {
            low: Some(Bound {
                value: one,
                strict: false,
            }),
            high: Some(Bound {
                value: zero,
                strict: false,
            }),
        }
    }

    fn is_empty(&self) -> bool {
        match (&self.low, &self.high) {
            (Some(low), Some(high)) => {
                low.value > high.value || (low.value == high.value && (low.strict || high.strict))
            }
            _ => false,
        }
    }

    /// Narrow by one more constraint, keeping the tighter end of each side.
    fn narrow(mut self, low: Option<Bound<S>>, high: Option<Bound<S>>) -> Interval<S> {
        self.low = tighter(self.low, low, true);
        self.high = tighter(self.high, high, false);
        self
    }
}

/// The tighter of two bounds of one side: the larger lower bound, or the smaller upper one.
fn tighter<S: Scalar>(
    held: Option<Bound<S>>,
    next: Option<Bound<S>>,
    low: bool,
) -> Option<Bound<S>> {
    match (held, next) {
        (None, other) | (other, None) => other,
        (Some(held), Some(next)) => {
            let keeps = if low {
                held.value > next.value
            } else {
                held.value < next.value
            };
            if keeps {
                Some(held)
            } else if held.value == next.value {
                Some(Bound {
                    value: held.value,
                    strict: held.strict || next.strict,
                })
            } else {
                Some(next)
            }
        }
    }
}

/// The variable and coefficient of `coefficient * x + constant ⋈ 0`, ignoring a coefficient that
/// scaling by a literal zero left at zero.
fn split<S: Scalar>(form: &Linear<S>) -> (Option<(String, S)>, &S) {
    let zero = S::zero();
    match form
        .coefficients
        .iter()
        .find(|(_, coefficient)| **coefficient != zero)
    {
        Some((name, coefficient)) => (Some((name.clone(), coefficient.clone())), &form.constant),
        None => (None, &form.constant),
    }
}

impl<S: Scalar> Form for Linear<S> {
    /// `left - right`, when it is linear in at most one variable.
    fn difference(left: &Term, right: &Term) -> Option<Linear<S>> {
        let form = linear(left)?.sub(&linear(right)?)?;
        match form.coefficients.len() {
            0 | 1 => Some(form),
            _ => None,
        }
    }

    fn negate(&self) -> Option<Linear<S>> {
        self.scale(&S::one().checked_neg()?)
    }
}

/// The other side of one cut: `!(form < 0)` is `-form <= 0` and `!(form <= 0)` is `-form < 0`. An
/// equality has no opposite — a difference that is not zero is the disjunction of the two strict
/// cuts, and no one interval holds a disjunction — so a negation of it is no constraint.
fn opposite(shape: Shape) -> Option<Shape> {
    match shape {
        Shape::Less => Some(Shape::AtMost),
        Shape::AtMost => Some(Shape::Less),
        Shape::Equal => None,
    }
}

/// An atom as a constraint, in both of the directions that keep it convex.
fn atom_shape<T: Form>(atom: &Atom) -> Option<(Shape, T)> {
    match atom {
        Atom::Eq(left, right) => Some((Shape::Equal, T::difference(left, right)?)),
        Atom::Lt(left, right) => Some((Shape::Less, T::difference(left, right)?)),
        Atom::In(..) | Atom::Call(..) | Atom::Falsum => None,
    }
}

/// A formula as a constraint: the equality, the strict cut, and the disjunction of a strict cut with
/// the equality that closes it. A negation is the other side of the cut it negates — `!(a < b)` is
/// `b <= a`, `!(a <= b)` is `b < a` — and `opposite` says why an equality has none.
pub(crate) fn formula_shape<T: Form>(formula: &Formula) -> Option<(Shape, T)> {
    match formula {
        Formula::Atom(atom) => atom_shape(atom),
        Formula::Not(inner) => {
            let (shape, form) = formula_shape::<T>(inner)?;
            Some((opposite(shape)?, form.negate()?))
        }
        Formula::Or(left, right) => {
            let (less, equal) = match (formula_shape::<T>(left)?, formula_shape::<T>(right)?) {
                ((Shape::Less, less), (Shape::Equal, equal))
                | ((Shape::Equal, equal), (Shape::Less, less)) => (less, equal),
                _ => return None,
            };
            if less == equal || less == equal.negate()? {
                Some((Shape::AtMost, less))
            } else {
                None
            }
        }
        Formula::And(..)
        | Formula::Imply(..)
        | Formula::All(_)
        | Formula::Some(_)
        | Formula::Let(_) => None,
    }
}

/// Narrow an interval by one hypothesis.
fn narrow<S: Scalar>(interval: Interval<S>, shape: Shape, form: &Linear<S>) -> Option<Interval<S>> {
    let zero = S::zero();
    let Some((_, coefficient)) = split(form).0 else {
        let constant = &form.constant;
        let holds = match shape {
            Shape::Less => *constant < zero,
            Shape::AtMost => *constant <= zero,
            Shape::Equal => *constant == zero,
        };
        return Some(if holds { interval } else { Interval::empty() });
    };
    let constant = &form.constant;
    let bound = |value: S, strict: bool| Some(Bound { value, strict });
    Some(match (shape, coefficient > zero) {
        (Shape::Less, true) => {
            interval.narrow(None, bound(S::ceil_quotient(constant, &coefficient)?, true))
        }
        (Shape::Less, false) => interval.narrow(
            bound(S::floor_quotient(constant, &coefficient)?, true),
            None,
        ),
        (Shape::AtMost, true) => interval.narrow(
            None,
            bound(S::floor_quotient(constant, &coefficient)?, false),
        ),
        (Shape::AtMost, false) => interval.narrow(
            bound(S::ceil_quotient(constant, &coefficient)?, false),
            None,
        ),
        (Shape::Equal, _) if !S::divides(constant, &coefficient) => return Some(Interval::empty()),
        (Shape::Equal, _) => {
            let value = S::floor_quotient(constant, &coefficient)?;
            interval.narrow(bound(value.clone(), false), bound(value, false))
        }
    })
}

/// Whether every value in the interval satisfies the goal.
fn within<S: Scalar>(interval: &Interval<S>, shape: Shape, form: &Linear<S>) -> bool {
    if interval.is_empty() {
        return true;
    }
    let zero = S::zero();
    let Some((_, coefficient)) = split(form).0 else {
        let constant = &form.constant;
        return match shape {
            Shape::Less => *constant < zero,
            Shape::AtMost => *constant <= zero,
            Shape::Equal => *constant == zero,
        };
    };
    let constant = &form.constant;
    match (shape, coefficient > zero) {
        (Shape::Less, true) => interval.high.as_ref().is_some_and(|high| {
            S::ceil_quotient(constant, &coefficient)
                .is_some_and(|cut| S::below_end(&high.value, high.strict, &cut, true))
        }),
        (Shape::Less, false) => interval.low.as_ref().is_some_and(|low| {
            S::floor_quotient(constant, &coefficient)
                .is_some_and(|cut| S::above_end(&low.value, low.strict, &cut, true))
        }),
        (Shape::AtMost, true) => interval.high.as_ref().is_some_and(|high| {
            S::floor_quotient(constant, &coefficient)
                .is_some_and(|cut| S::below_end(&high.value, high.strict, &cut, false))
        }),
        (Shape::AtMost, false) => interval.low.as_ref().is_some_and(|low| {
            S::ceil_quotient(constant, &coefficient)
                .is_some_and(|cut| S::above_end(&low.value, low.strict, &cut, false))
        }),
        (Shape::Equal, _) => {
            if !S::divides(constant, &coefficient) {
                return false;
            }
            let Some(value) = S::floor_quotient(constant, &coefficient) else {
                return false;
            };
            let holds = |end: &Option<Bound<S>>, lower: bool| {
                end.as_ref().is_some_and(|end| {
                    if lower {
                        S::above_end(&end.value, end.strict, &value, false)
                    } else {
                        S::below_end(&end.value, end.strict, &value, false)
                    }
                })
            };
            holds(&interval.low, true) && holds(&interval.high, false)
        }
    }
}

/// Whether `form` constrains the one variable the step decides about: the first constraint names
/// it, and a constraint on any other variable is outside what one interval can answer.
fn same_axis<S: Scalar>(axis: &mut Option<String>, form: &Linear<S>) -> bool {
    match split(form).0 {
        None => true,
        Some((name, _)) => match axis {
            Some(held) => *held == name,
            None => {
                *axis = Some(name);
                true
            }
        },
    }
}

/// Decide a constraint on one variable from constraints as premises, in the scalar's own domain:
/// `0 < l` entails `0 < l - 1 || 0 = l - 1` over the integers. The variable is the goal's, so a
/// premise about a different one is refused rather than read as if the two were one.
pub fn entails<S: Scalar>(hypotheses: &[Formula], goal: &Formula) -> bool {
    let mut interval = Interval::<S>::everything();
    let mut axis = None;
    for hypothesis in hypotheses {
        let Some((shape, form)) = formula_shape(hypothesis) else {
            return false;
        };
        if !same_axis(&mut axis, &form) {
            return false;
        }
        let Some(narrowed) = narrow(interval, shape, &form) else {
            return false;
        };
        interval = narrowed;
        if interval.is_empty() {
            return true;
        }
    }
    if matches!(goal, Formula::Atom(Atom::Falsum)) {
        return interval.is_empty();
    }
    match formula_shape(goal) {
        Some((shape, form)) => same_axis(&mut axis, &form) && within(&interval, shape, &form),
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use ast::{Atom, Formula, Term};

    use super::entails;

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn lit(value: i64) -> Term {
        Term::Int(value)
    }

    fn eq(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    fn lt(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Lt(left, right))
    }

    fn or(left: Formula, right: Formula) -> Formula {
        Formula::Or(left.boxed(), right.boxed())
    }

    fn not(formula: Formula) -> Formula {
        Formula::Not(formula.boxed())
    }

    /// `x < 5` written as the cut `x < 5 || x = 5`, which is `x <= 5`.
    fn at_most_five() -> Formula {
        or(lt(var("x"), lit(5)), eq(var("x"), lit(5)))
    }

    /// The disjunction of a cut with the equality that closes it reads as the non-strict cut on
    /// whichever side the equality stands, and as that cut and not its reverse: `x = 1 || 1 < x` is
    /// `1 <= x`, so `x < 2` is no consequence of it and `1 < x` is none either.
    #[test]
    fn a_cut_and_the_equality_that_closes_it_are_one_constraint() {
        assert!(entails::<i64>(
            &[or(eq(var("x"), lit(1)), lt(lit(1), var("x")))],
            &or(lt(lit(1), var("x")), eq(var("x"), lit(1)))
        ));
        assert!(!entails::<i64>(
            &[or(eq(var("x"), lit(1)), lt(lit(1), var("x")))],
            &lt(lit(1), var("x"))
        ));
        assert!(!entails::<i64>(
            &[or(eq(var("x"), lit(1)), lt(lit(1), var("x")))],
            &lt(var("x"), lit(2))
        ));
        assert!(entails::<i64>(
            &[or(lt(var("x"), lit(1)), eq(var("x"), lit(1)))],
            &or(eq(lit(1), var("x")), lt(var("x"), lit(1)))
        ));
        assert!(entails::<i64>(
            &[or(lt(var("x"), lit(1)), eq(var("x"), lit(1)))],
            &lt(var("x"), lit(2))
        ));
        assert!(!entails::<i64>(
            &[or(lt(var("x"), lit(1)), eq(var("x"), lit(1)))],
            &lt(lit(1), var("x"))
        ));
    }

    /// A negation is the other side of the cut it negates and not one cut weaker: `!(x < 5)` is
    /// `5 <= x`, so it carries `4 < x`, it contradicts `x < 5`, and it is consistent with `x < 4`;
    /// `!(5 < x)` is `x <= 5`, so it carries nothing above the cut.
    #[test]
    fn a_negated_cut_is_the_cut_it_negates_read_the_other_way() {
        assert!(entails::<i64>(
            &[not(lt(var("x"), lit(5)))],
            &or(lt(lit(5), var("x")), eq(lit(5), var("x")))
        ));
        assert!(entails::<i64>(
            &[not(lt(var("x"), lit(5)))],
            &lt(lit(4), var("x"))
        ));
        assert!(!entails::<i64>(
            &[not(lt(var("x"), lit(5)))],
            &lt(lit(5), var("x"))
        ));
        assert!(!entails::<i64>(
            &[not(lt(lit(5), var("x")))],
            &lt(lit(5), var("x"))
        ));
        assert!(entails::<i64>(
            &[not(lt(var("x"), lit(5))), lt(var("x"), lit(5))],
            &Formula::Atom(Atom::Falsum)
        ));
        assert!(entails::<i64>(
            &[not(lt(var("x"), lit(5))), lt(var("x"), lit(4))],
            &lt(var("x"), lit(0))
        ));
    }

    /// A negated non-strict cut is the strict one: `!(x <= 5)` is `5 < x`, and a doubled negation is
    /// the statement it doubles, on either side of the cut.
    #[test]
    fn a_negation_alternates_the_two_sides_of_the_cut() {
        assert!(entails::<i64>(
            &[not(at_most_five())],
            &lt(lit(5), var("x"))
        ));
        assert!(!entails::<i64>(
            &[not(at_most_five())],
            &lt(var("x"), lit(6))
        ));
        assert!(!entails::<i64>(
            &[not(at_most_five())],
            &or(lt(var("x"), lit(5)), eq(var("x"), lit(5)))
        ));
        assert!(entails::<i64>(
            &[not(not(lt(var("x"), lit(5))))],
            &lt(var("x"), lit(5))
        ));
        assert!(entails::<i64>(&[not(not(at_most_five()))], &at_most_five()));
        assert!(!entails::<i64>(
            &[not(not(at_most_five()))],
            &lt(lit(5), var("x"))
        ));
    }

    /// What the negation of an equality and a premise about another name read as: nothing, which
    /// refuses the step rather than constraining it.
    #[test]
    fn a_negated_equality_and_another_axis_refuse() {
        assert!(!entails::<i64>(
            &[not(eq(var("x"), lit(5))), eq(var("x"), lit(5))],
            &Formula::Atom(Atom::Falsum)
        ));
        assert!(!entails::<i64>(
            &[not(eq(var("x"), var("y")))],
            &lt(var("x"), var("y"))
        ));
        assert!(!entails::<i64>(
            &[not(lt(var("y"), lit(5)))],
            &lt(lit(4), var("x"))
        ));
        assert!(!entails::<i64>(
            &[not(eq(
                Term::Mul(var("a").boxed(), var("b").boxed()),
                var("c")
            ))],
            &lt(var("c"), var("a"))
        ));
    }
}
