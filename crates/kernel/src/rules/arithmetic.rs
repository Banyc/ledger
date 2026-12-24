//! The three oracles a rule reads: `arith` and `rat_arith` decide one constraint by the interval solver
//! in `kernel/linear.rs`, and `ring` one polynomial constraint. `nlinarith` is the fourth primitive,
//! no rule's, and it runs no solver.

use ast::{Atom, Formula, Ratio, Term};

use super::Facts;
use crate::arith;
use crate::linear;
use crate::rational::Rational;
use crate::ring;

pub fn arith(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premises = facts.premises();
    if arith::entails(premises, statement) {
        return Ok(());
    }
    Err(refused("arith", premises.len(), statement))
}

pub fn rat_arith(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premises = facts.premises();
    let decided = if premises.iter().chain([statement]).any(writes_imaginary) {
        coordinates(premises, statement)
    } else {
        linear::entails::<Rational>(premises, statement)
    };
    if decided {
        return Ok(());
    }
    Err(refused("rat_arith", premises.len(), statement))
}

pub fn ring(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premises = facts.premises();
    if ring::entails(premises, statement) {
        return Ok(());
    }
    Err(refused("ring", premises.len(), statement))
}

fn refused(rule: &str, count: usize, statement: &Formula) -> String {
    format!("{rule} does not decide `{statement}` from {count} premise(s)")
}

/// `Complex` by its two coordinates: an equality holds when each of its rational parts does.
fn coordinates(premises: &[Formula], goal: &Formula) -> bool {
    let mut reals = Vec::new();
    let mut imaginaries = Vec::new();
    for premise in premises {
        let Some((real, imaginary)) = split(premise) else {
            return false;
        };
        reals.push(real);
        imaginaries.push(imaginary);
    }
    if matches!(goal, Formula::Atom(Atom::Falsum)) {
        return linear::entails::<Rational>(&reals, goal)
            || linear::entails::<Rational>(&imaginaries, goal);
    }
    let Some((real, imaginary)) = split(goal) else {
        return false;
    };
    linear::entails::<Rational>(&reals, &real)
        && linear::entails::<Rational>(&imaginaries, &imaginary)
}

fn split(formula: &Formula) -> Option<(Formula, Formula)> {
    let Formula::Atom(Atom::Eq(left, right)) = formula else {
        return None;
    };
    Some((
        Formula::Atom(Atom::Eq(real_part(left)?, real_part(right)?)),
        Formula::Atom(Atom::Eq(imaginary_part(left)?, imaginary_part(right)?)),
    ))
}

/// The real coordinate of a complex term; an `Int` or `Rat` is its own, and a product needs a
/// constant.
fn real_part(term: &Term) -> Option<Term> {
    let zero = || Term::Rat(Ratio::ZERO);
    match term {
        Term::Int(value) => Some(Term::Rat(Ratio::integer(*value))),
        Term::Rat(_) => Some(term.clone()),
        Term::Imag(_) => Some(zero()),
        Term::Var(name) => Some(Term::Var(coordinate(name, Axis::Real))),
        Term::Add(a, b) => Some(Term::Add(real_part(a)?.boxed(), real_part(b)?.boxed())),
        Term::Sub(a, b) => Some(Term::Sub(real_part(a)?.boxed(), real_part(b)?.boxed())),
        Term::Mul(a, b) => scaled(a, b, Axis::Real),
        Term::Call(..)
        | Term::Apply(..)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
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
        | Term::Let(..) => None,
        Term::Absurd => None,
    }
}

fn imaginary_part(term: &Term) -> Option<Term> {
    let zero = || Term::Rat(Ratio::ZERO);
    match term {
        Term::Int(_) | Term::Rat(_) => Some(zero()),
        Term::Imag(ratio) => Some(Term::Rat(*ratio)),
        Term::Var(name) => Some(Term::Var(coordinate(name, Axis::Imaginary))),
        Term::Add(a, b) => Some(Term::Add(
            imaginary_part(a)?.boxed(),
            imaginary_part(b)?.boxed(),
        )),
        Term::Sub(a, b) => Some(Term::Sub(
            imaginary_part(a)?.boxed(),
            imaginary_part(b)?.boxed(),
        )),
        Term::Mul(a, b) => scaled(a, b, Axis::Imaginary),
        Term::Call(..)
        | Term::Apply(..)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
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
        | Term::Let(..) => None,
        Term::Absurd => None,
    }
}

/// The two coordinates of a complex number, each its own unknown.
#[derive(Clone, Copy)]
enum Axis {
    Real,
    Imaginary,
}

impl Axis {
    /// The letter a coordinate's name carries, so the two never spell one name.
    fn suffix(self) -> &'static str {
        match self {
            Axis::Real => "re",
            Axis::Imaginary => "im",
        }
    }
}

/// A product with a rational constant, coordinatewise: a product of two variables needs the full
/// complex product, and refuses as the linear solver's own product does.
fn scaled(left: &Term, right: &Term, axis: Axis) -> Option<Term> {
    let (constant, other) = match (literal_coordinates(left), literal_coordinates(right)) {
        (Some(_), _) => (left, right),
        (_, Some(_)) => (right, left),
        _ => return None,
    };
    let (constant_real, constant_imaginary) = literal_coordinates(constant)?;
    let (other_real, other_imaginary) = (real_part(other)?, imaginary_part(other)?);
    let times = |factor: Ratio, term: Term| Term::Mul(Term::Rat(factor).boxed(), term.boxed());
    Some(match axis {
        Axis::Real => Term::Sub(
            times(constant_real, other_real).boxed(),
            times(constant_imaginary, other_imaginary).boxed(),
        ),
        Axis::Imaginary => Term::Add(
            times(constant_real, other_imaginary).boxed(),
            times(constant_imaginary, other_real).boxed(),
        ),
    })
}

/// The name one coordinate of a variable takes in the solver: no written name can spell `#`, so the
/// two coordinates of one variable never meet, and a product that swaps them reads two unknowns.
fn coordinate(name: &str, axis: Axis) -> String {
    format!("{name}#{}", axis.suffix())
}

fn literal_coordinates(term: &Term) -> Option<(Ratio, Ratio)> {
    match term {
        Term::Int(value) => Some((Ratio::integer(*value), Ratio::ZERO)),
        Term::Rat(ratio) => Some((*ratio, Ratio::ZERO)),
        Term::Imag(ratio) => Some((Ratio::ZERO, *ratio)),
        Term::Call(..)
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
        | Term::Let(..) => None,
        Term::Absurd => None,
    }
}

fn writes_imaginary(formula: &Formula) -> bool {
    match formula {
        Formula::Atom(atom) => match atom {
            Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => has_unit(a) || has_unit(b),
            Atom::Call(_, args) => args.iter().any(has_unit),
            Atom::Falsum => false,
        },
        Formula::Not(inner) => writes_imaginary(inner),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            writes_imaginary(a) || writes_imaginary(b)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            has_unit(&bind.set) || writes_imaginary(&bind.body)
        }
        Formula::Let(bind) => has_unit(&bind.value) || writes_imaginary(&bind.body),
    }
}

fn has_unit(term: &Term) -> bool {
    match term {
        Term::Imag(_) => true,
        Term::Call(_, args) | Term::Apply(_, args) => args.iter().any(has_unit),
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => has_unit(a) || has_unit(b),
        Term::Power(inner) => has_unit(inner),
        Term::Universe(inner) => has_unit(inner),
        Term::SUnion(inner) => has_unit(inner),
        Term::PairSet(left, right) => has_unit(left) || has_unit(right),
        Term::Pair(left, right) => has_unit(left) || has_unit(right),
        Term::Comprehend(bind) => has_unit(&bind.set) || writes_imaginary(&bind.body),
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Seq(_)
        | Term::Nil
        | Term::Cons(..)
        | Term::Product(_)
        | Term::Length(_)
        | Term::Nth(..)
        | Term::Append(..) => false,
        Term::Repeat(..)
        | Term::Gfold(..)
        | Term::Powers(..)
        | Term::OfFn(..)
        | Term::Filter(..)
        | Term::The(..)
        | Term::Cond(..)
        | Term::Fold(..)
        | Term::Match(..)
        | Term::Let(..) => false,
        Term::Absurd => false,
    }
}
