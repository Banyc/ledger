use std::cmp::Ordering;
use std::fmt::{self, Display, Formatter};

use crate::Name;
use crate::formula::Bind;

/// A rational literal: `num/den`, reduced, with a positive denominator. The one form a `Rat`
/// constant takes, so `2/4` and `1/2` are the same term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ratio {
    num: i128,
    den: i128,
}

impl Ratio {
    pub const ZERO: Ratio = Ratio { num: 0, den: 1 };
    pub const ONE: Ratio = Ratio { num: 1, den: 1 };

    /// The literal `num/den`, reduced, or `None` when the denominator is zero.
    pub fn new(num: i128, den: i128) -> Option<Ratio> {
        if den == 0 {
            return None;
        }
        let sign = if den < 0 { -1 } else { 1 };
        let (num, den) = (num.checked_mul(sign)?, den.checked_mul(sign)?);
        let divisor = gcd(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Some(Ratio {
            num: num / divisor,
            den: den / divisor,
        })
    }

    /// An `Int` as the `Rat` it embeds to: the tower's one conversion from a numeral.
    pub fn integer(value: i64) -> Ratio {
        Ratio::new(i128::from(value), 1).expect("a denominator of one is never zero")
    }

    pub fn num(&self) -> i128 {
        self.num
    }

    pub fn den(&self) -> i128 {
        self.den
    }
}

fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        let next = left % right;
        left = right;
        right = next;
    }
    left.max(1)
}

impl Ord for Ratio {
    fn cmp(&self, other: &Ratio) -> Ordering {
        compare(self.num, self.den, other.num, other.den)
    }
}

impl PartialOrd for Ratio {
    fn partial_cmp(&self, other: &Ratio) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Compare `left_num/left_den` and `right_num/right_den` without ever multiplying them together,
/// so no comparison can overflow.
fn compare(left_num: i128, left_den: i128, right_num: i128, right_den: i128) -> Ordering {
    let (left_whole, left_rest) = (left_num.div_euclid(left_den), left_num.rem_euclid(left_den));
    let (right_whole, right_rest) = (
        right_num.div_euclid(right_den),
        right_num.rem_euclid(right_den),
    );
    if left_whole != right_whole {
        return left_whole.cmp(&right_whole);
    }
    match (left_rest, right_rest) {
        (0, 0) => Ordering::Equal,
        (0, _) => Ordering::Less,
        (_, 0) => Ordering::Greater,
        _ => compare(left_den, left_rest, right_den, right_rest).reverse(),
    }
}

impl Display for Ratio {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

/// A term: a number, a variable, a set, or an application — `Call` a definition's, unfolded before
/// anything compares, `Apply` a symbol's, checked against its signature and never unfolded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(Name),
    Call(Name, Vec<Term>),
    Apply(Name, Vec<Term>),
    Int(i64),
    Rat(Ratio),
    Imag(Ratio),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    /// The number sets, `Any`, and a declared opaque sort's set constant, named as its sort is.
    Ints,
    Rats,
    Reals,
    Complexes,
    Any,
    Opaque(Name),
    Empty,
    Comprehend(Box<Bind>),
    Union(Box<Term>, Box<Term>),
    Inter(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Power(Box<Term>),
}

impl Term {
    /// A boxed copy, for the constructors that hold their operands.
    pub fn boxed(self) -> Box<Term> {
        Box::new(self)
    }

    /// The term with the free variable `name` renamed to `to`, skipping both a binder named
    /// `name` (it shadows the occurrence) and a binder named `to` (it would capture it). A
    /// comprehension's binder is a binder.
    pub fn rename(&self, name: &str, to: &Name) -> Term {
        match self {
            Term::Var(held) if held == name => Term::Var(to.clone()),
            Term::Var(held) => Term::Var(held.clone()),
            Term::Call(called, args) => Term::Call(
                called.clone(),
                args.iter().map(|arg| arg.rename(name, to)).collect(),
            ),
            Term::Apply(called, args) => Term::Apply(
                called.clone(),
                args.iter().map(|arg| arg.rename(name, to)).collect(),
            ),
            Term::Int(value) => Term::Int(*value),
            Term::Rat(value) => Term::Rat(*value),
            Term::Imag(value) => Term::Imag(*value),
            Term::Ints => Term::Ints,
            Term::Rats => Term::Rats,
            Term::Reals => Term::Reals,
            Term::Complexes => Term::Complexes,
            Term::Any => Term::Any,
            Term::Opaque(name) => Term::Opaque(name.clone()),
            Term::Empty => Term::Empty,
            Term::Add(left, right) => Term::Add(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Mul(left, right) => Term::Mul(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Sub(left, right) => Term::Sub(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Union(left, right) => Term::Union(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Inter(left, right) => Term::Inter(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Power(inner) => Term::Power(inner.rename(name, to).boxed()),
            Term::Comprehend(bind) => Term::Comprehend(Box::new(bind.rename(name, to))),
        }
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.text())
    }
}

impl Term {
    fn text(&self) -> String {
        match self {
            Term::Var(name) => name.clone(),
            Term::Call(name, args) | Term::Apply(name, args) => {
                let list: Vec<String> = args.iter().map(Term::to_string).collect();
                format!("{name}({})", list.join(", "))
            }
            Term::Int(value) => value.to_string(),
            Term::Rat(ratio) => ratio.to_string(),
            Term::Imag(ratio) => format!("{ratio} i"),
            Term::Add(lhs, rhs) => format!("{} + {}", binary(lhs), binary(rhs)),
            Term::Mul(lhs, rhs) => format!("{} * {}", atom(lhs), atom(rhs)),
            Term::Ints => "Z".to_owned(),
            Term::Rats => "Rat".to_owned(),
            Term::Reals => "Real".to_owned(),
            Term::Complexes => "Complex".to_owned(),
            Term::Any => "Any".to_owned(),
            Term::Opaque(name) => name.clone(),
            Term::Empty => "{}".to_owned(),
            Term::Comprehend(bind) => format!("{{{}}}", bind),
            Term::Union(lhs, rhs) => format!("{} | {}", binary(lhs), binary(rhs)),
            Term::Inter(lhs, rhs) => format!("{} & {}", binary(lhs), binary(rhs)),
            Term::Sub(lhs, rhs) => format!("{} - {}", binary(lhs), binary(rhs)),
            Term::Power(inner) => format!("power_set({})", atom(inner)),
        }
    }
}

fn binary(term: &Term) -> String {
    match term {
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Power(_)
        | Term::Call(..)
        | Term::Apply(..) => term.text(),
        Term::Add(..)
        | Term::Sub(..)
        | Term::Mul(..)
        | Term::Union(..)
        | Term::Inter(..)
        | Term::Comprehend(_) => format!("({})", term.text()),
    }
}

fn atom(term: &Term) -> String {
    match term {
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Comprehend(_)
        | Term::Power(_)
        | Term::Call(..)
        | Term::Apply(..) => term.text(),
        Term::Add(..) | Term::Sub(..) | Term::Mul(..) | Term::Union(..) | Term::Inter(..) => {
            format!("({})", term.text())
        }
    }
}
