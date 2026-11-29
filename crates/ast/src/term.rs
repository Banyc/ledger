use std::fmt::{self, Display, Formatter};

use crate::Name;
use crate::formula::Bind;

/// A term: an integer, a variable, or a set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(Name),
    /// A definition applied to arguments: the set a `def` names.
    Call(Name, Vec<Term>),
    Int(i64),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    /// The set of all integers. A constant, never a variable, so `Z` cannot be shadowed.
    Ints,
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
            Term::Call(name, args) => {
                let list: Vec<String> = args.iter().map(Term::to_string).collect();
                format!("{name}({})", list.join(", "))
            }
            Term::Int(value) => value.to_string(),
            Term::Add(lhs, rhs) => format!("{} + {}", binary(lhs), binary(rhs)),
            Term::Mul(lhs, rhs) => format!("{} * {}", atom(lhs), atom(rhs)),
            Term::Ints => "Z".to_owned(),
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
        | Term::Ints
        | Term::Empty
        | Term::Power(_)
        | Term::Call(..) => term.text(),
        _ => format!("({})", term.text()),
    }
}

fn atom(term: &Term) -> String {
    match term {
        Term::Var(_)
        | Term::Int(_)
        | Term::Ints
        | Term::Empty
        | Term::Comprehend(_)
        | Term::Power(_) => term.text(),
        _ => format!("({})", term.text()),
    }
}
