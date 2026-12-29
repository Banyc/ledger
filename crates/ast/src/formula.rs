use std::fmt::{self, Display, Formatter};

use crate::Name;
use crate::term::{FormulaLet, Term};

/// A statement. Connectives are a closed list: a rule may only look for one of these shapes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Formula {
    Atom(Atom),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Imply(Box<Formula>, Box<Formula>),
    All(Bind),
    Some(Bind),
    /// `let y = t in F`: `y` stands for `t` in `F`.
    Let(Box<FormulaLet>),
}

/// A primitive relation, or a call to a predicate parameter of a lemma.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Atom {
    Eq(Term, Term),
    Lt(Term, Term),
    In(Term, Term),
    Call(Name, Vec<Term>),
    Falsum,
}

/// A variable bound by a quantifier or a comprehension, and the set it ranges over.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bind {
    pub var: Name,
    pub set: Term,
    pub body: Box<Formula>,
}

impl Formula {
    pub fn boxed(self) -> Box<Formula> {
        Box::new(self)
    }

    pub fn falsum() -> Formula {
        Formula::Atom(Atom::Falsum)
    }

    /// The formula with the free variable `name` renamed to `to`, skipping both a binder named
    /// `name` (it shadows the occurrence) and a binder named `to` (it would capture it). Terms are
    /// walked too, a comprehension's binder by the same two rules.
    pub fn rename(&self, name: &str, to: &Name) -> Formula {
        match self {
            Formula::Atom(atom) => Formula::Atom(atom.rename(name, to)),
            Formula::Not(inner) => Formula::Not(inner.rename(name, to).boxed()),
            Formula::And(lhs, rhs) => {
                Formula::And(lhs.rename(name, to).boxed(), rhs.rename(name, to).boxed())
            }
            Formula::Or(lhs, rhs) => {
                Formula::Or(lhs.rename(name, to).boxed(), rhs.rename(name, to).boxed())
            }
            Formula::Imply(lhs, rhs) => {
                Formula::Imply(lhs.rename(name, to).boxed(), rhs.rename(name, to).boxed())
            }
            Formula::All(bind) => Formula::All(bind.rename(name, to)),
            Formula::Some(bind) => Formula::Some(bind.rename(name, to)),
            Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
                pattern: bind.pattern.clone(),
                value: bind.value.rename(name, to).boxed(),
                body: if bind.pattern.contains_binder(name) || bind.pattern.contains_binder(to) {
                    bind.body.clone()
                } else {
                    bind.body.rename(name, to).boxed()
                },
            })),
        }
    }
}

impl Bind {
    pub(crate) fn rename(&self, name: &str, to: &Name) -> Bind {
        let set = self.set.rename(name, to);
        if self.var == name || self.var == *to {
            Bind {
                var: self.var.clone(),
                set,
                body: self.body.clone(),
            }
        } else {
            Bind {
                var: self.var.clone(),
                set,
                body: self.body.rename(name, to).boxed(),
            }
        }
    }
}

impl Atom {
    fn rename(&self, name: &str, to: &Name) -> Atom {
        match self {
            Atom::Eq(left, right) => Atom::Eq(left.rename(name, to), right.rename(name, to)),
            Atom::Lt(left, right) => Atom::Lt(left.rename(name, to), right.rename(name, to)),
            Atom::In(left, right) => Atom::In(left.rename(name, to), right.rename(name, to)),
            Atom::Call(called, args) => Atom::Call(
                called.clone(),
                args.iter().map(|arg| arg.rename(name, to)).collect(),
            ),
            Atom::Falsum => Atom::Falsum,
        }
    }
}

impl Display for Formula {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.text())
    }
}

impl Formula {
    fn text(&self) -> String {
        match self {
            Formula::Atom(atom) => atom.text(),
            Formula::Not(inner) => format!("!{}", inner.negated_text()),
            Formula::And(lhs, rhs) => format!("{} && {}", lhs.conj_text(), rhs.conj_rhs_text()),
            Formula::Or(lhs, rhs) => format!("{} || {}", lhs.disj_text(), rhs.disj_rhs_text()),
            Formula::Imply(lhs, rhs) => format!("{} => {}", lhs.conj_text(), rhs.text()),
            Formula::All(bind) => format!("all {bind}"),
            Formula::Some(bind) => format!("some {bind}"),
            Formula::Let(bind) => {
                format!(
                    "let {} = {} in {}",
                    bind.pattern.text(),
                    bind.value,
                    bind.body
                )
            }
        }
    }

    fn conj_text(&self) -> String {
        match self {
            Formula::All(_)
            | Formula::Some(_)
            | Formula::Imply(..)
            | Formula::Or(..)
            | Formula::Let(_) => {
                format!("({})", self.text())
            }
            _ => self.text(),
        }
    }

    fn disj_text(&self) -> String {
        match self {
            Formula::All(_) | Formula::Some(_) | Formula::Imply(..) | Formula::Let(_) => {
                format!("({})", self.text())
            }
            _ => self.text(),
        }
    }

    fn conj_rhs_text(&self) -> String {
        match self {
            Formula::And(..) => format!("({})", self.text()),
            _ => self.conj_text(),
        }
    }

    fn disj_rhs_text(&self) -> String {
        match self {
            Formula::Or(..) => format!("({})", self.text()),
            _ => self.disj_text(),
        }
    }

    fn negated_text(&self) -> String {
        match self {
            Formula::Atom(Atom::Falsum | Atom::Call(..)) => self.text(),
            _ => format!("({})", self.text()),
        }
    }
}

impl Display for Bind {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{} in {}: {}", self.var, self.set, self.body)
    }
}

impl Display for Atom {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.text())
    }
}

impl Atom {
    fn text(&self) -> String {
        match self {
            Atom::Eq(lhs, rhs) => format!("{lhs} = {rhs}"),
            Atom::Lt(lhs, rhs) => format!("{lhs} < {rhs}"),
            Atom::In(lhs, rhs) => format!("{lhs} in {rhs}"),
            Atom::Call(name, args) if args.is_empty() => name.clone(),
            Atom::Call(name, args) => {
                let list: Vec<String> = args.iter().map(Term::to_string).collect();
                format!("{name}({})", list.join(", "))
            }
            Atom::Falsum => "false".to_owned(),
        }
    }
}
