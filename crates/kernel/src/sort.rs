use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter};

use ast::Name;

/// A sort. There is no sort of sorts: `Set` stacks, and nothing quantifies over the stack. `Rat` is
/// exact, and `Complex`, whose two coordinates are `Rat`, is not ordered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Int,
    Rat,
    Complex,
    Set(Box<Sort>),
    /// An unsolved sort, the only value a parameter's sort can start as.
    Var(u32),
}

impl Sort {
    /// How far up the number tower a sort sits, or `None` when it is not a number.
    fn rank(&self) -> Option<u8> {
        match self {
            Sort::Int => Some(0),
            Sort::Rat => Some(1),
            Sort::Complex => Some(2),
            Sort::Set(_) | Sort::Var(_) => None,
        }
    }

    /// The wider of two number sorts, embedding the narrower: `Int < Rat < Complex`. `None` unless
    /// both are numbers, so a caller that must not embed keeps unifying instead.
    fn wider(&self, other: &Sort) -> Option<Sort> {
        if self.rank()? >= other.rank()? {
            Some(self.clone())
        } else {
            Some(other.clone())
        }
    }
}

impl Display for Sort {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Int => write!(f, "Int"),
            Sort::Rat => write!(f, "Rat"),
            Sort::Complex => write!(f, "Complex"),
            Sort::Set(inner) => write!(f, "Set<{inner}>"),
            Sort::Var(index) => write!(f, "?{index}"),
        }
    }
}

/// Union-find over sorts, so a parameter's sort is decided by its first use.
#[derive(Default)]
pub struct Sorts {
    bindings: Vec<Option<Sort>>,
}

impl Sorts {
    /// The one door to a binding, so the table is written in one place.
    fn slot(&mut self, index: usize) -> &mut Option<Sort> {
        if index == self.bindings.len() {
            self.bindings.push(None);
        }
        &mut self.bindings[index]
    }

    pub fn fresh(&mut self) -> Sort {
        let index = self.bindings.len();
        self.slot(index);
        Sort::Var(index as u32)
    }

    pub fn find(&mut self, sort: &Sort) -> Sort {
        let Sort::Var(index) = sort else {
            return sort.clone();
        };
        match self.slot(*index as usize).clone() {
            None => sort.clone(),
            Some(bound) => {
                let resolved = self.find(&bound);
                *self.slot(*index as usize) = Some(resolved.clone());
                resolved
            }
        }
    }

    /// The element sort, forcing `sort` to be a set of it.
    pub fn as_set(&mut self, sort: &Sort) -> Result<Sort, String> {
        let element = self.fresh();
        let set = Sort::Set(Box::new(element));
        self.unify(sort, &set)?;
        let set = self.find(&set);
        let Sort::Set(element) = set else {
            return Err(format!("{sort} is not a set"));
        };
        Ok((*element).clone())
    }

    pub fn unify(&mut self, left: &Sort, right: &Sort) -> Result<(), String> {
        let left = self.find(left);
        let right = self.find(right);
        match (left, right) {
            (Sort::Var(a), Sort::Var(b)) if a == b => Ok(()),
            (Sort::Var(index), other) | (other, Sort::Var(index)) => {
                *self.slot(index as usize) = Some(other);
                Ok(())
            }
            (Sort::Int, Sort::Int) => Ok(()),
            (Sort::Rat, Sort::Rat) => Ok(()),
            (Sort::Complex, Sort::Complex) => Ok(()),
            (Sort::Set(a), Sort::Set(b)) => self.unify(&a, &b),
            (a, b) => Err(format!("{a} is not {b}")),
        }
    }

    /// The sort of a number operator: the wider of its operands, with the narrower embedded. A
    /// pair that is not two numbers still unifies, so `-` keeps meaning set difference and a set
    /// never meets a number.
    pub fn embed(&mut self, left: &Sort, right: &Sort) -> Result<Sort, String> {
        let left = self.find(left);
        let right = self.find(right);
        if let Some(wider) = left.wider(&right) {
            return Ok(wider);
        }
        self.unify(&left, &right)?;
        Ok(self.find(&left))
    }

    /// Force `sort` to be a number: `Int`, `Rat`, or `Complex`. `<` asks for the ordered ones, and
    /// an unsolved sort becomes `Int`, so a bare parameter keeps the sort it always had.
    pub fn numeric(&mut self, sort: &Sort, ordered: bool) -> Result<(), String> {
        let found = self.find(sort);
        match found {
            Sort::Var(index) => {
                *self.slot(index as usize) = Some(Sort::Int);
                Ok(())
            }
            Sort::Int | Sort::Rat => Ok(()),
            Sort::Complex if ordered => Err("Complex is not ordered".to_owned()),
            Sort::Complex => Ok(()),
            Sort::Set(_) => Err(format!("{found} is not a number")),
        }
    }
}

/// The names in scope and the sort of each.
#[derive(Clone, Default)]
pub struct Scope {
    bindings: Vec<(Name, Sort)>,
}

impl Scope {
    pub fn bind(&mut self, name: Name, sort: Sort) {
        self.bindings.push((name, sort));
    }

    pub fn sort(&self, name: &str) -> Option<&Sort> {
        self.bindings
            .iter()
            .rev()
            .find(|(bound, _)| bound == name)
            .map(|(_, sort)| sort)
    }

    pub fn names(&self) -> BTreeSet<Name> {
        self.bindings.iter().map(|(name, _)| name.clone()).collect()
    }
}
