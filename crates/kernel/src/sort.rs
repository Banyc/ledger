use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter};

use ast::Name;

/// A sort. There is no sort of sorts: `Set` stacks, and nothing quantifies over the stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Int,
    Set(Box<Sort>),
    /// An unsolved sort, the only value a parameter's sort can start as.
    Var(u32),
}

impl Display for Sort {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Int => write!(f, "Int"),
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
            (Sort::Set(a), Sort::Set(b)) => self.unify(&a, &b),
            (a, b) => Err(format!("{a} is not {b}")),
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
