use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter};

use ast::Name;
use ast::SortName;
use ast::sort::{self, Row};

/// A sort. There is no sort of sorts: `Set` and `Seq` nest, and nothing quantifies over the stack.
/// `Rat` is exact, `Complex` is not ordered, `Real` is opaque, `Opaque` is a declarable carrier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Int,
    Rat,
    Real,
    Complex,
    Any,
    Opaque(Name),
    Set(Box<Sort>),
    Seq(Box<Sort>),
    /// An unsolved sort, the only value a parameter's sort can start as.
    Var(u32),
}

impl Sort {
    /// The row the sort is, for the five a built-in word names, and `None` for a family, a carrier or
    /// an unsolved sort, whose facts are their element's or their declaration's.
    pub fn row(&self) -> Option<Row> {
        let name = match self {
            Sort::Int => SortName::Int,
            Sort::Rat => SortName::Rat,
            Sort::Real => SortName::Real,
            Sort::Complex => SortName::Complex,
            Sort::Any => SortName::Any,
            Sort::Set(_) | Sort::Seq(_) | Sort::Opaque(_) | Sort::Var(_) => return None,
        };
        sort::row(&name)
    }

    /// The sort a word spells: `row`'s inverse, for the five a built-in word names.
    pub fn named(word: &str) -> Option<Sort> {
        let row = sort::named(word)?;
        Some(crate::env::sort_of_name(&row.sort))
    }

    /// Whether `Real` is this sort or a sort it is built from: what only a declaration naming the
    /// sort itself lets a decision procedure read.
    pub fn has_real(&self) -> bool {
        match self {
            Sort::Real => true,
            Sort::Set(inner) | Sort::Seq(inner) => inner.has_real(),
            Sort::Int | Sort::Rat | Sort::Complex | Sort::Any | Sort::Opaque(_) | Sort::Var(_) => {
                false
            }
        }
    }

    /// Whether the sort is a number: a row with a rank. `-` subtracts on it, a sequence's empty read
    /// takes its zero from it, and `numeric` refuses a settled sort without one.
    pub fn is_number(&self) -> bool {
        self.rank().is_some()
    }

    /// Whether `<` orders the sort: a row's `ordered` bit, which is the one place the five rows say
    /// so. `numeric` refuses an unordered sort with `<`'s own words, and a primitive that states a
    /// sign asks here, so `Complex` has one answer in both.
    pub fn is_ordered(&self) -> bool {
        self.row().is_some_and(|row| row.ordered)
    }

    /// Whether Lean holds an `Inhabited` instance for the sort, so a total read at an index has a
    /// default to reach: a row's bit, and a set and a sequence build one from their element. A carrier
    /// and `Any` are `axiom`s, so `nth` at one has no default.
    pub fn inhabited(&self) -> bool {
        match self {
            Sort::Set(_) | Sort::Seq(_) => true,
            other => other.row().is_some_and(|row| row.inhabited),
        }
    }

    /// How far up the number tower a sort sits, or `None` when it is not a number.
    fn rank(&self) -> Option<u8> {
        self.row().and_then(|row| row.rank)
    }

    /// The wider of two number sorts, embedding the narrower: the one tower the rows' ranks name.
    /// `None` unless both are numbers, so a caller that must not embed keeps unifying instead.
    fn wider(&self, other: &Sort) -> Option<Sort> {
        if self.at_most(other) {
            Some(other.clone())
        } else if other.at_most(self) {
            Some(self.clone())
        } else {
            None
        }
    }

    /// Whether `self` sits at or below `other` on the tower: the narrower embeds into the wider, and
    /// two sorts off the tower do not compare.
    pub fn at_most(&self, other: &Sort) -> bool {
        match (self.rank(), other.rank()) {
            (Some(mine), Some(theirs)) => mine <= theirs,
            _ => false,
        }
    }
}

impl Display for Sort {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Int | Sort::Rat | Sort::Real | Sort::Complex | Sort::Any => {
                f.pad(self.row().expect("a named sort is one row").name)
            }
            Sort::Opaque(name) => write!(f, "{name}"),
            Sort::Set(inner) => write!(f, "Set<{inner}>"),
            Sort::Seq(inner) => write!(f, "Seq<{inner}>"),
            Sort::Var(index) => write!(f, "?{index}"),
        }
    }
}

/// Union-find over sorts, so a parameter's sort is decided by its first use, and the applications a
/// predicate parameter was applied at. A clone is a snapshot one comparison reads without minting a
/// sort the enclosing elaboration keeps.
#[derive(Clone, Default)]
pub struct Sorts {
    bindings: Vec<Option<Sort>>,
    applied: Vec<(Name, Vec<Sort>)>,
}

impl Sorts {
    /// The one door to a binding, so the table is written in one place.
    fn slot(&mut self, index: usize) -> &mut Option<Sort> {
        if index == self.bindings.len() {
            self.bindings.push(None);
        }
        &mut self.bindings[index]
    }

    /// A predicate parameter's sort is the sorts it was applied at, one entry per application: it has
    /// none of its own, and two applications may disagree without a refusal, so both are kept.
    pub fn applied(&mut self, name: &Name, sorts: Vec<Sort>) {
        self.applied.push((name.clone(), sorts));
    }

    /// The sorts each predicate parameter was applied at, in the order the walk met them.
    pub fn applications(&self) -> &[(Name, Vec<Sort>)] {
        &self.applied
    }

    /// Forget them, so one lemma's audit reads its own walk and no earlier lemma's.
    pub fn forget_applications(&mut self) {
        self.applied.clear();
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

    /// A sort with every variable inside it resolved: `find` resolves the top one, and a `Set` or a
    /// `Seq` may hold a variable a later use pinned.
    pub fn settle(&mut self, sort: &Sort) -> Sort {
        match self.find(sort) {
            Sort::Set(inner) => Sort::Set(Box::new(self.settle(&inner))),
            Sort::Seq(inner) => Sort::Seq(Box::new(self.settle(&inner))),
            other => other,
        }
    }

    /// The element sort, forcing `sort` to be a set of it. Resolved, so a caller's `has_real` sees
    /// what the element ended at and not the variable it started as.
    pub fn as_set(&mut self, sort: &Sort) -> Result<Sort, String> {
        let element = self.fresh();
        let set = Sort::Set(Box::new(element));
        self.unify(sort, &set)?;
        let set = self.find(&set);
        let Sort::Set(element) = set else {
            return Err(format!("{sort} is not a set"));
        };
        Ok(self.find(&element))
    }

    /// The element sort, forcing `sort` to be a sequence of it. Resolved, so a caller's `has_real`
    /// sees what the element ended at and not the variable it started as.
    pub fn as_seq(&mut self, sort: &Sort) -> Result<Sort, String> {
        let element = self.fresh();
        let sequence = Sort::Seq(Box::new(element));
        self.unify(sort, &sequence)?;
        let sequence = self.find(&sequence);
        let Sort::Seq(element) = sequence else {
            return Err(format!("{sort} is not a sequence"));
        };
        Ok(self.find(&element))
    }

    /// Whether two sorts could unify, without binding either: a caller that must not pin a
    /// parameter's sort asks this instead of `unify`.
    pub fn compatible(&mut self, left: &Sort, right: &Sort) -> bool {
        let left = self.find(left);
        let right = self.find(right);
        match (left, right) {
            (Sort::Var(_), _) | (_, Sort::Var(_)) => true,
            (Sort::Set(a), Sort::Set(b)) | (Sort::Seq(a), Sort::Seq(b)) => self.compatible(&a, &b),
            (a, b) => a == b,
        }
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
            (Sort::Set(a), Sort::Set(b)) | (Sort::Seq(a), Sort::Seq(b)) => self.unify(&a, &b),
            (a, b) if a == b => Ok(()),
            (a, b) => Err(format!("{a} is not {b}")),
        }
    }

    /// The sort of a number operator: the wider of its operands, with the narrower embedded. A
    /// pair that is not two numbers still unifies, so `-` keeps meaning set difference and a set
    /// never meets a number. `=` and `<` ask the same way, so the tower reaches them too.
    pub fn embed(&mut self, left: &Sort, right: &Sort) -> Result<Sort, String> {
        let left = self.find(left);
        let right = self.find(right);
        if let Some(wider) = left.wider(&right) {
            return Ok(wider);
        }
        self.unify(&left, &right)?;
        Ok(self.find(&left))
    }

    /// Force `sort` to be a number: a row with a rank. `<` asks for the ordered ones, and an unsolved
    /// sort becomes `Int`, so a bare parameter keeps the sort it always had.
    pub fn numeric(&mut self, sort: &Sort, ordered: bool) -> Result<(), String> {
        let found = self.find(sort);
        match found {
            Sort::Var(index) => {
                *self.slot(index as usize) = Some(Sort::Int);
                Ok(())
            }
            found => {
                if !found.is_number() {
                    return Err(format!("{found} is not a number"));
                }
                if ordered && !found.is_ordered() {
                    return Err(format!("{found} is not ordered"));
                }
                Ok(())
            }
        }
    }
}

/// One declaration's `nil`s: they are one instantiation of one element sort, each recorded with the
/// names in scope where it stands, so an element sort no line pins is refused rather than generalized
/// over. The one authority for that reading, in the kernel and the emitter.
#[derive(Clone, Default)]
pub struct Nils {
    held: Option<Sort>,
    each: Vec<(Sort, Scope)>,
}

impl Nils {
    /// Take a `nil` at this sequence sort, with the names in scope where it stands, and answer the
    /// element sort the declaration's `nil`s are one instantiation of.
    pub fn record(&mut self, sorts: &mut Sorts, sequence: &Sort, scope: &Scope) -> Sort {
        self.each.push((sequence.clone(), scope.clone()));
        let Sort::Seq(element) = sorts.find(sequence) else {
            return sorts.find(sequence);
        };
        self.note(sorts, &element)
    }

    /// One element sort for the declaration's `nil`s: a `nil` the elaboration never fixed takes the
    /// sort a later one did, and two that disagree keep the sorts they had.
    pub fn note(&mut self, sorts: &mut Sorts, element: &Sort) -> Sort {
        let found = sorts.find(element);
        match &self.held {
            None => self.held = Some(found.clone()),
            Some(held) => {
                if held != &found && sorts.unify(held, &found).is_err() {
                    return found;
                }
                self.held = Some(sorts.find(held));
            }
        }
        sorts.find(&found)
    }

    /// The element sort the declaration's `nil`s are one instantiation of, if it wrote one.
    pub fn element(&self) -> Option<&Sort> {
        self.held.as_ref()
    }

    /// The demand every `nil` makes: it is read at a type the declaration writes, a settled element
    /// sort or an open one a name in scope at it carries. Nothing defaults one.
    pub fn demand(&mut self, sorts: &mut Sorts) -> Result<(), String> {
        for (sequence, scope) in &self.each {
            let Sort::Seq(element) = sorts.find(sequence) else {
                continue;
            };
            let element = sorts.find(&element);
            if !matches!(element, Sort::Var(_)) || scope.carries(sorts, &element) {
                continue;
            }
            return Err(format!(
                "`nil` has no element sort pinned: `{element}` is unsolved, and no name in scope is \
                 read at it, so the `[]` it is emitted as has no `List α` to be written"
            ));
        }
        Ok(())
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

    /// How many bindings the scope holds: the depth a statement stated in it records, so a citation can
    /// tell a name it still reads from one a block has taken since.
    pub fn depth(&self) -> usize {
        self.bindings.len()
    }

    /// The depth at which `name` was bound last, or `None` when the scope binds it nowhere.
    pub fn bound_at(&self, name: &str) -> Option<usize> {
        self.bindings
            .iter()
            .rposition(|(bound, _)| bound == name)
            .map(|at| at + 1)
    }

    /// Whether a name in scope is bound at this sort, resolved: a `nil` at an open element sort is
    /// emitted at a type parameter, so one a binder carries is a type the declaration writes and one
    /// no binder carries is a statement about a sort the surface never wrote.
    pub fn carries(&self, sorts: &mut Sorts, sort: &Sort) -> bool {
        let wanted = sorts.find(sort);
        self.bindings
            .iter()
            .any(|(_, bound)| sorts.find(bound) == wanted)
    }
}

#[cfg(test)]
mod tests {
    use super::{Sort, Sorts};

    fn opaque(name: &str) -> Sort {
        Sort::Opaque(name.to_owned())
    }

    /// Two opaque sorts unify when they are the one declared carrier, and no opaque sort unifies
    /// with a sort off the tower or with another carrier.
    #[test]
    fn an_opaque_sort_unifies_with_its_own_name_only() {
        let mut sorts = Sorts::default();
        assert!(sorts.unify(&opaque("Group"), &opaque("Group")).is_ok());
        for other in [
            opaque("Ring"),
            Sort::Int,
            Sort::Any,
            Sort::Set(Box::new(opaque("Group"))),
        ] {
            let mut sorts = Sorts::default();
            assert!(
                sorts.unify(&opaque("Group"), &other).is_err(),
                "Group unified with {other}"
            );
        }
    }

    /// A carrier is not a set: the element sort comes from the set constant's `Set`, never from the
    /// carrier itself.
    #[test]
    fn an_opaque_sort_is_not_a_set() {
        let mut sorts = Sorts::default();
        assert!(sorts.as_set(&opaque("Group")).is_err());
    }

    /// `Seq` unifies structurally, nests with `Set`, and sits off the tower: it is not a number.
    #[test]
    fn a_sequence_sort_nests_and_is_not_a_number() {
        let mut sorts = Sorts::default();
        let integers = Sort::Seq(Box::new(Sort::Int));
        assert!(
            sorts
                .unify(&integers, &Sort::Seq(Box::new(Sort::Int)))
                .is_ok()
        );
        assert!(
            sorts
                .unify(&integers, &Sort::Seq(Box::new(Sort::Rat)))
                .is_err()
        );
        assert!(sorts.unify(&integers, &Sort::Int).is_err());
        assert!(sorts.numeric(&integers, false).is_err());
        let nested = Sort::Set(Box::new(integers.clone()));
        assert_eq!(sorts.as_set(&nested).expect("a set of sequences"), integers);
        assert_eq!(
            sorts.as_seq(&integers).expect("a sequence of integers"),
            Sort::Int
        );
        assert!(sorts.as_set(&integers).is_err());
    }
}
