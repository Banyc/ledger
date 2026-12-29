use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter};

use ast::sort::{self, Row};
use ast::{Name, SortName, Term};

/// A sort: a row, a carrier, a former, a declared indexed family or an unsolved variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Int,
    Rat,
    Real,
    Complex,
    Any,
    Opaque(Name),
    /// A declared sort at concrete sort arguments, or an indexed family at its sort and index tuples.
    Applied(Name, Vec<Sort>),
    Indexed(Name, Vec<Sort>, Vec<Term>),
    Set(Box<Sort>),
    Seq(Box<Sort>),
    Product(Box<Sort>, Box<Sort>),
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
            Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Product(..)
            | Sort::Opaque(_)
            | Sort::Applied(..)
            | Sort::Indexed(..)
            | Sort::Var(_) => {
                return None;
            }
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
            Sort::Product(left, right) => left.has_real() || right.has_real(),
            Sort::Int
            | Sort::Rat
            | Sort::Complex
            | Sort::Any
            | Sort::Opaque(_)
            | Sort::Applied(..)
            | Sort::Indexed(..)
            | Sort::Var(_) => false,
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
            Sort::Product(left, right) => left.inhabited() && right.inhabited(),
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
            Sort::Applied(name, _) => write!(f, "{name}"),
            Sort::Indexed(name, _, indices) => {
                let written: Vec<String> = indices.iter().map(ToString::to_string).collect();
                write!(f, "{name}[{}]", written.join(", "))
            }
            Sort::Set(inner) => write!(f, "Set<{inner}>"),
            Sort::Seq(inner) => write!(f, "Seq<{inner}>"),
            Sort::Product(left, right) => {
                write!(f, "{} * {}", product_operand(left), product_operand(right))
            }
            Sort::Var(index) => write!(f, "?{index}"),
        }
    }
}

/// Union-find over sorts: sort bindings, predicate applications, containers, refinements, term metas.
#[derive(Clone, Default)]
pub struct Sorts {
    bindings: Vec<Option<Sort>>,
    applied: Vec<(Name, Vec<Sort>)>,
    containers: std::collections::BTreeMap<Name, SortName>,
    /// Arm refinements, restored after each arm.
    refinements: Vec<(Name, Term)>,
    /// Term metavariables of value parameters: `None` unsolved, `Some(term)` bound.
    metas: std::collections::BTreeMap<Name, Option<Term>>,
    next_meta: u32,
}

impl Sorts {
    /// The declared containers in scope, each mapped to the recursive sort it is applied to when it
    /// sits under another declaration's field; the emitter reads this to write the container at that
    /// instantiation in a statement.
    pub fn set_containers(&mut self, containers: std::collections::BTreeMap<Name, SortName>) {
        self.containers = containers;
    }

    pub fn refinements(&self) -> &[(Name, Term)] {
        &self.refinements
    }

    pub fn restore_refinements(&mut self, held: Vec<(Name, Term)>) {
        self.refinements = held;
    }

    pub fn refine(&mut self, name: Name, to: Term) {
        self.refinements.push((name, to));
    }

    /// An index term with every arm refinement substituted, normalized so the constraint equation
    /// is read as the declaration states it.
    pub fn refine_index(&self, term: &Term) -> Term {
        let mut held = self.resolve_term(term);
        for (name, to) in &self.refinements {
            held = replace_index_var(&held, name, to);
        }
        normalize_index(&held)
    }

    /// A fresh term metavariable, for a value parameter a nullary constructor leaves to its use.
    pub fn fresh_term(&mut self) -> Term {
        let name = format!("@p{}", self.next_meta);
        self.next_meta += 1;
        self.metas.insert(name.clone(), None);
        Term::Var(name)
    }

    /// Whether the name is one of this table's term metavariables.
    pub fn is_meta(&self, name: &str) -> bool {
        self.metas.contains_key(name)
    }

    /// A term with every bound term metavariable replaced by its binding.
    pub fn resolve_term(&self, term: &Term) -> Term {
        match term {
            Term::Var(name) => match self.metas.get(name) {
                Some(Some(bound)) => self.resolve_term(bound),
                _ => term.clone(),
            },
            Term::Add(a, b) => Term::Add(
                Box::new(self.resolve_term(a)),
                Box::new(self.resolve_term(b)),
            ),
            Term::Sub(a, b) => Term::Sub(
                Box::new(self.resolve_term(a)),
                Box::new(self.resolve_term(b)),
            ),
            Term::Mul(a, b) => Term::Mul(
                Box::new(self.resolve_term(a)),
                Box::new(self.resolve_term(b)),
            ),
            Term::Call(name, args) => Term::Call(
                name.clone(),
                args.iter().map(|arg| self.resolve_term(arg)).collect(),
            ),
            Term::Apply(name, args) => Term::Apply(
                name.clone(),
                args.iter().map(|arg| self.resolve_term(arg)).collect(),
            ),
            other => other.clone(),
        }
    }

    /// Resolve the term metavariables inside a sort's index tuple.
    fn resolve_sort(&self, sort: Sort) -> Sort {
        match sort {
            Sort::Applied(name, arguments) => Sort::Applied(
                name,
                arguments
                    .into_iter()
                    .map(|argument| self.resolve_sort(argument))
                    .collect(),
            ),
            Sort::Indexed(name, arguments, terms) => Sort::Indexed(
                name,
                arguments
                    .into_iter()
                    .map(|argument| self.resolve_sort(argument))
                    .collect(),
                terms.iter().map(|term| self.resolve_term(term)).collect(),
            ),
            Sort::Set(inner) => Sort::Set(Box::new(self.resolve_sort(*inner))),
            Sort::Seq(inner) => Sort::Seq(Box::new(self.resolve_sort(*inner))),
            Sort::Product(left, right) => Sort::Product(
                Box::new(self.resolve_sort(*left)),
                Box::new(self.resolve_sort(*right)),
            ),
            other => other,
        }
    }

    /// Whether binding the metavariable would make it occur in the term it is bound to.
    fn meta_occurs(&self, name: &str, term: &Term) -> bool {
        match self.resolve_term(term) {
            Term::Var(held) => held == name,
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
                self.meta_occurs(name, &a) || self.meta_occurs(name, &b)
            }
            Term::Call(_, args) | Term::Apply(_, args) => {
                args.iter().any(|arg| self.meta_occurs(name, arg))
            }
            _ => false,
        }
    }

    /// Unify two index terms, binding a value parameter metavariable where one side is one.
    pub fn unify_term(&mut self, left: &Term, right: &Term) -> Result<(), String> {
        let left = self.resolve_term(left);
        let right = self.resolve_term(right);
        let left = normalize_index(&left);
        let right = normalize_index(&right);
        if index_equal(&left, &right) {
            return Ok(());
        }
        if let Some(result) = self.affine_unify(&left, &right) {
            return result;
        }
        match (&left, &right) {
            (Term::Var(name), _) if self.metas.contains_key(name) => {
                if self.meta_occurs(name, &right) {
                    return Err(format!(
                        "value parameter {name} occurs in {right}, and no binding makes a term its \
                         own part"
                    ));
                }
                self.metas.insert(name.clone(), Some(right.clone()));
                Ok(())
            }
            (_, Term::Var(name)) if self.metas.contains_key(name) => {
                if self.meta_occurs(name, &left) {
                    return Err(format!(
                        "value parameter {name} occurs in {left}, and no binding makes a term its \
                         own part"
                    ));
                }
                self.metas.insert(name.clone(), Some(left.clone()));
                Ok(())
            }
            (Term::Call(a, xs), Term::Call(b, ys)) if a == b && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.unify_term(x, y)?;
                }
                Ok(())
            }
            (Term::Add(a, b), Term::Add(c, d))
            | (Term::Sub(a, b), Term::Sub(c, d))
            | (Term::Mul(a, b), Term::Mul(c, d)) => {
                self.unify_term(a, c)?;
                self.unify_term(b, d)
            }
            _ => Err(format!("index {left} is not {right}")),
        }
    }

    /// Unify affine `Int` index terms by solving one term metavariable over the integers;
    /// a coefficient that does not divide the rest has no integer solution, and a non-affine or
    /// multi-metavariable equation falls through to the structural cases.
    fn affine_unify(&mut self, left: &Term, right: &Term) -> Option<Result<(), String>> {
        let left_affine = affine_term(left)?;
        let right_affine = affine_term(right)?;
        let difference = affine_subtract(left_affine, right_affine);
        let metas: BTreeSet<Name> = difference
            .coefficients
            .keys()
            .filter(|name| self.metas.contains_key(*name))
            .cloned()
            .collect();
        if metas.is_empty() {
            if difference.constant == 0 && difference.coefficients.is_empty() {
                return Some(Ok(()));
            }
            return Some(Err(format!("index {left} is not {right}")));
        }
        if metas.len() != 1 {
            return None;
        }
        let meta = metas.into_iter().next()?;
        let coefficient = *difference.coefficients.get(&meta)?;
        if coefficient == 0 {
            return None;
        }
        if difference.constant % coefficient != 0 {
            return Some(Err(format!("index {left} is not {right}")));
        }
        let mut solved: std::collections::BTreeMap<Name, i128> = std::collections::BTreeMap::new();
        for (name, held) in &difference.coefficients {
            if name == &meta {
                continue;
            }
            if held % coefficient != 0 {
                return Some(Err(format!("index {left} is not {right}")));
            }
            let value = -(held / coefficient);
            if value != 0 {
                solved.insert(name.clone(), value);
            }
        }
        let Some(constant) = i64::try_from(-(difference.constant / coefficient)).ok() else {
            return Some(Err(format!("index {left} is not {right}")));
        };
        let mut terms: Vec<Term> = Vec::new();
        for (name, value) in &solved {
            let Ok(value) = i64::try_from(*value) else {
                return Some(Err(format!("index {left} is not {right}")));
            };
            terms.push(if value == 1 {
                Term::Var(name.clone())
            } else {
                Term::Mul(
                    Box::new(Term::Int(value)),
                    Box::new(Term::Var(name.clone())),
                )
            });
        }
        if constant != 0 || terms.is_empty() {
            terms.push(Term::Int(constant));
        }
        let mut held = terms.remove(0);
        for term in terms {
            held = Term::Add(Box::new(held), Box::new(term));
        }
        let held = normalize_index(&held);
        if self.meta_occurs(&meta, &held) {
            return Some(Err(format!(
                "value parameter {meta} occurs in {held}, and no binding makes a term its own part"
            )));
        }
        self.metas.insert(meta, Some(held));
        Some(Ok(()))
    }

    /// Whether a term mentions one of this table's term metavariables.
    pub fn term_has_meta(&self, term: &Term) -> bool {
        match term {
            Term::Var(name) => self.metas.contains_key(name),
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
                self.term_has_meta(a) || self.term_has_meta(b)
            }
            Term::Call(_, args) | Term::Apply(_, args) => {
                args.iter().any(|arg| self.term_has_meta(arg))
            }
            _ => false,
        }
    }

    pub fn unify_terms(&mut self, left: &[Term], right: &[Term]) -> Result<(), String> {
        if left.len() != right.len() {
            return Err("term tuples differ in length".to_owned());
        }
        for (a, b) in left.iter().zip(right) {
            self.unify_term(a, b)?;
        }
        Ok(())
    }

    pub fn container(&self, name: &str) -> Option<&SortName> {
        self.containers.get(name)
    }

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
        let found = match sort {
            Sort::Var(index) => match self.slot(*index as usize).clone() {
                None => sort.clone(),
                Some(bound) => {
                    let resolved = self.find(&bound);
                    *self.slot(*index as usize) = Some(resolved.clone());
                    resolved
                }
            },
            Sort::Applied(name, arguments) => Sort::Applied(
                name.clone(),
                arguments.iter().map(|a| self.find(a)).collect(),
            ),
            Sort::Indexed(name, arguments, terms) => Sort::Indexed(
                name.clone(),
                arguments.iter().map(|a| self.find(a)).collect(),
                terms.clone(),
            ),
            other => other.clone(),
        };
        self.resolve_sort(found)
    }

    /// A sort with every variable inside it resolved: `find` resolves the top one, and a `Set`, a
    /// `Seq` or a `Product` may hold a variable a later use pinned.
    pub fn settle(&mut self, sort: &Sort) -> Sort {
        match self.find(sort) {
            Sort::Set(inner) => Sort::Set(Box::new(self.settle(&inner))),
            Sort::Seq(inner) => Sort::Seq(Box::new(self.settle(&inner))),
            Sort::Product(left, right) => {
                Sort::Product(Box::new(self.settle(&left)), Box::new(self.settle(&right)))
            }
            Sort::Applied(name, arguments) => Sort::Applied(
                name,
                arguments
                    .iter()
                    .map(|argument| self.settle(argument))
                    .collect(),
            ),
            Sort::Indexed(name, arguments, terms) => Sort::Indexed(
                name,
                arguments
                    .iter()
                    .map(|argument| self.settle(argument))
                    .collect(),
                terms.iter().map(|term| self.resolve_term(term)).collect(),
            ),
            other => self.resolve_sort(other),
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
        match (left.clone(), right.clone()) {
            (Sort::Var(_), _) | (_, Sort::Var(_)) => true,
            (Sort::Set(a), Sort::Set(b)) | (Sort::Seq(a), Sort::Seq(b)) => self.compatible(&a, &b),
            (Sort::Product(a, b), Sort::Product(c, d)) => {
                self.compatible(&a, &c) && self.compatible(&b, &d)
            }
            (Sort::Opaque(name), Sort::Applied(other, _))
            | (Sort::Applied(other, _), Sort::Opaque(name))
                if name == other =>
            {
                true
            }
            (Sort::Applied(a, x), Sort::Applied(b, y)) => {
                a == b
                    && x.len() == y.len()
                    && x.iter()
                        .zip(&y)
                        .all(|(left, right)| self.compatible(left, right))
            }
            (Sort::Indexed(a, xa, x), Sort::Indexed(b, xb, y)) => {
                a == b
                    && xa.len() == xb.len()
                    && xa
                        .iter()
                        .zip(&xb)
                        .all(|(left, right)| self.compatible(left, right))
                    && x.len() == y.len()
                    && x.iter().zip(&y).all(|(left, right)| {
                        let left = self.resolve_term(left);
                        let right = self.resolve_term(right);
                        index_equal(&self.refine_index(&left), &self.refine_index(&right))
                    })
            }
            (a, b) => a == b,
        }
    }

    pub fn unify(&mut self, left: &Sort, right: &Sort) -> Result<(), String> {
        let left = self.find(left);
        let right = self.find(right);
        match (left.clone(), right.clone()) {
            (Sort::Var(a), Sort::Var(b)) if a == b => Ok(()),
            (Sort::Var(index), other) | (other, Sort::Var(index)) => self.bind(index, &other),
            (Sort::Set(a), Sort::Set(b)) | (Sort::Seq(a), Sort::Seq(b)) => self.unify(&a, &b),
            (Sort::Product(a, b), Sort::Product(c, d)) => {
                self.unify(&a, &c)?;
                self.unify(&b, &d)
            }
            (Sort::Opaque(name), Sort::Applied(other, _))
            | (Sort::Applied(other, _), Sort::Opaque(name))
                if name == other =>
            {
                Ok(())
            }
            (Sort::Applied(a, x), Sort::Applied(b, y)) if a == b && x.len() == y.len() => {
                for (left_arg, right_arg) in x.iter().zip(&y) {
                    self.unify(left_arg, right_arg)?;
                }
                Ok(())
            }
            (Sort::Indexed(a, xa, x), Sort::Indexed(b, xb, y))
                if a == b && xa.len() == xb.len() && x.len() == y.len() =>
            {
                for (left_arg, right_arg) in xa.iter().zip(&xb) {
                    self.unify(left_arg, right_arg)?;
                }
                let refined_x: Vec<Term> = x.iter().map(|term| self.refine_index(term)).collect();
                let refined_y: Vec<Term> = y.iter().map(|term| self.refine_index(term)).collect();
                self.unify_terms(&refined_x, &refined_y)
                    .map_err(|_| format!("{} is not {}", left, right))
            }
            (a, b) if a == b => Ok(()),
            (a, b) => Err(format!("{a} is not {b}")),
        }
    }

    /// Bind a variable, refusing one that reaches itself through a constructor: `find` and `Display`
    /// do not survive `?n = Set ?n`, so the occurs check is the refusal and not a stack overflow.
    fn bind(&mut self, index: u32, to: &Sort) -> Result<(), String> {
        let variable = Sort::Var(index);
        if occurs(self, &variable, to) {
            return Err(format!(
                "{variable} occurs in {to}, and no binding makes a sort its own part"
            ));
        }
        *self.slot(index as usize) = Some(to.clone());
        Ok(())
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

/// Whether two index terms are the same index: constant arithmetic over integer literals folds, so
/// `0 + 1` and `1` are one index and a `match`-free constructor application unifies with a literal.
pub fn index_equal(left: &Term, right: &Term) -> bool {
    let left = normalize_index(left);
    let right = normalize_index(right);
    if left == right {
        return true;
    }
    let (Some(left), Some(right)) = (affine_term(&left), affine_term(&right)) else {
        return false;
    };
    if left.constant != right.constant {
        return false;
    }
    let mut difference = left.coefficients;
    for (name, coefficient) in right.coefficients {
        *difference.entry(name).or_insert(0) -= coefficient;
    }
    difference.values().all(|coefficient| *coefficient == 0)
}

/// An affine reading of an `Int` index term: coefficients by variable and a constant.
struct AffineTerm {
    coefficients: std::collections::BTreeMap<Name, i128>,
    constant: i128,
}

fn affine_term(term: &Term) -> Option<AffineTerm> {
    Some(match term {
        Term::Int(value) => AffineTerm {
            coefficients: std::collections::BTreeMap::new(),
            constant: i128::from(*value),
        },
        Term::Var(name) => AffineTerm {
            coefficients: [(name.clone(), 1)].into_iter().collect(),
            constant: 0,
        },
        Term::Add(a, b) => {
            let a = affine_term(a)?;
            let b = affine_term(b)?;
            let mut coefficients = a.coefficients;
            for (name, coefficient) in b.coefficients {
                *coefficients.entry(name).or_insert(0) += coefficient;
            }
            AffineTerm {
                coefficients,
                constant: a.constant.checked_add(b.constant)?,
            }
        }
        Term::Sub(a, b) => {
            let a = affine_term(a)?;
            let b = affine_term(b)?;
            let mut coefficients = a.coefficients;
            for (name, coefficient) in b.coefficients {
                *coefficients.entry(name).or_insert(0) -= coefficient;
            }
            AffineTerm {
                coefficients,
                constant: a.constant.checked_sub(b.constant)?,
            }
        }
        Term::Mul(a, b) => {
            let a = affine_term(a)?;
            let b = affine_term(b)?;
            let a_variable = a.coefficients.values().any(|coefficient| *coefficient != 0);
            let b_variable = b.coefficients.values().any(|coefficient| *coefficient != 0);
            if a_variable && b_variable {
                return None;
            }
            if a_variable {
                AffineTerm {
                    coefficients: a
                        .coefficients
                        .into_iter()
                        .filter_map(|(name, coefficient)| {
                            coefficient
                                .checked_mul(b.constant)
                                .map(|value| (name, value))
                        })
                        .collect(),
                    constant: 0,
                }
            } else if b_variable {
                AffineTerm {
                    coefficients: b
                        .coefficients
                        .into_iter()
                        .filter_map(|(name, coefficient)| {
                            coefficient
                                .checked_mul(a.constant)
                                .map(|value| (name, value))
                        })
                        .collect(),
                    constant: 0,
                }
            } else {
                AffineTerm {
                    coefficients: std::collections::BTreeMap::new(),
                    constant: a.constant.checked_mul(b.constant)?,
                }
            }
        }
        _ => return None,
    })
}

/// The difference of two affine forms, the one place its coefficients and constant are written.
fn affine_subtract(mut left: AffineTerm, right: AffineTerm) -> AffineTerm {
    for (name, coefficient) in right.coefficients {
        *left.coefficients.entry(name).or_insert(0) -= coefficient;
    }
    left.coefficients.retain(|_, coefficient| *coefficient != 0);
    left.constant -= right.constant;
    left
}

/// Whether two affine `Int` index terms have no integer solution: the linear Diophantine equation
/// `left = right` is solvable exactly when the gcd of its variable coefficients divides its
/// constant. A non-affine term is not decided here, so it stays reachable.
pub fn affine_conflict(left: &Term, right: &Term) -> bool {
    let (Some(left), Some(right)) = (affine_term(left), affine_term(right)) else {
        return false;
    };
    let difference = affine_subtract(left, right);
    let mut gcd = 0i128;
    for coefficient in difference.coefficients.values() {
        if *coefficient == 0 {
            continue;
        }
        let mut a = gcd.abs();
        let mut b = coefficient.abs();
        while b != 0 {
            let remainder = a % b;
            a = b;
            b = remainder;
        }
        gcd = a;
    }
    if gcd == 0 {
        return difference.constant != 0;
    }
    difference.constant % gcd != 0
}

/// One variable in an index term replaced by a term, for an arm's refinement.
pub(crate) fn replace_index_var(term: &Term, hole: &str, to: &Term) -> Term {
    match term {
        Term::Var(name) if name == hole => to.clone(),
        Term::Var(_) => term.clone(),
        Term::Add(a, b) => Term::Add(
            replace_index_var(a, hole, to).boxed(),
            replace_index_var(b, hole, to).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            replace_index_var(a, hole, to).boxed(),
            replace_index_var(b, hole, to).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            replace_index_var(a, hole, to).boxed(),
            replace_index_var(b, hole, to).boxed(),
        ),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| replace_index_var(arg, hole, to))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| replace_index_var(arg, hole, to))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Fold integer `+`, `-` and `*` on literals in an index term, leaving variables and other terms.
pub fn normalize_index(term: &Term) -> Term {
    match term {
        Term::Add(a, b) => match (normalize_index(a), normalize_index(b)) {
            (Term::Int(x), Term::Int(y)) => Term::Int(x.saturating_add(y)),
            (x, y) => Term::Add(Box::new(x), Box::new(y)),
        },
        Term::Sub(a, b) => match (normalize_index(a), normalize_index(b)) {
            (Term::Int(x), Term::Int(y)) => Term::Int(x.saturating_sub(y)),
            (x, y) => Term::Sub(Box::new(x), Box::new(y)),
        },
        Term::Mul(a, b) => match (normalize_index(a), normalize_index(b)) {
            (Term::Int(x), Term::Int(y)) => Term::Int(x.saturating_mul(y)),
            (x, y) => Term::Mul(Box::new(x), Box::new(y)),
        },
        Term::Call(name, args) => {
            Term::Call(name.clone(), args.iter().map(normalize_index).collect())
        }
        other => other.clone(),
    }
}

/// Whether `variable` is reachable from `sort` through the constructors, which is what makes a binding
/// a cycle: `?n` in `?n`, in `Set ?n` or in `?n * Int`.
fn occurs(sorts: &mut Sorts, variable: &Sort, sort: &Sort) -> bool {
    match sorts.find(sort) {
        Sort::Set(inner) | Sort::Seq(inner) => occurs(sorts, variable, &inner),
        Sort::Product(left, right) => {
            occurs(sorts, variable, &left) || occurs(sorts, variable, &right)
        }
        Sort::Applied(_, arguments) | Sort::Indexed(_, arguments, _) => arguments
            .iter()
            .any(|argument| occurs(sorts, variable, argument)),
        found => found == *variable,
    }
}

/// A product sort's operand, in parentheses where it is itself a product: `*` nests to the right, so
/// a printed operand in parentheses reads back as the tree it was printed from.
fn product_operand(sort: &Sort) -> String {
    match sort {
        Sort::Product(..) => format!("({sort})"),
        other => other.to_string(),
    }
}

/// Whether a `cons` head writes the `[]` a `nil` is: Lean reads the element type of a bare `[]` off
/// the term around it, and the `cons` is the one term that writes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    Yes,
    No,
}

/// One declaration's `nil`s: they are one instantiation of one element sort, each recorded with the
/// names in scope where it stands, so an element sort no line pins is refused rather than generalized
/// over. The one authority for that reading, in the kernel and the emitter.
#[derive(Clone, Default)]
pub struct Nils {
    held: Option<Sort>,
    each: Vec<(Sort, Scope, Written)>,
}

impl Nils {
    /// Take a `nil` at this sequence sort, with the names in scope where it stands and whether a
    /// `cons` head writes it, and answer the element sort the declaration's `nil`s are one
    /// instantiation of.
    pub fn record(
        &mut self,
        sorts: &mut Sorts,
        sequence: &Sort,
        scope: &Scope,
        written: Written,
    ) -> Sort {
        self.each.push((sequence.clone(), scope.clone(), written));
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
    /// sort or one a `cons` head writes beside it. Nothing defaults one.
    pub fn demand(&mut self, sorts: &mut Sorts) -> Result<(), String> {
        for (sequence, _, written) in &self.each {
            let Sort::Seq(element) = sorts.find(sequence) else {
                continue;
            };
            let element = sorts.find(&element);
            if !matches!(element, Sort::Var(_)) || *written == Written::Yes {
                continue;
            }
            return Err(format!(
                "`nil` has no element sort pinned: `{element}` is unsolved, and no `cons` head writes \
                 the `[]` Lean reads it at"
            ));
        }
        Ok(())
    }
}

/// The names in scope, the sort of each, and the value a `let` binder stands for.
#[derive(Clone, Default)]
pub struct Scope {
    bindings: Vec<(Name, Sort)>,
    values: Vec<(Name, Term)>,
}

impl Scope {
    pub fn bind(&mut self, name: Name, sort: Sort) {
        self.values.retain(|(bound, _)| bound != &name);
        self.bindings.push((name, sort));
    }

    /// Bind a `let` binder with the term it stands for, so a `match` scrutinee reads through it.
    pub fn bind_value(&mut self, name: Name, sort: Sort, value: Term) {
        self.bind(name.clone(), sort);
        self.values.push((name, value));
    }

    pub fn sort(&self, name: &str) -> Option<&Sort> {
        self.bindings
            .iter()
            .rev()
            .find(|(bound, _)| bound == name)
            .map(|(_, sort)| sort)
    }

    pub fn value(&self, name: &str) -> Option<&Term> {
        self.values
            .iter()
            .rev()
            .find(|(bound, _)| bound == name)
            .map(|(_, value)| value)
    }

    pub fn names(&self) -> BTreeSet<Name> {
        self.bindings.iter().map(|(name, _)| name.clone()).collect()
    }

    pub fn bindings(&self) -> &[(Name, Sort)] {
        &self.bindings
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

    /// A variable that reaches itself through a constructor is refused rather than bound: `find`
    /// and `Display` do not survive the cycle, so `unify` refuses `?n` against `Set ?n` and against
    /// `?n * Int` with a message.
    #[test]
    fn a_variable_that_reaches_itself_is_refused() {
        /// A constructor with one hole, and where the hole sits.
        type Cycle = fn(Sort) -> Sort;
        let cycles: [(&str, Cycle); 3] = [
            ("Set", |inner| Sort::Set(Box::new(inner))),
            ("the first operand", |inner| {
                Sort::Product(Box::new(inner), Box::new(Sort::Int))
            }),
            ("the second operand", |inner| {
                Sort::Product(Box::new(Sort::Rat), Box::new(inner))
            }),
        ];
        for (position, build) in cycles {
            let mut sorts = Sorts::default();
            let variable = sorts.fresh();
            let cyclic = build(variable.clone());
            let refused = sorts
                .unify(&variable, &cyclic)
                .expect_err("the occurs check refused the cycle");
            assert!(
                refused.contains(&format!("{variable} occurs in {cyclic}")),
                "{position}: {refused}"
            );
            assert_eq!(
                sorts.find(&variable),
                variable,
                "{position}: the variable was bound to its own part"
            );
        }
    }

    /// `A * B` is one sort: it unifies its two components in order, nests to the right, is inhabited
    /// when both components are, holds `Real` on either side, and is not a number.
    #[test]
    fn a_product_sort_unifies_its_two_components() {
        let mut sorts = Sorts::default();
        let pair = || Sort::Product(Box::new(Sort::Int), Box::new(Sort::Rat));
        assert!(sorts.unify(&pair(), &pair()).is_ok());
        assert!(
            sorts
                .unify(
                    &pair(),
                    &Sort::Product(Box::new(Sort::Rat), Box::new(Sort::Int))
                )
                .is_err()
        );
        assert!(sorts.numeric(&pair(), false).is_err());
        assert!(!pair().has_real());
        assert!(
            Sort::Product(Box::new(Sort::Int), Box::new(Sort::Real)).has_real(),
            "a product holds `Real` on either side"
        );
        assert!(pair().inhabited());
        assert!(
            !Sort::Product(Box::new(Sort::Int), Box::new(Sort::Any)).inhabited(),
            "a product is inhabited when both components are"
        );
        assert_eq!(
            Sort::Product(Box::new(pair()), Box::new(Sort::Int)).to_string(),
            "(Int * Rat) * Int"
        );
        assert_eq!(
            Sort::Product(Box::new(Sort::Int), Box::new(pair())).to_string(),
            "Int * (Int * Rat)"
        );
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
