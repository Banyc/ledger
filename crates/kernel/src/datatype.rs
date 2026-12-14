//! The declared inductive sorts: the `data` declarations a replay accepted, keyed by the sort's name
//! and by each constructor's term name, so the three rules that decide a sort read the declaration and
//! not a name. `docs/shape.md` §2.4 state what they mean and what they trust.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Clauses, Data, Field, Name, SortName, Term};

/// Every declared inductive sort, and the datatype each constructor term belongs to.
#[derive(Default)]
pub struct Datatypes {
    sorts: BTreeMap<Name, Data>,
    /// Each constructor's term name, and the sort it constructs and the clause that writes it.
    constructors: BTreeMap<Name, (Name, usize)>,
    /// Every sort parameter a declaration names.
    parameters: BTreeSet<Name>,
}

impl Datatypes {
    /// Record one declaration. A sort and a constructor term each name one declaration, so a name the
    /// registry already holds is refused rather than shadowed.
    pub fn declare(&mut self, data: &Data) -> Result<(), String> {
        let data = &shadowed(data);
        data.refusal()?;
        if self.sorts.contains_key(&data.name) {
            return Err(format!(
                "{} is declared twice, and a declared sort is one declaration",
                data.name
            ));
        }
        for constructor in &data.constructors {
            let name = data.term_name(constructor);
            if let Some((held, _)) = self.constructors.get(&name) {
                return Err(format!(
                    "{} is a constructor of {held} and of {}, and a term name is one constructor",
                    name, data.name
                ));
            }
        }
        for (index, constructor) in data.constructors.iter().enumerate() {
            self.constructors
                .insert(data.term_name(constructor), (data.name.clone(), index));
        }
        self.sorts.insert(data.name.clone(), data.clone());
        self.parameters.extend(data.params.iter().cloned());
        Ok(())
    }

    /// Whether the name is a sort parameter of a declared sort.
    pub fn parameter(&self, name: &str) -> bool {
        self.parameters.contains(name)
    }

    /// Whether the name is a declared sort's or one of its constructors', so no declaration takes it.
    pub fn declares(&self, name: &str) -> bool {
        self.sorts.contains_key(name) || self.constructors.contains_key(name)
    }

    /// The sort a declaration writes, when one does.
    pub fn sort(&self, name: &str) -> Option<&Data> {
        self.sorts.get(name)
    }

    /// The clauses a `match` on a sort reads: a declared sort's constructors, the built-in sequence's
    /// two at the element sort, or the integer's two, which is the order `Induction` reads. `None` for
    /// a sort no arm can be written for.
    pub fn clauses(&self, sort: &SortName) -> Option<Clauses> {
        match sort {
            SortName::Opaque(name) => self.sorts.get(name).map(Clauses::declared),
            SortName::Seq(element) => Some(Clauses::sequence((**element).clone())),
            SortName::Int => Some(Clauses::Integer),
            _ => None,
        }
    }

    /// The sort a constructor term constructs, and the clause that writes it.
    pub fn constructor(&self, name: &str) -> Option<(&Data, usize)> {
        let (sort, index) = self.constructors.get(name)?;
        Some((self.sorts.get(sort)?, *index))
    }

    /// The sort a term names, when the term is a written sort name: `Tree` is `Term::Var` because the
    /// surface writes a sort as it writes a set, and `Term::Opaque` when a declaration's own name is a
    /// carrier. Nothing else names a sort.
    pub fn named(term: &Term) -> Option<&Name> {
        match term {
            Term::Var(name) | Term::Opaque(name) => Some(name),
            _ => None,
        }
    }
}

/// A constructor's term: the constructor name, and the fields' terms in the order the declaration
/// writes them. A constructor of no fields takes no argument, so it is the name alone.
pub fn constructor_term(data: &Data, index: usize, fields: Vec<Term>) -> Term {
    data.applied(index, fields)
}

/// The set a field's binder ranges over, as the surface writes it: a sort a name holds is the set that
/// name is, and every other sort its own constant. The declared sort and a parameter are both names,
/// which is why the induction principle quantifies a field over `Tree` and `A` and not over a coding.
pub fn field_set(field: &Field) -> Term {
    match &field.sort {
        SortName::Opaque(name) => Term::Var(name.clone()),
        other => ast::sort::constant(other),
    }
}

/// A declaration with its own name shadowing every other name in its clause list, so a field of
/// `data Seq(A)` that writes `Seq(A)` is the sort being declared. The kernel and the emitter both read
/// this, so a field's sort is one fact; a field already written as that name stays as it is.
pub fn shadowed(data: &Data) -> Data {
    let mut declared = data.clone();
    for constructor in &mut declared.constructors {
        for field in &mut constructor.fields {
            if field.sort.written_name() != Some(data.name.as_str()) {
                continue;
            }
            let arguments = match &field.sort {
                SortName::Opaque(_) => continue,
                SortName::Seq(inner) | SortName::Set(inner) => vec![inner.to_string()],
                _ => field.arguments.clone(),
            };
            field.sort = SortName::Opaque(data.name.clone());
            field.arguments = arguments;
        }
    }
    declared
}
