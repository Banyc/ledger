//! The sort table: one row per sort, so its spelling, the Lean type it is emitted at, its rank on the
//! number tower, whether `<` orders it, whether Lean has an `Inhabited` for it and the set constant it
//! names are written once instead of once per reader.

use crate::{SortName, Term};

/// One sort's facts: its spelling, the Lean type emitted, its tower rank (`None` when it is no number),
/// whether `<` orders it, whether Lean has an `Inhabited` for it, and the set constant it names.
#[derive(Clone)]
pub struct Row {
    pub sort: SortName,
    pub name: &'static str,
    pub lean: &'static str,
    pub rank: Option<u8>,
    pub ordered: bool,
    pub inhabited: bool,
    pub constant: Term,
}

/// Every sort a built-in word names, in tower order. `Set`, `Seq`, a declared carrier and `?n` are not
/// rows: `SortName` holds the families, and an element sort or a declaration names their facts.
pub const ROWS: [Row; 5] = [
    Row {
        sort: SortName::Int,
        name: "Int",
        lean: "ℤ",
        rank: Some(0),
        ordered: true,
        inhabited: true,
        constant: Term::Ints,
    },
    Row {
        sort: SortName::Rat,
        name: "Rat",
        lean: "ℚ",
        rank: Some(1),
        ordered: true,
        inhabited: true,
        constant: Term::Rats,
    },
    Row {
        sort: SortName::Real,
        name: "Real",
        lean: "ℝ",
        rank: Some(2),
        ordered: true,
        inhabited: true,
        constant: Term::Reals,
    },
    Row {
        sort: SortName::Complex,
        name: "Complex",
        lean: "ℂ",
        rank: Some(3),
        ordered: false,
        inhabited: true,
        constant: Term::Complexes,
    },
    Row {
        sort: SortName::Any,
        name: "Any",
        lean: "Any",
        rank: None,
        ordered: false,
        // `Any` is an `axiom` in the pin, and an axiom carries no instance.
        inhabited: false,
        constant: Term::Any,
    },
];

/// The set constant a sort names: the universe a quantifier over it ranges over. A named sort's is its
/// row's; a sort built from arguments has no row, so its form derives it — `power_set(T)` for `Set T`,
/// the sequence itself for `Seq T`, `pair_set(A, B)` for `A * B`, and a carrier's own name.
pub fn constant(sort: &SortName) -> Term {
    match sort {
        SortName::Set(inner) => Term::Power(Box::new(constant(inner))),
        SortName::Seq(inner) => Term::Seq(inner.clone()),
        SortName::Product(left, right) => {
            Term::PairSet(Box::new(constant(left)), Box::new(constant(right)))
        }
        SortName::Opaque(name) => Term::Opaque(name.clone()),
        SortName::Applied(name, args) => {
            Term::Call(name.clone(), args.iter().map(as_set).collect())
        }
        SortName::Indexed(name, args, terms) => {
            let mut written: Vec<Term> = args.iter().map(as_set).collect();
            written.extend(terms.iter().cloned());
            Term::Call(name.clone(), written)
        }
        named => row(named).expect("a named sort is one row").constant,
    }
}

/// A sort as the set term a name holds: a parameter or a declared sort is the name itself, and every
/// other sort its own constant, so `Rose(A)` is the name applied to the parameter's.
fn as_set(sort: &SortName) -> Term {
    match sort {
        SortName::Opaque(name) => Term::Var(name.clone()),
        other => constant(other),
    }
}

/// The sort whose set constant a term is: `constant`'s inverse, so the word a file writes, the term
/// the parser builds, the sort the elaboration gives it and the constant `z_in` and `data_induction`
/// require are one fact. `None` for a term no sort names.
pub fn constant_sort(term: &Term) -> Option<SortName> {
    match ROWS.iter().find(|row| row.constant == *term) {
        Some(row) => Some(row.sort.clone()),
        None => match term {
            Term::Seq(inner) => Some(SortName::Seq(inner.clone())),
            Term::Opaque(name) => Some(SortName::Opaque(name.clone())),
            Term::Power(inner) => Some(SortName::Set(Box::new(constant_sort(inner)?))),
            Term::PairSet(left, right) => Some(SortName::Product(
                Box::new(constant_sort(left)?),
                Box::new(constant_sort(right)?),
            )),
            _ => None,
        },
    }
}

/// The row a sort name is, for the sorts the table holds.
pub fn row(sort: &SortName) -> Option<Row> {
    ROWS.iter().find(|row| row.sort == *sort).cloned()
}

/// The row a word spells: `row`'s inverse for the names the table holds.
pub fn named(word: &str) -> Option<Row> {
    ROWS.iter().find(|row| row.name == word).cloned()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{ROWS, Row, constant, constant_sort, named, row};
    use crate::{SortName, Term};

    /// The sorts the registry holds: the five one row each, and the four a form builds from an
    /// argument or from two.
    fn sorts() -> Vec<SortName> {
        let mut sorts: Vec<SortName> = ROWS.iter().map(|row| row.sort.clone()).collect();
        sorts.push(SortName::Set(Box::new(SortName::Int)));
        sorts.push(SortName::Seq(Box::new(SortName::Int)));
        sorts.push(SortName::Product(
            Box::new(SortName::Int),
            Box::new(SortName::Rat),
        ));
        sorts.push(SortName::Opaque("Group".to_owned()));
        sorts
    }

    /// A named sort's constant is its row's, and `constant_sort` reads every constant back to its one
    /// sort: one mapping the statement, the parser, the elaboration and the two rules read alike.
    #[test]
    fn a_sorts_constant_is_its_rows_and_its_rows_is_its() {
        for sort in sorts() {
            let found = constant(&sort);
            assert_eq!(
                constant_sort(&found),
                Some(sort.clone()),
                "`{sort}` names `{found}`, which no longer names it"
            );
            if let Some(row) = row(&sort) {
                assert_eq!(found, row.constant, "`{sort}`'s constant is not its row's");
            }
        }
        assert_eq!(
            constant(&SortName::Int).to_string(),
            "Z",
            "`Int`'s constant is `Z`"
        );
        for row in ROWS.iter() {
            let same = ROWS
                .iter()
                .filter(|other| other.constant == row.constant)
                .count();
            assert_eq!(same, 1, "two rows name one constant: `{}`", row.constant);
        }
    }

    /// The three sorts a form builds take the constant the form derives, and nothing else: the power
    /// set of the argument's constant, the sequence of its own, the pair set of two, the carrier's
    /// name.
    #[test]
    fn a_family_constant_is_built_from_its_argument() {
        let int = Box::new(constant(&SortName::Int));
        assert_eq!(
            constant(&SortName::Set(Box::new(SortName::Int))),
            Term::Power(int)
        );
        assert_eq!(
            constant(&SortName::Seq(Box::new(SortName::Int))),
            Term::Seq(Box::new(SortName::Int))
        );
        assert_eq!(
            constant(&SortName::Product(
                Box::new(SortName::Int),
                Box::new(SortName::Rat)
            )),
            Term::PairSet(Box::new(Term::Ints), Box::new(Term::Rats))
        );
        assert_eq!(
            constant(&SortName::Opaque("Group".to_owned())),
            Term::Opaque("Group".to_owned())
        );
        assert_eq!(
            constant_sort(&Term::Empty),
            None,
            "`{{}}` is no sort's constant"
        );
        assert_eq!(
            constant_sort(&Term::Power(Box::new(Term::Empty))),
            None,
            "a power set of a set no sort names is no sort's constant"
        );
    }

    /// The row a variant is: the five the table holds, and none for the three it cannot. The match is
    /// exhaustive, so a variant added without a row is a compile error here.
    fn row_of(sort: &SortName) -> Option<Row> {
        match sort {
            SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
                Some(row(sort).expect("a sort a built-in word names is one row"))
            }
            SortName::Set(_)
            | SortName::Seq(_)
            | SortName::Product(..)
            | SortName::Opaque(_)
            | SortName::Applied(..)
            | SortName::Indexed(..) => {
                assert!(
                    row(sort).is_none(),
                    "{sort} is a family, a product or a carrier"
                );
                None
            }
        }
    }

    /// Every variant is one row or none, no two rows spell one sort, and the ranks are in tower order
    /// with no ordered sort off the tower.
    #[test]
    fn every_variant_is_one_row_or_none() {
        let mut found = Vec::new();
        for sort in &sorts() {
            if let Some(row) = row_of(sort) {
                assert_eq!(&row.sort, sort, "a row is another sort's");
                assert_eq!(named(row.name).map(|named| named.sort), Some(sort.clone()));
                found.push(row);
            }
        }
        assert_eq!(found.len(), ROWS.len(), "a row is no variant's");
        let names: BTreeSet<&str> = found.iter().map(|row| row.name).collect();
        assert_eq!(names.len(), ROWS.len(), "two rows spell one name");
        let ranks: Vec<u8> = ROWS.iter().filter_map(|row| row.rank).collect();
        assert!(ranks.is_sorted(), "the ranks are not in tower order");
        assert_eq!(ranks.len(), 4, "a sort on the tower is a number");
        for row in ROWS.iter().filter(|row| row.ordered) {
            assert!(row.rank.is_some(), "{} is ordered off the tower", row.name);
        }
    }
}
