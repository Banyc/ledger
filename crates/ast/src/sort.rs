//! The sort table: one row per sort, so its spelling, the Lean type it is emitted at, its rank on the
//! number tower and whether `<` orders it are written once instead of once per reader.

use crate::SortName;

/// One sort's facts: its spelling, the Lean type emitted, its tower rank (`None` when it is no number),
/// whether `<` orders it. `row` looks one up by sort and `named` by its word; a reader of a spelling, a
/// Lean type, a rank or an ordered bit reads them here, so no second copy states one.
#[derive(Clone)]
pub struct Row {
    pub sort: SortName,
    pub name: &'static str,
    pub lean: &'static str,
    pub rank: Option<u8>,
    pub ordered: bool,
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
    },
    Row {
        sort: SortName::Rat,
        name: "Rat",
        lean: "ℚ",
        rank: Some(1),
        ordered: true,
    },
    Row {
        sort: SortName::Real,
        name: "Real",
        lean: "ℝ",
        rank: Some(2),
        ordered: true,
    },
    Row {
        sort: SortName::Complex,
        name: "Complex",
        lean: "ℂ",
        rank: Some(3),
        ordered: false,
    },
    Row {
        sort: SortName::Any,
        name: "Any",
        lean: "Any",
        rank: None,
        ordered: false,
    },
];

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

    use super::{ROWS, Row, named, row};
    use crate::SortName;

    /// The row a variant is: the five the table holds, and none for the three it cannot. The match is
    /// exhaustive, so a variant added without a row is a compile error here.
    fn row_of(sort: &SortName) -> Option<Row> {
        match sort {
            SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
                Some(row(sort).expect("a sort a built-in word names is one row"))
            }
            SortName::Set(_) | SortName::Seq(_) | SortName::Opaque(_) => {
                assert!(
                    row(sort).is_none(),
                    "{sort} is a family, a carrier or a variable"
                );
                None
            }
        }
    }

    /// Every variant is one row or none, no two rows spell one sort, and the ranks are in tower order
    /// with no ordered sort off the tower.
    #[test]
    fn every_variant_is_one_row_or_none() {
        let variants = [
            SortName::Int,
            SortName::Rat,
            SortName::Real,
            SortName::Complex,
            SortName::Any,
            SortName::Set(Box::new(SortName::Int)),
            SortName::Seq(Box::new(SortName::Int)),
            SortName::Opaque("Group".to_owned()),
        ];
        let mut found = Vec::new();
        for sort in &variants {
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
