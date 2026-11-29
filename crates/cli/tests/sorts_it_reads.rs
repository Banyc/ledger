//! The sorts a primitive reads: §2.5's third column and `Primitive::sorts()` are one list.

mod harness;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use kernel::primitives::Primitive;
use kernel::sort::Sort;

/// The heading whose table has one row per primitive id, with a "sorts it reads" column.
const SECTION: &str = "### 2.5 What the language cannot derive";

fn design() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/shape.md");
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The design's spelling of a sort: `Set<Int>` is written `Set Int` in a table cell.
fn spelled(sort: &Sort) -> String {
    match sort {
        Sort::Set(inner) => format!("Set {}", spelled(inner)),
        other => other.to_string(),
    }
}

/// A sort named in a table cell, so the design's `Set Int` and the code's `Set<Int>` are one value.
fn named(span: &str) -> Option<Sort> {
    match span {
        "Int" => Some(Sort::Int),
        "Rat" => Some(Sort::Rat),
        "Real" => Some(Sort::Real),
        "Complex" => Some(Sort::Complex),
        _ => span
            .strip_prefix("Set")
            .map(|rest| rest.trim_matches([' ', '<', '>']))
            .and_then(named)
            .map(|inner| Sort::Set(Box::new(inner))),
    }
}

/// Each §2.5 row's id and the sorts its "sorts it reads" cell names, spelled as it spells them.
/// The column names a set of sorts, so the comparison is unordered.
fn documented(text: &str) -> BTreeMap<String, BTreeSet<String>> {
    let start = text
        .lines()
        .position(|line| line.starts_with(SECTION))
        .unwrap_or_else(|| panic!("the design has no section `{SECTION}`"));
    let rows: BTreeMap<String, BTreeSet<String>> = text
        .lines()
        .skip(start + 1)
        .take_while(|line| !line.starts_with('#'))
        .filter_map(|line| line.strip_prefix("| `"))
        .filter_map(|row| {
            let (id, rest) = row.split_once("` | `")?;
            let (_, rest) = rest.split_once('`')?;
            let (cell, _) = rest.strip_prefix(" | ")?.rsplit_once(" | ")?;
            let mut sorts = BTreeSet::new();
            for span in cell.split('`').skip(1).step_by(2) {
                let sort = named(span)
                    .unwrap_or_else(|| panic!("`{id}` reads `{span}`, which is not a sort"));
                sorts.insert(spelled(&sort));
            }
            Some((id.to_owned(), sorts))
        })
        .collect();
    assert!(!rows.is_empty(), "`{SECTION}` has no table row");
    rows
}

/// The sorts `Primitive::sorts()` holds, spelled the design's way.
fn code() -> BTreeMap<String, BTreeSet<String>> {
    Primitive::ALL
        .iter()
        .map(|primitive| {
            (
                primitive.id().to_string(),
                primitive.sorts().iter().map(spelled).collect(),
            )
        })
        .collect()
}

#[test]
fn the_sorts_a_primitive_reads_are_the_documented_ones() {
    let documented = documented(&design());
    let code = code();
    assert_eq!(
        documented.keys().collect::<BTreeSet<_>>(),
        code.keys().collect::<BTreeSet<_>>(),
        "the design and the enum name different primitives"
    );
    for (id, code) in &code {
        let documented = &documented[id];
        assert_eq!(
            documented, code,
            "`{id}` reads different sorts: documented {documented:?}, code {code:?}"
        );
    }
}
