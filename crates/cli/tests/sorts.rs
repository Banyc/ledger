//! The design's sort table: §2.1 lists one row per sort, and the rows are `ast::sort::ROWS`.

use std::collections::BTreeMap;
use std::path::Path;

use ast::sort::ROWS;

/// The heading whose table has one row per sort, with the ordering in the same cell.
const SECTION: &str = "### 2.1 Sorts";

/// The §2.1 rows that are no registry row: a declared carrier, the two families, the product and
/// `?n`, whose facts an element sort or a declaration names.
const DERIVED: [&str; 5] = ["G", "Set T", "Seq T", "T * U", "?n"];

fn design() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/shape.md");
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// Each §2.1 row: the sort's spelling, and the cell that says what it denotes.
fn table(text: &str) -> BTreeMap<String, String> {
    let start = text
        .lines()
        .position(|line| line.starts_with(SECTION))
        .unwrap_or_else(|| panic!("the design has no section `{SECTION}`"));
    text.lines()
        .skip(start + 1)
        .take_while(|line| !line.starts_with('#'))
        .filter_map(|line| line.strip_prefix("| `"))
        .filter_map(|row| {
            let (name, cell) = row.split_once("` | ")?;
            Some((name.to_owned(), cell.trim_end_matches(" |").to_owned()))
        })
        .collect()
}

/// Whether the cell calls its sort ordered: `not ordered` and `unordered` are the two ways §2.1 says
/// it does not.
fn ordered(cell: &str) -> bool {
    !(cell.contains("not ordered") || cell.contains("unordered"))
}

/// The table's sorts are the rows, the row's ordering wording is the table's, and the four derived
/// rows are the only sorts besides them, so a sort cannot enter one list and not the other.
#[test]
fn the_designs_sort_table_is_the_registrys() {
    let table = table(&design());
    for row in ROWS.iter() {
        let cell = table
            .get(row.name)
            .unwrap_or_else(|| panic!("§2.1 has no row for `{}`", row.name));
        assert_eq!(ordered(cell), row.ordered, "`{}`: {cell}", row.name);
    }
    for name in table.keys() {
        assert!(
            ROWS.iter().any(|row| row.name == name) || DERIVED.contains(&name.as_str()),
            "§2.1 lists `{name}`, which is no row and no family"
        );
    }
    for name in DERIVED {
        assert!(table.contains_key(name), "§2.1 has no row for `{name}`");
    }
}
