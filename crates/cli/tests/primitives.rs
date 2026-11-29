//! What the trusted base consists of: the design's tables and `ledger primitives` are one list.

mod harness;

use std::collections::BTreeSet;
use std::path::Path;

use harness::run;

/// The two tables that must have one row per primitive id and no others.
const TABLES: [&str; 2] = [
    "### 2.5 What the language cannot derive",
    "## 10. Soundness",
];

fn design() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/shape.md");
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The first column of every table row under `heading`, read as a primitive id.
fn documented(text: &str, heading: &str) -> BTreeSet<String> {
    let start = text
        .lines()
        .position(|line| line.starts_with(heading))
        .unwrap_or_else(|| panic!("the design has no section `{heading}`"));
    let ids: BTreeSet<String> = text
        .lines()
        .skip(start + 1)
        .take_while(|line| !line.starts_with('#'))
        .filter_map(|line| line.strip_prefix("| `"))
        .filter_map(|row| row.split('`').next())
        .map(ToOwned::to_owned)
        .collect();
    assert!(!ids.is_empty(), "`{heading}` has no table row");
    ids
}

/// The ids `ledger primitives` prints, which is the enum and nothing else.
fn printed() -> BTreeSet<String> {
    let (code, text) = run(&["primitives"]);
    assert_eq!(code, 0, "{text}");
    let ids: BTreeSet<String> = text
        .lines()
        .filter_map(|line| line.split_whitespace().next())
        .map(ToOwned::to_owned)
        .collect();
    assert!(!ids.is_empty(), "{text}");
    ids
}

#[test]
fn the_printed_registry_is_the_documented_trusted_base() {
    let text = design();
    let printed = printed();
    for heading in TABLES {
        let documented = documented(&text, heading);
        assert_eq!(
            documented, printed,
            "the table under `{heading}` and `ledger primitives` disagree: \
             documented {documented:?}, printed {printed:?}"
        );
    }
}
