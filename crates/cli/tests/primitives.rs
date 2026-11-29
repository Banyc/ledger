//! What the trusted base consists of: the design's tables and `ledger primitives` are one list.

mod harness;

use std::collections::BTreeMap;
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

/// The id and the kind of every table row under `heading`, read as a primitive.
fn documented(text: &str, heading: &str) -> BTreeMap<String, String> {
    let start = text
        .lines()
        .position(|line| line.starts_with(heading))
        .unwrap_or_else(|| panic!("the design has no section `{heading}`"));
    let rows: BTreeMap<String, String> = text
        .lines()
        .skip(start + 1)
        .take_while(|line| !line.starts_with('#'))
        .filter_map(|line| line.strip_prefix("| `"))
        .filter_map(|row| {
            let (id, rest) = row.split_once("` | `")?;
            let (kind, _) = rest.split_once('`')?;
            Some((id.to_owned(), kind.to_owned()))
        })
        .collect();
    assert!(!rows.is_empty(), "`{heading}` has no table row");
    rows
}

/// The ids and kinds `ledger primitives` prints, which is the enum and nothing else.
fn printed() -> BTreeMap<String, String> {
    let (code, text) = run(&["primitives"]);
    assert_eq!(code, 0, "{text}");
    let rows: BTreeMap<String, String> = text
        .lines()
        .filter_map(|line| {
            let (id, rest) = line.split_once(' ')?;
            let (kind, _) = rest
                .trim_start()
                .strip_prefix("kind: ")?
                .split_once(" reads:")?;
            Some((id.to_owned(), kind.trim_end().to_owned()))
        })
        .collect();
    assert_eq!(rows.len(), text.lines().count(), "{text}");
    rows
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
