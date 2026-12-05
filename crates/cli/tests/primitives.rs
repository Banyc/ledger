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
fn a_file_adds_the_symbols_it_declares_to_the_enum() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/std/trusted/symbol.ledger")
        .display()
        .to_string();
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let symbol = text
        .lines()
        .find(|line| line.starts_with("zeta"))
        .unwrap_or_else(|| panic!("the declared symbol is missing: {text}"));
    assert!(symbol.contains("kind: symbol"), "{symbol}");
    assert!(symbol.contains("reads: Complex, Complex"), "{symbol}");
    assert_eq!(
        text.lines()
            .filter(|line| line.contains("kind: decision") || line.contains("kind: axiom"))
            .count(),
        5,
        "{text}"
    );
}

#[test]
fn a_file_adds_the_imports_it_declares_to_the_enum() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/std/trusted/import.ledger")
        .display()
        .to_string();
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let imported = text
        .lines()
        .find(|line| line.starts_with("Euler_product"))
        .unwrap_or_else(|| panic!("the declared import is missing: {text}"));
    assert!(imported.contains("kind: imported"), "{imported}");
    assert!(imported.contains("reads: nothing"), "{imported}");
}

#[test]
fn a_file_adds_the_predicates_it_declares_to_the_enum() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/std/trusted/predicate.ledger")
        .display()
        .to_string();
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let predicate = text
        .lines()
        .find(|line| line.starts_with("Short"))
        .unwrap_or_else(|| panic!("the declared predicate is missing: {text}"));
    assert!(predicate.contains("kind: symbol"), "{predicate}");
    assert!(predicate.contains("reads: Complex"), "{predicate}");
    let nullary = text
        .lines()
        .find(|line| line.starts_with("Rh"))
        .unwrap_or_else(|| panic!("the nullary predicate is missing: {text}"));
    assert!(nullary.contains("kind: symbol"), "{nullary}");
    assert!(nullary.contains("reads: nothing"), "{nullary}");
}

#[test]
fn a_file_adds_the_carriers_it_declares_to_the_enum() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/std/trusted/opaque_carrier.ledger")
        .display()
        .to_string();
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let carrier = text
        .lines()
        .find(|line| line.starts_with("Group"))
        .unwrap_or_else(|| panic!("the declared carrier is missing: {text}"));
    assert!(carrier.contains("kind: opaque"), "{carrier}");
    assert!(carrier.contains("reads: Set<Group>"), "{carrier}");
}

#[test]
fn a_file_adds_the_axioms_it_declares_to_the_enum() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/axiom.ledger")
        .display()
        .to_string();
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let axiom = text
        .lines()
        .find(|line| line.starts_with("Short_holds"))
        .unwrap_or_else(|| panic!("the declared axiom is missing: {text}"));
    assert!(axiom.contains("kind: axiom"), "{axiom}");
    assert!(axiom.contains("reads: nothing"), "{axiom}");
}

#[test]
fn the_registry_alone_holds_no_symbol() {
    let (code, text) = run(&["primitives"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("kind: symbol"), "{text}");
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
