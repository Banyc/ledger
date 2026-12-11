//! The fixtures about the language itself: names, scoping, order, and definitions.

mod harness;

use harness::{fixtures, library, run};

/// The one fixture that declares a symbol, which its kind makes trusted.
fn symbol_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("std/trusted/symbol.ledger"))
        .expect("tests/machinery/std/trusted holds the symbol fixture")
}

/// The one fixture that imports a claim, which its kind makes trusted.
fn import_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("std/trusted/import.ledger"))
        .expect("tests/machinery/std/trusted holds the import fixture")
}

/// The one fixture that declares a predicate, which its kind makes trusted.
fn predicate_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("std/trusted/predicate.ledger"))
        .expect("tests/machinery/std/trusted holds the predicate fixture")
}

/// The shown text is read again under a directory that may declare what it declares, so a
/// declaration survives printing it.
fn round_trip(shown: &str, name: &str) -> String {
    let scratch = std::env::temp_dir().join(format!("ledger-{name}-{}", std::process::id()));
    let directory = scratch.join("std/trusted");
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let written = directory.join(format!("{name}.ledger"));
    std::fs::write(&written, shown).expect("the shown text is written");
    let (code, text) = run(&["check", &written.display().to_string()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 0, "{text}");
    text
}

#[test]
fn every_machinery_fixture_checks() {
    for file in fixtures("machinery") {
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 0, "{text}");
    }
}

/// The library is one tree: every module is a directory with a `mod.ledger`, reached from the root.
#[test]
fn the_library_is_one_tree() {
    let root = library("main.ledger");
    let (code, text) = run(&["structure", &root]);
    assert_eq!(code, 0, "{text}");
    for module in [
        "crate::order = order/mod.ledger",
        "crate::rational = rational/mod.ledger",
        "crate::real = real/mod.ledger",
    ] {
        assert!(text.contains(module), "{module} is reached: {text}");
    }
}

/// An example is checked like a lemma, and its generated name cannot be spelled by the surface, so
/// nothing can cite it.
#[test]
fn an_example_is_checked_like_a_lemma() {
    let file = harness::tree("machinery/example.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("3 checked, 0 refused"), "{text}");
    assert!(text.contains("ok   lemma example?"), "{text}");
}

#[test]
fn a_symbol_application_is_a_term_and_prints_back() {
    let file = symbol_fixture();
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   symbol zeta"), "{text}");
    assert!(text.contains("0 refused"), "{text}");

    let (code, shown) = run(&["show", &file]);
    assert_eq!(code, 0, "{shown}");

    // The shown text is read again, so the application round-trips through the printer as a term
    // and the declaration survives printing it.
    let text = round_trip(&shown, "symbol");
    assert!(text.contains("ok   symbol zeta"), "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

#[test]
fn an_import_prints_its_source_and_prints_back() {
    let file = import_fixture();
    let (code, shown) = run(&["show", &file]);
    assert_eq!(code, 0, "{shown}");
    assert!(
        shown.contains("  source: lean:Init.Data.Int.Basic.zero_lt_one\n"),
        "{shown}"
    );
    let text = round_trip(&shown, "import");
    assert!(text.contains("ok   lemma The_import_is_cited"), "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

#[test]
fn a_predicate_application_is_a_statement_and_prints_back() {
    let file = predicate_fixture();
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   symbol Short"), "{text}");
    assert!(text.contains("0 refused"), "{text}");

    let (code, shown) = run(&["show", &file]);
    assert_eq!(code, 0, "{shown}");
    assert!(shown.contains("predicate Short : Complex\n"), "{shown}");
    assert!(shown.contains("predicate Rh\n"), "{shown}");

    // The shown text is read again under a directory that may declare what it declares, so the
    // declaration and every application round-trip through the printer.
    let text = round_trip(&shown, "predicate");
    assert!(text.contains("ok   lemma The_import_is_cited"), "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

/// The mathlib fixture is a trusted-base file outside `std/trusted/`: it declares a symbol and a
/// predicate, and the test checks both are accepted by their declaration kind.
#[test]
fn a_declaration_under_mathlib_is_trusted() {
    let file = harness::tree("machinery/std/mathlib/mod.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   symbol Zeta"), "{text}");
    assert!(text.contains("ok   symbol Zeta_zero"), "{text}");
}

/// A library file that cites no other file checks per file. The two files that cite the excluded
/// middle are checked by a tree root, which is where a `use` line is resolved.
#[test]
fn a_library_file_with_no_cross_file_citation_checks_alone() {
    for name in [
        "order/mod.ledger",
        "rational/mod.ledger",
        "complex/mod.ledger",
        "logic/excluded_middle.ledger",
        "int/induction.ledger",
    ] {
        let file = library(name);
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 0, "{name}: {text}");
        assert!(text.contains("0 refused"), "{name}: {text}");
    }
}

#[test]
fn a_missing_file_exits_through_the_platform() {
    let (code, text) = run(&["check", "/nonexistent/absent.ledger"]);
    assert_eq!(code, 2, "{text}");
}
