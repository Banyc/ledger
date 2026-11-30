//! The fixtures about the language itself: names, scoping, order, and definitions.

mod harness;

use harness::{fixtures, library, run};

/// The one fixture that declares a symbol, which only a file under `assumptions/` may do.
fn symbol_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("assumptions/symbol.ledger"))
        .expect("tests/machinery/assumptions holds the symbol fixture")
}

/// The one fixture that imports a claim, which only a file under `assumptions/` may do.
fn import_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("assumptions/import.ledger"))
        .expect("tests/machinery/assumptions holds the import fixture")
}

/// The one fixture that declares a predicate, which only a file under `assumptions/` may do.
fn predicate_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("assumptions/predicate.ledger"))
        .expect("tests/machinery/assumptions holds the predicate fixture")
}

/// The shown text is read again under a directory that may declare what it declares, so a
/// declaration survives printing it.
fn round_trip(shown: &str, name: &str) -> String {
    let scratch = std::env::temp_dir().join(format!("ledger-{name}-{}", std::process::id()));
    let directory = scratch.join("assumptions");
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

/// The trusted base is one tree: the root reaches every file, so no assumption is orphaned and a
/// consumer cites a fact by `use` instead of carrying a second copy.
#[test]
fn the_assumptions_crate_is_one_tree() {
    let root = harness::assumption("main.ledger");
    let (code, text) = run(&["structure", &root]);
    assert_eq!(code, 0, "{text}");
    let modules: Vec<&str> = text.lines().filter(|line| !line.starts_with(' ')).collect();
    assert_eq!(
        modules,
        [
            "crate = main.ledger",
            "crate::riemann = riemann.ledger",
            "crate::lean = lean/mod.ledger",
            "crate::lean::Statements = lean/Statements.ledger",
            "crate::lean::Main = lean/Main.ledger",
        ],
        "{text}"
    );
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
        shown.contains("  source: lean:Mathlib.Data.Nat.Basic\n"),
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

/// The trusted base is two directories: `assumptions/`, where the Lean tree and the paper are
/// stated, and `std/mathlib/`, which is the one module of the derived library that may assume.
#[test]
fn a_declaration_under_mathlib_is_trusted() {
    let file = harness::tree("machinery/std/mathlib/mod.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   symbol Zeta"), "{text}");
    assert!(text.contains("ok   symbol Zeta_zero"), "{text}");
}

#[test]
fn the_library_checks() {
    let (code, text) = run(&[
        "check",
        &library("order.ledger"),
        &library("int/induction.ledger"),
        &library("rational.ledger"),
        &library("zeta.ledger"),
        &library("int/division.ledger"),
        &library("int/gcd.ledger"),
    ]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn the_derived_induction_checks() {
    let (code, text) = run(&["check", &library("int/induction.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Induction"), "{text}");
}

#[test]
fn the_derived_division_checks() {
    let (code, text) = run(&["check", &library("int/division.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Division"), "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

#[test]
fn the_derived_gcd_checks() {
    let (code, text) = run(&["check", &library("int/gcd.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Gcd_is_a_combination"), "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

#[test]
fn a_missing_file_exits_through_the_platform() {
    let (code, text) = run(&["check", "/nonexistent/absent.ledger"]);
    assert_eq!(code, 2, "{text}");
}
