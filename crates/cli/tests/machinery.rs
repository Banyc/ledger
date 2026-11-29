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

#[test]
fn every_machinery_fixture_checks() {
    for file in fixtures("machinery") {
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 0, "{text}");
    }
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
    let scratch = std::env::temp_dir().join(format!("ledger-round-trip-{}", std::process::id()));
    let directory = scratch.join("assumptions");
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let written = directory.join("round_trip.ledger");
    std::fs::write(&written, &shown).expect("the shown text is written");
    let (code, text) = run(&["check", &written.display().to_string()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   symbol zeta"), "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

#[test]
fn the_library_checks() {
    let (code, text) = run(&[
        "check",
        &library("order.ledger"),
        &library("induction.ledger"),
        &library("rational.ledger"),
        &library("zeta.ledger"),
        &library("riemann.ledger"),
    ]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn the_derived_induction_checks() {
    let (code, text) = run(&["check", &library("induction.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Induction"), "{text}");
}

#[test]
fn a_missing_file_exits_through_the_platform() {
    let (code, text) = run(&["check", "/nonexistent/absent.ledger"]);
    assert_eq!(code, 2, "{text}");
}
