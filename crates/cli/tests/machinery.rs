//! The fixtures about the language itself: names, scoping, order, and definitions.

mod harness;

use harness::{fixtures, library, run};

#[test]
fn every_machinery_fixture_checks() {
    for file in fixtures("machinery") {
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 0, "{text}");
    }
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
