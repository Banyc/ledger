//! A citation at a second sort: the five sign and `Abs` facts declare no parameter sorts, so a
//! citation of one binds nothing and `check` takes the caller's sort, while `certify` writes the
//! `Int` declaration and Lean refuses the call. `docs/shape.md` §2 has the rule and the residual.

mod harness;

use std::path::{Path, PathBuf};

use harness::{Scratch, copy_tree, library, run, tree};

/// The fixture: the five sign and `Abs` facts, each cited at `Int` and at a second ordered sort.
fn fixture() -> String {
    tree("generic/generic.ledger")
}

/// A copy of the library with the fixture installed as `std/generic.ledger`.
fn installed(scratch: &Scratch) -> PathBuf {
    let root = scratch.join("std");
    let source = Path::new(&library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy_tree(&source, &root);
    std::fs::copy(fixture(), root.join("generic.ledger")).expect("the fixture is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str("\nmod generic;\n");
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// `check` takes every one of the seventeen citations, and the audit resolves each caller at the
/// sort the caller declares. The callee declares no parameter sorts, so these lines hold whatever
/// sort a converted lemma writes its parameters at.
#[test]
fn a_second_sort_citation_is_checks() {
    let scratch = Scratch::new("generic");
    let main = installed(&scratch);
    let (code, text) = run(&["check", "--audit", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("generic.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 17 checked, 0 refused")),
        "{text}"
    );
    let mut sorted = Vec::new();
    for (lemma, sorts) in [
        ("Neg_at_int", "a: Int, b: Int"),
        ("Neg_at_rat", "a: Rat, b: Rat"),
        ("Neg_neg_at_int", "a: Int, b: Int"),
        ("Neg_neg_at_real", "a: Real, b: Real"),
        ("Pos_at_int", "a: Int, b: Int"),
        ("Pos_at_rat", "a: Rat, b: Rat"),
        ("Pos_at_real", "a: Real, b: Real"),
        ("Abs_neg_at_int", "a: Int"),
        ("Abs_neg_at_real", "a: Real"),
        ("Abs_neg_value_at_int", "a: Int, r: Int"),
        ("Abs_neg_value_at_rat", "a: Rat, r: Rat"),
        ("Abs_pos_at_int", "a: Int"),
        ("Abs_pos_at_rat", "a: Rat"),
        ("Abs_pos_value_at_int", "a: Int, r: Int"),
        ("Abs_pos_value_at_rat", "a: Rat, r: Rat"),
        ("Abs_zero_at_int", "a: Int"),
        ("Abs_zero_at_rat", "a: Rat"),
    ] {
        sorted.push(sorts);
        let opening = format!("{file}: audit lemma {lemma}:");
        let line = text
            .lines()
            .find(|line| line.starts_with(&opening))
            .unwrap_or_else(|| panic!("no audit line for `{lemma}`: {text}"));
        assert!(
            line.contains(&format!("sorts: {sorts}")),
            "`{lemma}` is not at `{sorts}`: {line}"
        );
    }
    assert_eq!(sorted.len(), 17);
}

/// Why the same tree does not certify: the callee is one declaration at `Int`, and the `Rat` caller
/// applies it to its own terms, which Lean refuses. `--emit-lean` calls no Lean.
#[test]
fn the_emitter_declares_the_callee_at_int_and_the_call_untyped() {
    let scratch = Scratch::new("generic-lean");
    let main = installed(&scratch);
    let emitted = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &emitted.display().to_string(),
        &main.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let order = std::fs::read_to_string(emitted.join("int/order.lean")).expect("int/order.lean");
    assert!(
        order.contains("theorem Product_pos (a : ℤ) (b : ℤ)"),
        "the callee is not one theorem at `Int`: {order}"
    );
    let generic = std::fs::read_to_string(emitted.join("generic.lean")).expect("generic.lean");
    assert!(
        generic.contains("theorem Pos_at_rat (a : ℚ) (b : ℚ)"),
        "the caller is not at `Q`: {generic}"
    );
    assert!(
        generic.contains("exact int.order.Product_pos (a := a) (b := b)"),
        "the call at `Q` is not the `Int` theorem applied to a `Q` term: {generic}"
    );
}
