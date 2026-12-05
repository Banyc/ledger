//! Sort-generic lemmas: a numeric fact proved once, at no declared sort, serves every ordered
//! number sort that instantiates it.

mod harness;

use std::path::{Path, PathBuf};

use harness::{Scratch, copy_tree, library, run, tree};

/// The fixture: each lemma converted to declare no sort, cited at `Int` and at a second sort.
fn fixture() -> String {
    tree("generic/generic.ledger")
}

/// A copy of the library with the fixture installed as `std/generic.ledger`, and `extra` appended
/// to the root.
fn installed(scratch: &Scratch, extra: &str) -> PathBuf {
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
    text.push_str(extra);
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// One proof per numeric fact: every converted lemma is cited at `Int` and at `Rat` or `Real`, and
/// the audit prints the caller's sort at each line.
#[test]
fn a_converted_lemma_is_one_proof_at_two_sorts() {
    let scratch = Scratch::new("generic");
    let main = installed(&scratch, "");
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

/// A sign lemma writes `<`, so `Complex`, whose sort `<` refuses, cannot instantiate it: the sort
/// check keeps every converted sign fact out of the one unordered number sort.
#[test]
fn a_sign_lemma_cannot_be_cited_at_complex() {
    let scratch = Scratch::new("generic-complex");
    let main = installed(&scratch, "");
    let root = main
        .parent()
        .expect("the root has a directory")
        .to_path_buf();
    std::fs::write(root.join("not_ordered.ledger"), NOT_ORDERED).expect("a module");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str("mod not_ordered;\n");
    std::fs::write(&main, text).expect("the root is written");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_ne!(code, 0, "{text}");
    assert!(
        text.contains("not_ordered.ledger: FAIL lemma Pos_at_complex: Complex is not ordered"),
        "{text}"
    );
}

/// A sign lemma cited at `Complex`: the statement it instantiates writes `<`.
const NOT_ORDERED: &str = "use crate::int::order::Product_pos;\n\n\
     lemma Pos_at_complex(a : Complex, b : Complex):\n  given 1: 0 < a\n  given 2: 0 < b\n  \
     prove: 0 < a * b\n  proof:\n    3. 0 < a * b by Product_pos(1, 2, a = a, b = b)\n";
