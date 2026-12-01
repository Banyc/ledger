//! `ledger check` of a crate root: the modules a root's `mod` lines reach, and the names each
//! file's `use` lines bind.

mod harness;

use harness::{library, run, tree};

/// A citation of another file's lemma checks where a root says which file the module is, and the
/// tree prints one line per declaration of every module it reaches.
#[test]
fn a_cross_file_citation_checks_in_tree_mode() {
    let root = tree("structure/scoped/main.ledger");
    let (code, text) = run(&["check", &root]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma One_is_positive"), "{text}");
    assert!(text.contains("ok   lemma Zero_lt_one"), "{text}");
    assert!(
        text.contains("structure/scoped/order.ledger: 1 checked"),
        "{text}"
    );
}

/// A name no `use` line reaches is not in scope, so the file that cites it is refused.
#[test]
fn a_citation_with_no_use_is_refused() {
    let root = tree("structure/missing_use/main.ledger");
    let (code, text) = run(&["check", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("Zero_lt_one is not a lemma"), "{text}");
}

/// A `use` binds in the file that carries it and nowhere else: the sibling that cites the same name
/// is refused, and the file that names it is not.
#[test]
fn a_use_binding_is_local_to_its_file() {
    let root = tree("structure/local/main.ledger");
    let (code, text) = run(&["check", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("local/a.ledger: ok"), "{text}");
    assert!(text.contains("local/main.ledger: ok"), "{text}");
    assert!(text.contains("local/b.ledger: FAIL"), "{text}");
}

/// A file that is not `main.ledger` is checked alone: its `use` lines name nothing, so a citation of
/// another file's lemma is refused rather than resolved.
#[test]
fn a_file_that_is_not_a_root_is_checked_alone() {
    let file = tree("structure/perfile/cite.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("Zero_lt_one is not a lemma"), "{text}");
}

/// The library is one tree: its root reaches every file, every module it reaches checks, and the one
/// file that may assume nothing cites another's lemma.
#[test]
fn the_library_tree_checks() {
    let (code, text) = run(&["check", &library("main.ledger")]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "std/logic/excluded_middle.ledger: 1 checked",
        "std/order/mod.ledger: 9 checked",
        "std/rational/mod.ledger: 9 checked",
        "std/seq/mod.ledger: 8 checked",
        "std/seq/perm.ledger: 5 checked",
        "std/zeta/mod.ledger: 1 checked",
        "std/int/induction.ledger: 5 checked",
        "std/int/division.ledger: 8 checked",
        "std/int/gcd.ledger: 13 checked",
        "std/int/euclid.ledger: 7 checked",
        "std/int/modular.ledger: 19 checked",
        "std/int/prime.ledger: 13 checked",
        "std/int/factorization.ledger: 74 checked",
        "std/int/order.ledger: 13 checked",
        "std/int/absolute.ledger: 11 checked",
        "std/mathlib/mod.ledger: 0 checked",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
    assert!(text.contains("ok   lemma Division"), "{text}");
    assert!(text.contains("ok   lemma Gcd_is_a_combination"), "{text}");
    assert!(text.contains("ok   lemma FTA_existence"), "{text}");
    assert!(text.contains("ok   lemma FTA_uniqueness"), "{text}");
}

/// The excluded middle is cited where it was expanded: `expanded` counts the case splits still
/// written out, a disjunction closed by `classical`. The two-name split is the one the lemma cannot
/// state, since a one-argument parameter takes exactly one free variable.
#[test]
fn a_case_split_cites_the_excluded_middle() {
    for (name, expanded, cited) in [("int/division.ledger", 0, 2), ("int/gcd.ledger", 1, 3)] {
        let text = std::fs::read_to_string(library(name)).expect("a library file");
        let blocks = text
            .lines()
            .filter(|line| line.contains("|| !(") && line.contains("by classical("))
            .count();
        assert_eq!(blocks, expanded, "{name}");
        assert_eq!(
            text.matches("by Excluded_middle(P = ").count(),
            cited,
            "{name}"
        );
    }
}
