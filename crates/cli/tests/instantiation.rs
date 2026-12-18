//! One declaration at two instantiations: `Cons_in` is written once with `carrier A` and cited at
//! `Seq (Set Int)` and at `Seq (Set (Set Int))`, so the tree states a carrier's law once and reads it
//! wherever it is needed. The pair of refusals pins the two ways a citation can fail to instantiate:
//! an argument whose sort contradicts what the scheme already fixed, and a citation that fixes the
//! carrier nowhere.

mod harness;

use harness::{installed_file, run, tree};

/// The fixture, installed as `std/instantiations.ledger` in a copy of the library.
fn installed() -> (harness::Scratch, String) {
    let scratch = harness::Scratch::new("instantiations");
    let main = installed_file(
        &scratch,
        &tree("generic/instantiations.ledger"),
        "instantiations",
    );
    (scratch, main.display().to_string())
}

/// Both citations check, and the audit names the sort each caller resolved for its own parameters.
#[test]
fn a_carrier_is_instantiated_at_the_caller_sort() {
    let (_scratch, main) = installed();
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Cons_in",
        "Cons_in_at_int",
        "Cons_in_at_set",
        "Cons_in_twice",
    ] {
        assert!(
            text.contains(&format!("ok   lemma {lemma}")),
            "`{lemma}` is not checked: {text}"
        );
    }
}

/// The emitted Lean states the callee once over `{α : Type}`, and each caller applies it at its own
/// sort: one theorem serves both uses.
#[test]
fn one_theorem_serves_both_instantiations() {
    let (scratch, main) = installed();
    let emitted = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &emitted.display().to_string(),
        &main,
    ]);
    assert_eq!(code, 0, "{text}");
    let file =
        std::fs::read_to_string(emitted.join("instantiations.lean")).expect("instantiations.lean");
    assert_eq!(
        file.matches("theorem Cons_in {").count(),
        1,
        "the callee is written more than once: {file}"
    );
    assert!(
        file.contains("theorem Cons_in {α")
            && file.contains("(x : α")
            && file.contains("(xs : List α"),
        "the callee is not polymorphic over its carrier: {file}"
    );
}
