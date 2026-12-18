//! One declaration written once over `carrier A` and cited at two sorts, with the two refusals a
//! citation that cannot instantiate meets.

mod harness;

use harness::{installed_file, run, tree};

/// A fixture installed as `std/<module>.ledger` in a copy of the library.
fn installed(fixture: &str, module: &str) -> (harness::Scratch, String) {
    let scratch = harness::Scratch::new(module);
    let main = installed_file(&scratch, &tree(fixture), module);
    (scratch, main.display().to_string())
}

/// One declaration, four citations: at `Seq (Set Int)`, at `Seq (Set (Set Int))`, both in one proof,
/// a relation's clause at each sort, and the relation's elimination at each.
#[test]
fn a_carrier_is_instantiated_at_the_caller_sort() {
    let (_scratch, main) = installed("generic/instantiations.ledger", "instantiations");
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Cons_eq",
        "Cons_eq_int",
        "Cons_eq_set",
        "Cons_eq_twice",
        "Twin_step_int",
        "Twin_step_set",
        "Twin_nil_int",
        "Twin_nil_set",
    ] {
        assert!(
            text.contains(&format!("ok   lemma {lemma}")),
            "`{lemma}` is not checked: {text}"
        );
    }
}

/// The filter is one declaration at two element sorts: `Filter`, `Filtered`, the three laws and the
/// relation's elimination are cited at `Seq (Set Int)` and at `Seq (Set (Set Int))` from one tree.
#[test]
fn one_filter_serves_two_element_sorts() {
    let (scratch, main) = installed("generic/filter_two_sorts.ledger", "filter_two_sorts");
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Filtered_int",
        "Filtered_set",
        "Filter_in_int",
        "Filter_in_set",
        "Filter_out_int",
        "Filter_out_set",
        "Filter_distinct_int",
        "Filter_distinct_set",
        "Filter_nil_at_int",
        "Filter_nil_at_set",
    ] {
        assert!(
            text.contains(&format!("ok   lemma {lemma}")),
            "`{lemma}` is not checked: {text}"
        );
    }
    let emitted = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &emitted.display().to_string(),
        &main,
    ]);
    assert_eq!(code, 0, "{text}");
    let described =
        std::fs::read_to_string(emitted.join("data/described.lean")).expect("data/described.lean");
    assert_eq!(
        described.matches("inductive Filter {α").count(),
        1,
        "the relation is written more than once: {described}"
    );
    assert!(
        described.contains("theorem Filter_nil {α"),
        "the law is not polymorphic over the element sort: {described}"
    );
}

/// The emitted Lean states the callee once over `{α : Type}`, and each caller applies it at its own
/// sort: one theorem serves both uses.
#[test]
fn one_theorem_serves_both_instantiations() {
    let (scratch, main) = installed("generic/instantiations.ledger", "instantiations");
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
        file.matches("theorem Cons_eq {").count(),
        1,
        "the callee is written more than once: {file}"
    );
    assert!(
        file.contains("theorem Cons_eq {α")
            && file.contains("(x : α")
            && file.contains("(xs : List α"),
        "the callee is not polymorphic over its carrier: {file}"
    );
    assert!(
        file.contains("exact Cons_eq (x := x) (xs := xs)"),
        "a call does not apply the one theorem: {file}"
    );
}

/// The carrier's set in a statement is the sort's constant, which the kernel reads at the caller's
/// sort: `x in A` at `Seq (Set Int)` is `x in power_set(Z)`, and the citation checks.
#[test]
fn a_carrier_set_in_a_statement_is_the_callers_sort() {
    let (_scratch, main) = installed("generic/instantiations_carrier_set.ledger", "carrier_set");
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Cons_in_int"), "{text}");
}
