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

/// Two carriers in one development: free `carrier C`/`carrier D`, and `data Pair2(A, B)`'s
/// parameters, cited at `(Set Int, Int)` and the swapped `(Int, Set Int)`, with Lean polymorphic in
/// both.
#[test]
fn two_carriers_instantiate_independently() {
    let (scratch, main) = installed("generic/two_carriers.ledger", "two_carriers");
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Same",
        "Same_set_int",
        "Same_int_set",
        "Same_twice",
        "Tag_set_int",
        "Tag_int_set",
        "Pair_same",
        "Pair_same_set_int",
        "Pair_same_int_set",
        "Pair_id_pair",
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
    let file =
        std::fs::read_to_string(emitted.join("two_carriers.lean")).expect("two_carriers.lean");
    assert_eq!(
        file.matches("theorem Same {").count(),
        1,
        "the two-carrier lemma is written more than once: {file}"
    );
    assert!(
        file.contains("theorem Same {α0 : Type} {α1 : Type} (x : α0) (y : α1)"),
        "the callee is not polymorphic in both carriers: {file}"
    );
    for line in [
        "theorem Same_set_int (x : Set ℤ) (y : ℤ)",
        "theorem Same_int_set (x : ℤ) (y : Set ℤ)",
        "exact Same (x := x) (y := y)",
        "exact Same (x := z) (y := w)",
        "inductive Pair2 (A : Type) (B : Type)",
        "def Pair_id {",
        "(p : Datatype.Pair2 α",
    ] {
        assert!(file.contains(line), "`{line}` is not emitted: {file}");
    }
}

/// The library's one length law at two element sorts: `Length_append` is written over `carrier A`
/// in `std/data/seq.ledger` and cited here at `Seq (Set Int)` and at `Seq (Set (Set Int))`, both
/// separately and in one proof.
#[test]
fn one_length_law_serves_two_element_sorts() {
    let (_scratch, main) = installed("generic/length_two_sorts.ledger", "length_two_sorts");
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Length_append_int",
        "Length_append_set",
        "Length_append_twice",
    ] {
        assert!(
            text.contains(&format!("ok   lemma {lemma}")),
            "`{lemma}` is not checked: {text}"
        );
    }
}

/// The emitted Lean states the law once over `{α : Type}`, and each caller applies it at its own
/// element sort, so one theorem serves both uses.
#[test]
fn one_length_theorem_serves_both_element_sorts() {
    let (scratch, main) = installed("generic/length_two_sorts.ledger", "length_two_sorts");
    let emitted = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &emitted.display().to_string(),
        &main,
    ]);
    assert_eq!(code, 0, "{text}");
    let seq = std::fs::read_to_string(emitted.join("data/seq.lean")).expect("data/seq.lean");
    assert_eq!(
        seq.matches("theorem Length_append {").count(),
        1,
        "the callee is written more than once: {seq}"
    );
    assert!(
        seq.contains("theorem Length_append {α")
            && seq.contains("(l : List α")
            && seq.contains("(m : List α"),
        "the callee is not polymorphic over its carrier: {seq}"
    );
    let file = std::fs::read_to_string(emitted.join("length_two_sorts.lean"))
        .expect("length_two_sorts.lean");
    for line in [
        "theorem Length_append_int (xs : List (Set ℤ))",
        "theorem Length_append_set (xs : List (Set (Set ℤ)))",
        "exact data.seq.Length_append (l := xs) (m := ys)",
        "exact data.seq.Length_append (l := us) (m := vs)",
    ] {
        assert!(file.contains(line), "`{line}` is not emitted: {file}");
    }
}

/// One normal form per keyword/definition pair: `length(append(xs, ys))` and
/// `Length(Append(xs, ys))` are the same term, so a statement in either spelling cites a law
/// stated in the other; the emitted theorem text uses the definition spelling for both.
#[test]
fn one_spelling_serves_both_keyword_and_definition() {
    let (scratch, main) = installed("generic/one_spelling.ledger", "one_spelling");
    let (code, text) = run(&["check", &main]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Keyword_states_definition_cites",
        "Definition_states_keyword_cites",
        "Keyword_nth_states_definition_cites",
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
    let file =
        std::fs::read_to_string(emitted.join("one_spelling.lean")).expect("one_spelling.lean");
    for theorem in [
        "theorem Keyword_states_definition_cites",
        "theorem Definition_states_keyword_cites",
        "theorem Keyword_nth_states_definition_cites",
    ] {
        assert!(file.contains(theorem), "`{theorem}` is not emitted: {file}");
    }
    let seq = std::fs::read_to_string(emitted.join("data/seq.lean")).expect("data/seq.lean");
    assert_eq!(
        seq.matches("theorem Length_nonneg {").count(),
        1,
        "the one length non-negativity law is not emitted once: {seq}"
    );
    assert!(
        !seq.contains("length_nonneg_set") && !seq.contains("Length_nonneg_int"),
        "a per-spelling copy is emitted: {seq}"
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
