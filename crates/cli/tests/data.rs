//! `Tree(Z)` as a code set: `docs/plan/datatype.md` §1's encoding with a relational label and a
//! level field, corrected by both of that section's measurements. `check` runs the fixture installed
//! in a crate root, so its `use` lines resolve, and `certify` runs the same tree under the pin.

mod harness;

use std::path::{Path, PathBuf};

use harness::{Scratch, copy_tree, library, run, tree};

/// The fixture: the definitions, the laws the encoding reads at each layer, and the two the
/// expansion's generated families are stated after, the case split and the induction principle.
fn fixture() -> String {
    tree("data/tree.ledger")
}

/// A path of the repository, for the pin.
fn at(path: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
        .display()
        .to_string()
}

/// The fixture installed as `std/tree.ledger`, so `crate::set::cardinality` and `crate::seq` are the
/// modules its `use` lines name.
fn installed(scratch: &Scratch) -> PathBuf {
    let root = scratch.join("std");
    let source = Path::new(&library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy_tree(&source, &root);
    std::fs::copy(fixture(), root.join("tree.ledger")).expect("the fixture is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str("\nmod tree;\n");
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// The provisioned pin the release gate runs Lean in: `crates/certify/lean` unless `LEDGER_LEAN`
/// names another, which the binary reads for itself.
fn pin() -> String {
    std::env::var("LEDGER_LEAN").unwrap_or_else(|_| at("crates/certify/lean"))
}

/// Every declaration of the fixture is accepted, its reading of the description included.
#[test]
fn the_tree_encoding_checks() {
    let scratch = Scratch::new("data");
    let main = installed(&scratch);
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("tree.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 276 checked, 0 refused")),
        "{text}"
    );
    assert!(text.contains("ok   def   Level_of"), "{text}");
    assert!(text.contains("ok   lemma Level_at"), "{text}");
    assert!(text.contains("ok   def   Block_level"), "{text}");
    assert!(text.contains("ok   lemma Block_unique"), "{text}");
    assert!(text.contains("ok   lemma Block_at"), "{text}");
    assert!(text.contains("ok   def   Block_in"), "{text}");
    assert!(text.contains("ok   def   Block_seq"), "{text}");
    assert!(text.contains("ok   lemma Block_level_is"), "{text}");
    assert!(text.contains("ok   lemma Block_seq_card_of"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_finite"), "{text}");
    // `Rank_append` is the address-block instance: `Card_append_at` read at the `Int` element sort.
    assert!(text.contains("ok   lemma Rank_append"), "{text}");
    assert!(text.contains("ok   lemma Length_nonneg_int"), "{text}");
    assert!(text.contains("ok   lemma Spine_read"), "{text}");
    assert!(text.contains("ok   lemma Level_unique"), "{text}");
    assert!(text.contains("ok   lemma Level_tiling"), "{text}");
    assert!(text.contains("ok   lemma Level_between"), "{text}");
    assert!(text.contains("ok   lemma Unshift_in"), "{text}");
    assert!(text.contains("ok   lemma Unshift_out"), "{text}");
    assert!(text.contains("ok   lemma Unshift_range"), "{text}");
    assert!(text.contains("ok   lemma Level_seq"), "{text}");
    assert!(text.contains("ok   lemma Shift_count"), "{text}");
    assert!(text.contains("ok   lemma Block_apart"), "{text}");
    assert!(text.contains("ok   lemma Domain_node"), "{text}");
    assert!(text.contains("ok   lemma Root_apart"), "{text}");
    assert!(text.contains("ok   lemma Im_apart"), "{text}");
    assert!(text.contains("ok   lemma Tree_rank_c"), "{text}");
    assert!(text.contains("ok   lemma Unshift_left_eq"), "{text}");
    assert!(text.contains("ok   lemma Unshift_right_eq"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_left"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_right"), "{text}");
    assert!(text.contains("ok   lemma Tree_inj"), "{text}");
    // The arity carries the two tags the constructors write, and the node's nine conjuncts count five.
    assert!(text.contains("ok   lemma Arity_tag"), "{text}");
    assert!(text.contains("ok   lemma Tag_two_refused"), "{text}");
    assert!(text.contains("ok   lemma Tag_zero_or_one"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_root"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_range"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_payload"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_closure"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_unique"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_between"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_finite"), "{text}");
    assert!(text.contains("ok   lemma Node_in_power"), "{text}");
    assert!(text.contains("ok   lemma Kid_shift_in"), "{text}");
    assert!(text.contains("ok   lemma Kid_shift_out"), "{text}");
    assert!(text.contains("ok   lemma Kids_root"), "{text}");
    assert!(text.contains("ok   lemma Kids_left_card"), "{text}");
    assert!(text.contains("ok   lemma Kids_right_card"), "{text}");
    assert!(text.contains("ok   lemma One_card"), "{text}");
    assert!(text.contains("ok   lemma Arity_at"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_arity"), "{text}");
    assert!(text.contains("ok   lemma Ok_payload_at"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_range"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_payload"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_unique"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_length"), "{text}");
    assert!(text.contains("ok   lemma Tree_rank_unique"), "{text}");
    assert!(text.contains("ok   lemma Two_cancel"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_unique"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_of_double"), "{text}");
    assert!(text.contains("ok   lemma Unshift_source_level"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_levels"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kid_in"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kid_out"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kids"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kids_card"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_arity"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_half_at"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_closure"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_root"), "{text}");
    assert!(text.contains("ok   lemma Root_tag_one"), "{text}");
    assert!(text.contains("ok   lemma Card_zero_empty"), "{text}");
    assert!(text.contains("ok   lemma Zero_kids"), "{text}");
    assert!(text.contains("ok   lemma Root_only"), "{text}");
    assert!(text.contains("ok   lemma Leaf_law"), "{text}");
    assert!(text.contains("ok   lemma Block_case"), "{text}");
    assert!(text.contains("ok   lemma Node_law"), "{text}");
    assert!(text.contains("ok   lemma Node_branch"), "{text}");
    assert!(text.contains("ok   lemma Tree_cases"), "{text}");
    assert!(text.contains("ok   lemma Kids_rank"), "{text}");
    assert!(text.contains("ok   lemma Tree_induction"), "{text}");
}

/// The same tree certifies: Lean's kernel takes the code set, the leaf's membership in it, the leaf's
/// nine conjuncts, its address readback, the law that a leaf and a node are apart, and the address
/// blocks' union counted at `Seq Int`. Measured: 270 s, the library a copy of `std` brings.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_tree_encoding_certifies() {
    let scratch = Scratch::new("data-certify");
    let main = installed(&scratch);
    let out = scratch.join("lean");
    let pin = pin();
    let (code, text) = run(&[
        "certify",
        &main.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("tree.lean"))
        .unwrap_or_else(|error| panic!("the fixture writes tree.lean: {error}: {text}"));
    for law in [
        "theorem Leaf_domain",
        "theorem Leaf_ok",
        "theorem Tree_leaf_mem",
        "theorem Leaf_node_apart",
        "theorem Rank_append",
        "theorem Domain_node",
        "theorem Tree_rank_c",
        "theorem Tree_rank_unique",
        "theorem Unshift_left_eq",
        "theorem Unshift_right_eq",
        "theorem Ok_unshift_left",
        "theorem Ok_unshift_range",
        "theorem Ok_unshift_payload",
        "theorem Ok_unshift_unique",
        "theorem Ok_unshift_length",
        "theorem Tree_inj",
        "theorem Tree_cases",
        "theorem Tree_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
}
