//! `List(Z)` as a code set: the unary shape's hand-written encoding, with the successor address.
//! The root sits at address 0 and an address's kid is its successor.

mod harness;

use std::path::{Path, PathBuf};

use harness::{copy_tree, library, run, tree};

/// The fixture: the definitions, the label and address laws, both constructors' `Ok` conjuncts, and
/// the five laws of the expansion's table.
fn fixture() -> String {
    tree("data/list.ledger")
}

/// A file installed as `std/<module>.ledger` in a copy of the library, so its `use` lines resolve.
fn installed_file(scratch: &harness::Scratch, file: &str, module: &str) -> PathBuf {
    let root = scratch.join("std");
    let source = Path::new(&library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy_tree(&source, &root);
    std::fs::copy(file, root.join(format!("{module}.ledger"))).expect("the file is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str(&format!("\nmod {module};\n"));
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// Every declaration of the fixture is accepted, and the encoding's load-bearing laws are among
/// them: the address set's union identity, the kid identity at a shifted address, the shift's range,
/// and both constructors' `Ok`.
#[test]
fn the_list_encoding_checks() {
    let scratch = harness::Scratch::new("list");
    let main = installed_file(&scratch, &fixture(), "list");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("list.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 121 checked, 0 refused")),
        "{text}"
    );
    for line in [
        "ok   def   Kids",
        "ok   def   Shift",
        "ok   def   Unshift",
        "ok   def   Ok",
        "ok   lemma Domain_cons",
        "ok   lemma Kids_cons_step",
        "ok   lemma Kids_cons_card_one",
        "ok   lemma Kids_cons_card_step",
        "ok   lemma Shift_range",
        "ok   lemma Ok_closure_cons",
        "ok   lemma Ok_unique_cons",
        "ok   lemma Ok_payload_cons",
        "ok   lemma Ok_arity_cons",
        "ok   lemma Domain_cons_card",
        "ok   lemma Ok_finite_cons",
        "ok   lemma Ok_cons",
        "ok   lemma List_cons_mem",
        "ok   lemma Ok_unshift",
        "ok   lemma List_rank_c",
        "ok   lemma List_cases",
        "ok   lemma List_inj",
        "ok   lemma List_disjoint",
        "ok   lemma List_induction",
    ] {
        assert!(text.contains(line), "`{line}` is not reported: {text}");
    }
    assert!(!text.contains("FAIL"), "{text}");
}
