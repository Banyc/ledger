//! A datatype's Lean side: the block its declaration expands to, and the `inductive` a `from:` clause
//! names. The block's thirteen definitions are macros and write no text; its 220 lemmas are theorems,
//! so a `data` declaration and its imports alone emit a module Lean can check.

use std::path::{Path, PathBuf};

use certify::{Failure, Request, run};

/// A scratch directory that removes itself, so a failed test leaves nothing behind.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!("ledger-data-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("a scratch directory");
        }
        std::fs::write(&path, text).expect("a scratch file");
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn emit(roots: &[PathBuf], out: &Path) -> Result<certify::Report, Failure> {
    run(&Request {
        roots,
        out: Some(out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
}

/// The library, so a fixture installed as `std/tree.ledger` resolves the `use` lines the expansion's
/// proofs cite through.
fn library() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std")
        .display()
        .to_string()
}

/// Every `.ledger` file below a directory, so a copy of the library is one call.
fn copy_tree(source: &Path, target: &Path) {
    std::fs::create_dir_all(target).expect("a scratch directory");
    for entry in std::fs::read_dir(source).expect("the library is read") {
        let entry = entry.expect("a readable entry").path();
        let destination = target.join(entry.file_name().expect("a file name"));
        if entry.is_dir() {
            copy_tree(&entry, &destination);
        } else {
            std::fs::copy(&entry, &destination).expect("a library file copies");
        }
    }
}

/// The acceptance file, installed as `std/tree.ledger` beside a copy of the library: its own
/// declarations are the `use` lines and the one `data` line.
fn installed(scratch: &Scratch) -> PathBuf {
    let root = scratch.join("std");
    copy_tree(Path::new(&library()), &root);
    let acceptance = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/generated_tree.ledger")
        .display()
        .to_string();
    std::fs::copy(acceptance, root.join("tree.ledger")).expect("the acceptance file is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str("\nmod tree;\n");
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// The expansion emits: the definitions are macros and write nothing, and each of the block's 220
/// lemmas is a theorem, so the six laws Lean checks are the six the replay checked.
#[test]
fn the_expansion_is_emitted_with_every_proof() {
    let scratch = Scratch::new("expansion");
    let main = installed(&scratch);
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the acceptance file emits");
    let module = std::fs::read_to_string(out.join("tree.lean")).expect("the module is written");
    assert_eq!(
        module.matches("\ntheorem ").count(),
        228,
        "every lemma the hand file proves is a theorem: {module}"
    );
    for law in [
        "theorem Tree_leaf_mem",
        "theorem Tree_inj",
        "theorem Tree_disjoint",
        "theorem Tree_rank_c",
        "theorem Tree_cases",
        "theorem Tree_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// A datatype whose file imports nothing refuses, and the reason names the library the expansion's
/// proofs read: the block is a block of citations, so its file `use`s what it cites.
#[test]
fn a_datatype_without_the_library_it_cites_is_refused_by_name() {
    let scratch = Scratch::new("bare");
    let file = scratch.write(
        "tree.ledger",
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n",
    );
    let out = scratch.join("lean");
    let failure =
        emit(&[file], &out).expect_err("the block cites the library and the file imports no");
    let reason = failure.message();
    assert!(reason.contains("Card is in no table"), "{reason}");
    assert!(
        reason.contains("Length_nonneg_int is not a lemma"),
        "{reason}"
    );
    assert!(!out.exists(), "a refused declaration writes no Lean tree");
}

/// A `from:` clause naming another system is no inductive this emission can write, and it refuses
/// before the block does: the clause is read first, so the reason names the clause and not a citation.
#[test]
fn a_from_clause_of_another_system_is_refused_before_the_block() {
    let scratch = Scratch::new("from");
    let file = scratch.write(
        "tree.ledger",
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A)) from: coq:Tree\n",
    );
    let failure = emit(&[file], &scratch.join("lean")).expect_err("only `lean` is written");
    let reason = failure.message();
    assert!(reason.starts_with("Tree: "), "{reason}");
    assert!(reason.contains("`from: coq:Tree`"), "{reason}");
    assert!(reason.contains("only `lean` is written"), "{reason}");
}
