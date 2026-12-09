//! A datatype's Lean side: the block its declaration expands to, and the `inductive` a `from:` clause
//! names. The six generated lemmas have no proof yet, so a file that declares a datatype is refused at
//! the first of them and no Lean tree is written.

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

/// The tree's declaration with the `from:` clause a file writes when it wants Lean's own type beside
/// the encoding.
const TREE: &str = "data Tree(A) = leaf | node(Tree(A), A, Tree(A)) from: lean:Tree\n";

/// The block's first lemma is the membership, and the generator writes its statement without a proof:
/// `certify` refuses there, so no Lean file carries a law the ledger has not checked.
#[test]
fn a_datatype_is_refused_at_its_first_generated_proof() {
    let scratch = Scratch::new("datatype");
    let file = scratch.write("tree.ledger", TREE);
    let out = scratch.join("lean");
    let failure = emit(&[file], &out).expect_err("the block has no generated proofs");
    let reason = failure.message();
    assert!(reason.contains("Tree_leaf_mem:"), "{reason}");
    assert!(reason.contains("no generated proof"), "{reason}");
    assert!(!out.exists(), "a refused declaration writes no Lean tree");
}

/// A `from:` clause naming another system is no inductive this emission can write, and it refuses
/// before the block does: the clause is read first, so the reason names the clause and not the proof.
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
