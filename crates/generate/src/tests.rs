//! The two readings the generator rests on: which lines are declarations, and which names a ledger
//! file can write. Plus one emission over a scratch tree, since the files are the output.

use std::path::PathBuf;

use crate::lean::declarations;
use crate::ledger::mapped;
use crate::{Failure, emit};

#[test]
fn a_declaration_is_a_keyword_at_column_zero_and_a_name() {
    let text = concat!(
        "import New.Zeros\n",
        "\n",
        "theorem riemannHypothesis : RiemannHypothesis := by\n",
        "  trivial\n",
        "  theorem indented_is_no_declaration : True := trivial\n",
        "theorem. Hence a prose line in a doc comment names nothing.\n",
        "lemma New.zeros_on_line : True := by trivial\n",
        "lemma New.zeta_zeros_on_line\n",
        "lemma). A second prose line.\n",
    );
    assert_eq!(
        declarations(text),
        [
            "riemannHypothesis",
            "New.zeros_on_line",
            "New.zeta_zeros_on_line"
        ]
    );
}

#[test]
fn a_dotted_name_is_written_with_an_underscore() {
    assert_eq!(
        mapped("New.zeros_on_line").as_deref(),
        Some("New_zeros_on_line")
    );
    assert_eq!(
        mapped("_root_.New.mul_lt_l₀").as_deref(),
        Some("_root__New_mul_lt_l₀")
    );
}

#[test]
fn a_name_a_ledger_file_cannot_write_is_no_name() {
    for declaration in ["New.zeros_on_line'", "`New.foo`.", "", "i", "all", "0th"] {
        assert_eq!(mapped(declaration), None, "{declaration}");
    }
}

/// A tree with two modules, one of them naming a declaration twice and one declaring nothing.
fn scratch(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("ledger-gen-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(lean.join("New")).expect("a scratch tree");
    std::fs::write(lean.join("Statements.lean"), "def Zeros : Prop := True\n")
        .expect("the empty module");
    std::fs::write(
        lean.join("New/Main.lean"),
        concat!(
            "lemma New.zeros_on_line : True := by trivial\n",
            "theorem New.zeta_zeros_on_line : True := New.zeros_on_line\n",
            "lemma New.zeros_on_line : True := by trivial\n",
            "lemma primed' : True := trivial\n",
        ),
    )
    .expect("the module");
    root
}

#[test]
fn every_module_emits_a_file_and_the_rest_is_reported() {
    let root = scratch("emit");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    assert_eq!(report.files, 2);
    assert_eq!(report.declarations, 2);
    let skipped: Vec<&str> = report
        .skipped
        .iter()
        .map(|skip| skip.declaration.as_str())
        .collect();
    assert_eq!(skipped, ["New.zeros_on_line", "primed'"]);
    let main = std::fs::read_to_string(out.join("develop/New/Main.ledger")).expect("the file");
    assert!(
        main.contains("source: lean:New.Main.New.zeta_zeros_on_line"),
        "{main}"
    );
    assert!(
        main.starts_with("# Lean module New.Main, 2 declarations, all attributed, 2 skipped."),
        "{main}"
    );
    let empty = std::fs::read_to_string(out.join("develop/Statements.ledger")).expect("the file");
    assert!(
        empty.starts_with("# Lean module Statements, 0 declarations, all attributed."),
        "{empty}"
    );
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

#[test]
fn one_tree_in_gives_the_same_bytes_out() {
    let root = scratch("twice");
    emit(&root.join("lean"), &root.join("first/assumptions")).expect("the tree is emitted");
    emit(&root.join("lean"), &root.join("second/assumptions")).expect("the tree is emitted again");
    for path in ["develop/New/Main.ledger", "develop/Statements.ledger"] {
        let first =
            std::fs::read(root.join("first/assumptions").join(path)).expect("the first tree");
        let second =
            std::fs::read(root.join("second/assumptions").join(path)).expect("the second tree");
        assert_eq!(first, second, "{path}");
    }
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

#[test]
fn a_tree_that_is_not_there_is_unreadable() {
    let root = scratch("absent");
    let missing = root.join("nowhere");
    let failure = emit(&missing, &root.join("out")).expect_err("nothing is emitted");
    assert!(matches!(failure, Failure::Unreadable(_)));
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}
