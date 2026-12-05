//! `ledger verify`: every citation under a crate root, resolved against the Lean source it names.

mod harness;

use std::path::Path;

use harness::{run, tree};

fn lean() -> String {
    tree("verify/lean")
}

#[test]
fn a_citation_resolves_against_the_declaration_it_names() {
    let root = tree("verify/resolved/main.ledger");
    let (code, text) = run(&["verify", &root, "--lean", &lean()]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(text, "cited 2, resolved 2, unresolved 0, not-checkable 0\n");
}

#[test]
fn a_directory_root_is_the_crate_root_it_holds() {
    let root = tree("verify/resolved");
    let (code, text) = run(&["verify", &root, "--lean", &lean()]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(text, "cited 2, resolved 2, unresolved 0, not-checkable 0\n");
}

#[test]
fn an_unresolved_citation_names_the_file_the_line_and_the_reason() {
    let root = tree("verify/unresolved/main.ledger");
    let (code, text) = run(&["verify", &root, "--lean", &lean()]);
    assert_eq!(code, 1, "{text}");
    assert_eq!(
        text,
        concat!(
            "main.ledger:5: lean:Small.Absent.thing does not resolve (no such file)\n",
            "main.ledger:9: lean:Small.Thing.absent does not resolve (no such declaration)\n",
            "main.ledger:17: lean:Small..Thing.answer does not resolve (no such file: a module path \
             component is empty)\n",
            "cited 4, resolved 0, unresolved 3, not-checkable 1\n",
        )
    );
}

#[test]
fn a_tree_that_cannot_be_one_is_refused_like_structure() {
    let root = tree("structure/orphan/main.ledger");
    let (code, text) = run(&["verify", &root, "--lean", &lean()]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("no `mod` reaches this file"), "{text}");
}

#[test]
fn an_unreadable_tree_exits_2_with_the_reason() {
    let root = tree("verify/absent/main.ledger");
    let (code, text) = run(&["verify", &root, "--lean", &lean()]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("No such file or directory"), "{text}");
}

#[test]
fn an_unreadable_lean_root_exits_2_with_the_reason() {
    let root = tree("verify/resolved/main.ledger");
    let (code, text) = run(&["verify", &root, "--lean", "/nonexistent/lean"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("/nonexistent/lean"), "{text}");
}

/// A citation names a module path below the Lean root and nothing else: a component carrying a
/// separator is refused, so no `source:` reads a declaration from a file outside that root.
#[test]
fn a_citation_cannot_name_a_file_outside_the_lean_root() {
    let scratch = std::env::temp_dir().join(format!("ledger-verify-escape-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    let lean = scratch.join("lean");
    std::fs::create_dir_all(&lean).expect("a scratch Lean root");
    let outside = scratch.join("outside");
    std::fs::write(
        outside.with_extension("lean"),
        "theorem secret : True := trivial\n",
    )
    .expect("a declaration outside the Lean root");
    let root = scratch.join("main.ledger");
    let citation = format!("a/.{}.secret", outside.display());
    std::fs::write(
        &root,
        format!("predicate Short\n\nlemma Escaping:\n  prove: Short\n  source: lean:{citation}\n"),
    )
    .expect("a tree whose citation walks out of the Lean root");
    let (code, text) = run(&[
        "verify",
        &root.display().to_string(),
        "--lean",
        &lean.display().to_string(),
    ]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    assert_eq!(
        text,
        format!(
            "main.ledger:5: lean:{citation} does not resolve (no such file: `a/` is not a module \
             path component)\ncited 1, resolved 0, unresolved 1, not-checkable 0\n"
        )
    );
}

/// A lemma that proves its statement here and also cites a source still cites it: `verify` resolves
/// the citation rather than passing over a lemma that carries a proof as well.
#[test]
fn a_citation_beside_a_proof_is_verified() {
    let scratch = std::env::temp_dir().join(format!("ledger-verify-both-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let root = scratch.join("main.ledger");
    std::fs::write(
        &root,
        concat!(
            "predicate Short\n",
            "\n",
            "lemma Both_ways:\n",
            "  prove: Short\n",
            "  source: lean:Small.Absent.thing\n",
            "  proof:\n",
            "    1. Short by hypothesis\n",
        ),
    )
    .expect("a tree whose lemma both proves and cites");
    let (code, text) = run(&["verify", &root.display().to_string(), "--lean", &lean()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    assert_eq!(
        text,
        concat!(
            "main.ledger:5: lean:Small.Absent.thing does not resolve (no such file)\n",
            "cited 1, resolved 0, unresolved 1, not-checkable 0\n",
        )
    );
}

/// The citation's position is the parser's, not a scan for the text `source:`: a clause written with
/// a space before its colon, or beside `prove:`, is the clause, and the line is the line it is on, a
/// token at a line's first column included.
#[test]
fn a_citation_is_located_by_the_grammar_that_reads_it() {
    let scratch =
        std::env::temp_dir().join(format!("ledger-verify-position-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let root = scratch.join("main.ledger");
    std::fs::write(
        &root,
        concat!(
            "predicate Short\n",
            "\n",
            "lemma Spaced:\n",
            "  prove: Short\n",
            "  source :lean:Small.Thing.answer\n",
            "\n",
            "lemma Beside:\n",
            "  prove: Short source: lean:Small.Absent.thing\n",
            "\n",
            "lemma Flush:\n",
            "  prove: Short\n",
            "  source:\n",
            "lean:Small.Absent.flush\n",
        ),
    )
    .expect("a tree whose citations are not all spelled `source:`");
    let (code, text) = run(&["verify", &root.display().to_string(), "--lean", &lean()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    assert_eq!(
        text,
        concat!(
            "main.ledger:8: lean:Small.Absent.thing does not resolve (no such file)\n",
            "main.ledger:13: lean:Small.Absent.flush does not resolve (no such file)\n",
            "cited 3, resolved 1, unresolved 2, not-checkable 0\n",
        )
    );
}

/// The sequence base the ledger imports lives in the pin's `Test/Seq.lean`, so every `source:` clause
/// for a sequence law resolves against the file `lake build Test` compiles. The twelve names below
/// are the whole base: nothing in `std/` is stated without one.
#[test]
fn every_sequence_law_resolves_against_the_pin_sources() {
    let scratch = std::env::temp_dir().join(format!("ledger-verify-seq-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let root = scratch.join("main.ledger");
    let mut text = String::from("predicate Perm : Seq Int -> Seq Int\n");
    for law in [
        "Perm_refl",
        "Perm_symm",
        "Perm_trans",
        "Perm_product",
        "Perm_cons",
        "Perm_split",
        "Perm_preserves",
        "Perm_eq",
        "Nth_cons_succ",
        "Nth_append_left",
        "Nth_append_right",
        "All_irreducible_cons",
    ] {
        text.push_str(&format!(
            "\nlemma {law}:\n  prove: Perm(nil, nil) => Perm(nil, nil)\n  source: lean:Test.Seq.{law}\n"
        ));
    }
    std::fs::write(&root, text).expect("a tree citing every sequence law");
    let pin = Path::new(env!("CARGO_MANIFEST_DIR")).join("../certify/lean");
    let (code, text) = run(&[
        "verify",
        &root.display().to_string(),
        "--lean",
        &pin.display().to_string(),
    ]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        "cited 12, resolved 12, unresolved 0, not-checkable 0\n"
    );
}
