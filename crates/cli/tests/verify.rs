//! `ledger verify`: every citation under a crate root, resolved against the Lean source it names.

mod harness;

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
