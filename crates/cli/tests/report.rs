//! `ledger report`: how much of a tree is proved here and how much is attributed to a system.

mod harness;

use std::path::PathBuf;

use harness::{run, tree};

fn report(name: &str) -> String {
    let root = format!("machinery/std/trusted/report/{name}/main.ledger");
    let (code, text) = run(&["report", &harness::tree(&root)]);
    assert_eq!(code, 0, "{text}");
    text
}

/// A tree of proofs attributes nothing, and the zero is on every line rather than left out.
#[test]
fn a_tree_with_no_imports_reports_zero_attributed() {
    assert_eq!(
        report("proved"),
        concat!(
            "main.ledger: 1 proved, 0 attributed\n",
            "order.ledger: 1 proved, 0 attributed\n",
            "crate::order: 1 proved, 0 attributed\n",
            "tree: 2 proved, 0 attributed\n",
        )
    );
}

/// A tree with no proofs is the case the verb exists for: `0 proved` is printed, not omitted.
#[test]
fn a_tree_with_no_proofs_prints_the_zero() {
    assert_eq!(
        report("imports"),
        concat!(
            "main.ledger: 0 proved, 2 attributed (lean 1, paper 1)\n",
            "tree: 0 proved, 2 attributed (lean 1, paper 1)\n",
        )
    );
}

/// Provenance is a line, not a fraction: a file that attributes now and a file that proves now are
/// counted where they are, and a module's line is the sum of its subtree.
#[test]
fn a_mixed_tree_counts_each_file_and_module() {
    assert_eq!(
        report("mixed"),
        concat!(
            "main.ledger: 1 proved, 0 attributed\n",
            "paper.ledger: 0 proved, 2 attributed (paper 2)\n",
            "crate::paper: 0 proved, 2 attributed (paper 2)\n",
            "tree: 1 proved, 2 attributed (paper 2)\n",
        )
    );
}

/// An import is worth the system its `source:` names, so a tree citing three systems reports three
/// groups and no reader has to add them up.
#[test]
fn a_tree_reports_each_system_apart() {
    assert_eq!(
        report("many"),
        concat!(
            "main.ledger: 1 proved, 1 attributed (lean 1)\n",
            "mathlib.ledger: 0 proved, 1 attributed (mathlib 1)\n",
            "paper.ledger: 0 proved, 1 attributed (paper 1)\n",
            "crate::mathlib: 0 proved, 1 attributed (mathlib 1)\n",
            "crate::paper: 0 proved, 1 attributed (paper 1)\n",
            "tree: 1 proved, 3 attributed (lean 1, mathlib 1, paper 1)\n",
        )
    );
}

/// The report's number for a file and the audit's for the lemma that reaches its imports are one
/// count: both read `stood_on`, so neither can drift from the other.
#[test]
fn the_report_counts_what_the_audit_counts() {
    let file = harness::tree("machinery/std/trusted/report/pairs/pairs.ledger");
    let (code, audit) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{audit}");
    let audited = audit
        .lines()
        .find_map(|line| line.split_once("audit lemma Conclusion: "))
        .map(|(_, rest)| rest)
        .expect("the example is audited");
    let audited = audited
        .strip_prefix("backend: check, ")
        .expect("the replay is named before its imports")
        .strip_prefix("imported: ")
        .expect("its line is imports only");
    assert!(audited.starts_with("2 "), "{audit}");

    let root = harness::tree("machinery/std/trusted/report/pairs/main.ledger");
    let (code, text) = run(&["report", &root]);
    assert_eq!(code, 0, "{text}");
    let reported = text
        .lines()
        .find_map(|line| line.strip_prefix("pairs.ledger: 1 proved, "))
        .expect("the report counts the example");
    assert!(reported.starts_with("2 attributed"), "{text}");
}

/// A directory module's line is its whole subtree: `group/mod.ledger` declares nothing of its own
/// and `crate::group` counts the two files below it.
#[test]
fn a_module_line_sums_its_subtree() {
    let root = harness::tree("machinery/std/trusted/report/directory/main.ledger");
    let (code, text) = run(&["report", &root]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("group/mod.ledger: 0 proved, 0 attributed\n"),
        "{text}"
    );
    assert!(
        text.contains("crate::group: 1 proved, 2 attributed (lean 2)\n"),
        "{text}"
    );
    assert!(
        text.ends_with("tree: 1 proved, 2 attributed (lean 2)\n"),
        "{text}"
    );
}

#[test]
fn an_unreadable_root_exits_2_with_the_reason() {
    let (code, text) = run(&["report", "/nonexistent/absent.ledger"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("No such file or directory"), "{text}");
}

/// A file the parser refuses is the report's silence broken, never a zero it invented.
#[test]
fn an_unparsable_file_exits_2_with_the_reason() {
    let scratch = std::env::temp_dir().join(format!("ledger-report-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let root = scratch.join("main.ledger");
    std::fs::write(&root, "lemma Broken:\n  prove:\n").expect("a file the parser refuses");
    let (code, text) = run(&["report", &root.display().to_string()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("main.ledger:"), "{text}");
}

/// A lemma that proves its statement here and also cites a source is proved here: the count reads
/// the proof block, and the citation beside it is not what the file attributes.
#[test]
fn a_lemma_that_proves_and_cites_is_proved_here() {
    let scratch = std::env::temp_dir().join(format!("ledger-report-both-{}", std::process::id()));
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
            "  source: paper:some.citation\n",
            "  proof:\n",
            "    1. Short by hypothesis\n",
        ),
    )
    .expect("a tree whose lemma both proves and cites");
    let (code, text) = run(&["report", &root.display().to_string()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        "main.ledger: 1 proved, 0 attributed\ntree: 1 proved, 0 attributed\n"
    );
}

/// `report` takes the root `verify` takes: a directory is the `main.ledger` it holds, resolved by
/// one rule rather than one per verb.
#[test]
fn a_directory_root_is_the_crate_root_it_holds() {
    let directory = tree("machinery/std/trusted/report/proved");
    let (code, text) = run(&["report", &directory]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(text, report("proved"));
}

/// A tree that cannot be a tree is refused by the same walk `structure` uses, not counted as one.
#[test]
fn a_tree_that_cannot_be_one_is_refused_like_structure() {
    let root = harness::tree("structure/orphan/main.ledger");
    let (code, text) = run(&["report", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("no `mod` reaches this file"), "{text}");
}

/// `report` takes the root `structure` takes, so the directory a root is looked up in is not a
/// second rule: a bare file name is read beside itself.
#[test]
fn a_root_named_without_a_directory_is_read_beside_itself() {
    let directory = PathBuf::from(tree("machinery/std/trusted/report/proved"));
    let (code, text) = harness::run_in(Some(&directory), &["report", "main.ledger"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.ends_with("tree: 2 proved, 0 attributed\n"), "{text}");
}

/// A datatype is counted as its expansion: the file writes one `data` line and the number reported is
/// the declarations `check` replays below it, so one file has one count in both verbs. The expected
/// number is the generator's, read off `kernel::data::expand` rather than written again here.
#[test]
fn a_datatype_is_counted_as_its_expansion() {
    let root = std::env::temp_dir().join(format!("ledger-report-data-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).expect("a scratch directory");
    let main = root.join("main.ledger");
    let source = "data Tip(A) = tip | fork(Tip(A), A, Tip(A))\n";
    std::fs::write(&main, source).expect("the root is written");
    let (code, text) = run(&["report", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let mut declarations = parse::parse_file(source).expect("the declaration parses");
    let Some(ast::Decl::Data(data)) = declarations.pop() else {
        panic!("the surface parses a `data` declaration");
    };
    let block =
        kernel::data::expand(&data, &std::collections::BTreeSet::new()).expect("the shape expands");
    let proved = block
        .iter()
        .filter(|declaration| {
            matches!(declaration, ast::Decl::Lemma(lemma) if matches!(lemma.body, ast::LemmaBody::Proof(_)))
        })
        .count();
    assert_eq!(
        text,
        format!(
            "main.ledger: {proved} proved, 0 attributed\ntree: {proved} proved, 0 attributed\n"
        )
    );
    let _ = std::fs::remove_dir_all(&root);
}
