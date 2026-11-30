//! `primitives --certify` and the `from:` clause: the clause is the last one a `symbol` or a
//! `predicate` carries, `check` reads and ignores it, and `certify` resolves the constant it names
//! against a Lake package or refuses. The counts keep an unbacked name from reading as a proof.

mod harness;

use std::path::{Path, PathBuf};

use harness::run;

/// A scratch directory that removes itself, so a failed test leaves nothing behind.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path =
            std::env::temp_dir().join(format!("ledger-cli-certify-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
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

fn fixture(path: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
        .display()
        .to_string()
}

/// The three counts a file's line carries, whatever the names above it.
const COUNTS: [&str; 3] = ["unbacked: ", "backed: ", "attributed: "];

fn counts(text: &str) -> &str {
    text.lines()
        .find(|line| COUNTS.iter().all(|count| line.contains(count)))
        .unwrap_or_else(|| panic!("the counts are missing from {text}"))
}

#[test]
fn a_backed_predicate_prints_backed_with_the_constant_it_names() {
    let scratch = Scratch::new("backed");
    let file = scratch.write(
        "assumptions/backed.ledger",
        "predicate Short : Complex from: lean:New.Endgame.Short\n",
    );
    let (code, text) = run(&["primitives", "--certify", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("backed: 1"), "{text}");
    assert!(text.contains("New.Endgame.Short"), "{text}");
    assert!(
        counts(&text).contains("unbacked: 0, backed: 1, attributed: 0"),
        "{text}"
    );
    assert!(
        text.contains("Short  backed: lean:New.Endgame.Short"),
        "the name carries the constant it abbreviates: {text}"
    );
}

#[test]
fn an_unbacked_name_prints_unbacked() {
    let file = fixture("tests/machinery/assumptions/predicate.ledger");
    let (code, text) = run(&["primitives", "--certify", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("Short  unbacked"), "{text}");
    assert!(
        counts(&text).contains("unbacked: 2, backed: 0, attributed: 1"),
        "{text}"
    );
}

#[test]
fn an_import_prints_attributed() {
    let file = fixture("tests/machinery/assumptions/import.ledger");
    let (code, text) = run(&["primitives", "--certify", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("Euler_product  attributed"), "{text}");
    assert!(
        counts(&text).contains("unbacked: 0, backed: 0, attributed: 1"),
        "{text}"
    );
}

#[test]
fn a_file_with_none_of_the_three_prints_nothing() {
    let scratch = Scratch::new("nothing");
    let file = scratch.write(
        "proved.ledger",
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let (code, text) = run(&["primitives", "--certify", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.trim_end().ends_with("nothing"), "{text}");
}

/// The three files and the refusal each one must reach, before any tree is written: another system,
/// no `--lean-root`, an identifier with no module, and a module the root has not built.
#[test]
fn a_from_clause_that_resolves_nothing_is_refused() {
    let scratch = Scratch::new("refusals");
    let root = scratch.join("root");
    std::fs::create_dir_all(root.join(".lake/build/lib/lean")).expect("a build directory");
    for (stem, clause, with_root, reason) in [
        (
            "system",
            "from: mathlib:New.Endgame.Short",
            false,
            "names another system",
        ),
        (
            "no-root",
            "from: lean:New.Endgame.Short",
            false,
            "resolves against `--lean-root`",
        ),
        ("no-module", "from: lean:Short", false, "names no module"),
        (
            "unbuilt",
            "from: lean:New.Endgame.Short",
            true,
            "has not built it",
        ),
    ] {
        let file = scratch.write(
            &format!("assumptions/{stem}.ledger"),
            &format!("predicate Short : Complex {clause}\n"),
        );
        let out = scratch.join(&format!("lean-{stem}"));
        let mut arguments = vec!["certify".to_owned(), "--emit-lean".to_owned()];
        arguments.push(out.display().to_string());
        if with_root {
            arguments.push("--lean-root".to_owned());
            arguments.push(root.display().to_string());
        }
        arguments.push(file.display().to_string());
        let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
        let (code, text) = run(&arguments);
        assert_eq!(code, 1, "{stem}: {text}");
        assert!(text.contains(reason), "{stem} must say `{reason}`: {text}");
        assert!(!out.exists() || !out.join("backed.lean").exists(), "{text}");
    }
}

/// The declaration gate is the kernel's, not the parser's: a `from:` is read anywhere and a symbol
/// or predicate outside `assumptions/` or `std/mathlib/` is refused with it.
#[test]
fn a_from_clause_outside_the_trusted_directory_is_refused() {
    let scratch = Scratch::new("gate");
    let file = scratch.write(
        "notes/backed.ledger",
        "predicate Short : Complex from: lean:New.Endgame.Short\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("may be declared only in a file under `assumptions/`"),
        "{text}"
    );
}

/// `check` reads the clause and ignores it: the declaration still checks as it did, and the printed
/// form is the one the parser reads back.
#[test]
fn check_reads_and_ignores_the_clause() {
    let scratch = Scratch::new("check");
    let file = scratch.write(
        "assumptions/backed.ledger",
        "predicate Short : Complex from: lean:New.Endgame.Short\n\nlemma One:\n  prove: Short(i) => Short(i)\n  proof:\n    1. Short(i) => Short(i) by imply_intro\n      2. Short(i) by suppose\n      end\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run(&["show", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("predicate Short : Complex from: lean:New.Endgame.Short"),
        "{text}"
    );
}
