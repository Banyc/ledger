//! `ledger gen --lean`: a Lean tree read into a ledger tree, one attributed declaration per
//! `theorem` or `lemma`. The fixture is `tests/machinery/lean`, and `tests/machinery/generated` is
//! the tree it emits, byte for byte, so the shape is pinned by a test rather than by a commit.

mod harness;

use std::path::{Path, PathBuf};

use harness::{run, tree};

/// A scratch directory named `assumptions`, since that is where a predicate may be declared.
fn scratch(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("ledger-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    root.join("assumptions")
}

fn generate(out: &Path) -> (i32, String) {
    run(&[
        "gen",
        "--lean",
        &tree("machinery/lean"),
        "--out",
        &out.display().to_string(),
    ])
}

fn files(directory: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(directory).expect("the directory is read") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            found.extend(files(&path));
        } else {
            found.push(path);
        }
    }
    found.sort();
    found
}

#[test]
fn a_lean_tree_becomes_one_file_per_module_and_the_rest_is_reported() {
    let out = scratch("gen-report");
    let (code, text) = generate(&out);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(
            "4 mod units, 2 files, 3 declarations, all attributed, 2 skipped: 1 already declared, 1 \
             not a ledger name"
        ),
        "{text}"
    );
    assert!(
        text.contains("skipped New.Main: New.zeros_on_line (maps to New_zeros_on_line"),
        "{text}"
    );
    assert!(
        text.contains("skipped New.Main: primed' (not a ledger name)"),
        "{text}"
    );
    std::fs::remove_dir_all(out.parent().expect("a parent")).expect("the scratch tree is gone");
}

#[test]
fn the_emitted_shape_is_the_sample_the_tree_holds() {
    let out = scratch("gen-shape");
    let (code, text) = generate(&out);
    assert_eq!(code, 0, "{text}");
    let sample = tree("machinery/generated/assumptions");
    let sample = Path::new(&sample);
    let emitted = files(&out);
    assert!(!emitted.is_empty(), "the generator emitted nothing");
    for path in &emitted {
        let relative = path
            .strip_prefix(&out)
            .expect("a path below the out directory");
        let pinned = sample.join(relative);
        let written = std::fs::read_to_string(path).expect("an emitted file");
        let expected = std::fs::read_to_string(&pinned)
            .unwrap_or_else(|error| panic!("{}: {error}", pinned.display()));
        assert_eq!(written, expected, "{}", path.display());
    }
    std::fs::remove_dir_all(out.parent().expect("a parent")).expect("the scratch tree is gone");
}

/// The written tree is one tree before the run ends: the sample is read from its root, and the
/// generator is pinned to make the same tree the sample holds.
#[test]
fn the_emitted_tree_is_one_tree() {
    let out = scratch("gen-tree");
    let (code, text) = generate(&out);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run(&["structure", &out.join("main.ledger").display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        concat!(
            "crate = main.ledger\n",
            "crate::lean = lean/mod.ledger\n",
            "crate::lean::New = lean/New/mod.ledger\n",
            "crate::lean::Statements = lean/Statements.ledger\n",
            "crate::lean::New::Main = lean/New/Main.ledger\n",
        )
    );
    std::fs::remove_dir_all(out.parent().expect("a parent")).expect("the scratch tree is gone");
}

/// Lean writes `Foo.lean` beside `Foo/Bar.lean`, so one `mod Foo;` cannot reach both: the file
/// takes the `_` and the tree reaches every module, since a directory cannot be renamed for a file
/// that sits beside it.
#[test]
fn a_file_and_a_directory_of_one_name_are_both_reached() {
    let root = std::env::temp_dir().join(format!("ledger-gen-both-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(lean.join("New")).expect("a scratch tree");
    std::fs::write(lean.join("New.lean"), "lemma whole : True := trivial\n").expect("the module");
    std::fs::write(
        lean.join("New/Main.lean"),
        "lemma nested : True := trivial\n",
    )
    .expect("the nested module");
    let out = root.join("assumptions");
    let (code, text) = run(&[
        "gen",
        "--lean",
        &lean.display().to_string(),
        "--out",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        "4 mod units, 2 files, 2 declarations, all attributed, 0 skipped\n"
    );
    let wiring = std::fs::read_to_string(out.join("lean/mod.ledger")).expect("the wiring");
    assert_eq!(
        wiring,
        "# The modules of lean: one `mod` per file and directory below it.\nmod New;\nmod New_;\n"
    );
    let (code, text) = run(&["structure", &out.join("main.ledger").display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("crate::lean::New = lean/New/mod.ledger")
            && text.contains("crate::lean::New_ = lean/New_.ledger"),
        "{text}"
    );
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// A Mathlib-shaped tree: a doc comment whose prose reaches the first column and begins `theorem`,
/// an attribute on the line before its keyword, `protected` and `public` modifiers, a unicode name,
/// and a module named after a keyword beside a directory of its own name.
#[test]
fn a_mathlib_tree_is_generated_and_verified() {
    let out = scratch("gen-mathlib");
    let lean = tree("machinery/mathlib");
    let (code, text) = run(&["gen", "--lean", &lean, "--out", &out.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("skipped Rat: mul_lt_l₀' (not a ledger name)\n"),
        "{text}"
    );
    assert!(
        text.contains(
            "7 mod units, 4 files, 9 declarations, all attributed, 1 skipped: 1 not a ledger name"
        ),
        "{text}"
    );
    let wiring = std::fs::read_to_string(out.join("lean/mod.ledger")).expect("the wiring");
    assert_eq!(
        wiring,
        concat!(
            "# The modules of lean: one `mod` per file and directory below it.\n",
            "mod Rat_;\nmod Rat__;\nmod Set;\nmod Set_;\n",
        )
    );
    let rat = std::fs::read_to_string(out.join("lean/Rat__.ledger")).expect("the keyword module");
    assert_eq!(rat.matches("  source: lean:Rat.").count(), 6, "{rat}");
    assert!(rat.contains("predicate mul_lt_l₀ : Real\n"), "{rat}");
    assert!(
        rat.contains("source: lean:Rat.Rat.ofInt_zero\n")
            && rat.contains("source: lean:Rat.hidden\n"),
        "{rat}"
    );
    let (code, text) = run(&["verify", &out.display().to_string(), "--lean", &lean]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(text, "cited 9, resolved 9, unresolved 0, not-checkable 0\n");
    let (code, text) = run(&["structure", &out.join("main.ledger").display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(text.lines().count(), 8, "{text}");
    std::fs::remove_dir_all(out.parent().expect("a parent")).expect("the scratch tree is gone");
}

#[test]
fn the_same_tree_in_gives_the_same_bytes_out() {
    let first = scratch("gen-first");
    let second = scratch("gen-second");
    assert_eq!(generate(&first).0, 0);
    assert_eq!(generate(&second).0, 0);
    let one = files(&first);
    let two = files(&second);
    assert_eq!(one.len(), two.len());
    for (one, two) in one.iter().zip(&two) {
        assert_eq!(
            std::fs::read(one).expect("the first tree"),
            std::fs::read(two).expect("the second tree"),
            "{}",
            one.display()
        );
    }
    for out in [&first, &second] {
        std::fs::remove_dir_all(out.parent().expect("a parent")).expect("the scratch tree is gone");
    }
}

#[test]
fn the_emitted_tree_checks() {
    let sample = tree("machinery/generated/assumptions");
    let emitted = files(Path::new(&sample));
    assert!(!emitted.is_empty(), "the sample holds nothing");
    let arguments: Vec<String> = emitted
        .iter()
        .map(|path| path.display().to_string())
        .collect();
    let mut command: Vec<&str> = vec!["check"];
    command.extend(arguments.iter().map(String::as_str));
    let (code, text) = run(&command);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn an_out_directory_outside_assumptions_is_refused() {
    let root = std::env::temp_dir().join(format!("ledger-gen-out-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let (code, text) = generate(&root);
    assert_eq!(code, 2, "{text}");
    assert!(
        text.contains("`--out` must sit under a directory named `assumptions` or `std/mathlib`"),
        "{text}"
    );
    assert!(!root.exists(), "nothing is written: {}", root.display());
}

/// A module component that no `mod` line can name exits `1`, and writes no file.
#[test]
fn a_lean_tree_that_cannot_be_wired_exits_one_and_writes_nothing() {
    let root = std::env::temp_dir().join(format!("ledger-gen-refused-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(lean.join("My Dir")).expect("a scratch tree");
    std::fs::write(lean.join("My Dir/Mod.lean"), "lemma x : True := trivial\n")
        .expect("the module");
    let out = root.join("assumptions");
    let (code, text) = run(&[
        "gen",
        "--lean",
        &lean.display().to_string(),
        "--out",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("cannot be a `mod` name"), "{text}");
    assert!(!out.exists(), "nothing is written: {text}");
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// A Lean tree with no `.lean` file under it still emits the file `main.ledger`'s `mod lean;`
/// names, so the tree the run writes is the tree `structure` reads: no module below the root is a
/// report of `0 files`, not a root whose own `mod` reaches nothing.
#[test]
fn an_empty_lean_tree_is_one_tree() {
    let root = std::env::temp_dir().join(format!("ledger-gen-empty-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(&lean).expect("a scratch tree");
    let out = root.join("assumptions");
    let (code, text) = run(&[
        "gen",
        "--lean",
        &lean.display().to_string(),
        "--out",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        "1 mod units, 0 files, 0 declarations, all attributed, 0 skipped\n"
    );
    let (code, text) = run(&["structure", &out.join("main.ledger").display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(text, "crate = main.ledger\ncrate::lean = lean/mod.ledger\n");
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// A module named like a ledger keyword is written with a trailing `_`, the citation keeps the Lean
/// path, and the emitted tree reaches the file: one module named `Rat` does not refuse the tree.
#[test]
fn a_module_named_like_a_keyword_is_escaped_and_the_tree_reaches_it() {
    let root = std::env::temp_dir().join(format!("ledger-gen-keyword-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(&lean).expect("a scratch tree");
    std::fs::write(lean.join("Rat.lean"), "lemma rat_decl : True := trivial\n")
        .expect("the module");
    let out = root.join("assumptions");
    let (code, text) = run(&[
        "gen",
        "--lean",
        &lean.display().to_string(),
        "--out",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let wiring = std::fs::read_to_string(out.join("lean/mod.ledger")).expect("the wiring");
    assert!(wiring.ends_with("mod Rat_;\n"), "{wiring}");
    let file = std::fs::read_to_string(out.join("lean/Rat_.ledger")).expect("the file");
    assert!(file.contains("source: lean:Rat.rat_decl"), "{file}");
    let (code, text) = run(&["structure", &out.join("main.ledger").display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("crate::lean::Rat_ = lean/Rat_.ledger"),
        "{text}"
    );
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}
