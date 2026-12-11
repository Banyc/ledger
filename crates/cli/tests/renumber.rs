//! `ledger renumber`: a lemma's steps numbered from one, and the numbers its justifications name.

mod harness;

use harness::{library, run, tree};

/// A scratch copy of a fixture, which the verb rewrites in place: the tree's files are inputs.
fn scratch(name: &str) -> std::path::PathBuf {
    let directory = std::env::temp_dir().join(format!("ledger-renumber-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let path = directory.join(name);
    std::fs::copy(tree(&format!("renumber/{name}")), &path).expect("the fixture is copied");
    path
}

fn read(path: &std::path::Path) -> String {
    std::fs::read_to_string(path).expect("the scratch file")
}

#[test]
fn a_proof_the_replay_refuses_is_numbered_and_then_checks() {
    let path = scratch("unnumbered.ledger");
    let file = path.display().to_string();

    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("comes where step"), "{text}");

    let (code, text) = run(&["renumber", &file]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        read(&path),
        concat!(
            "lemma Gap:\n",
            "  prove: 0 = 0 && 1 = 1\n",
            "  proof:\n",
            "    1. 0 = 0 by eq_refl\n",
            "    2. 1 = 1 by eq_refl\n",
            "    3. 0 = 0 && 1 = 1 by and_intro(1, 2)\n",
            "\n",
            "lemma Refs:\n",
            "  prove: 0 = 0 && 1 = 1\n",
            "  proof:\n",
            "    1. 0 = 0 by eq_refl\n",
            "    2. 1 = 1 by eq_refl\n",
            "    3. 0 = 0 && 1 = 1 by and_intro(1, 2)\n",
            "\n",
            "lemma Gap_ref:\n",
            "  prove: 0 < 1 || 0 = 0\n",
            "  proof:\n",
            "    1. 0 = 0 by eq_refl\n",
            "    2. 0 < 1 || 0 = 0 by or_intro_r(1)\n",
        )
    );

    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");

    let numbered = read(&path);
    let (code, _) = run(&["renumber", &file]);
    assert_eq!(code, 0);
    assert_eq!(read(&path), numbered, "a numbered file is unchanged");
    std::fs::remove_dir_all(path.parent().expect("the scratch directory"))
        .expect("the copy is gone");
}

/// A file the parser refuses is refused, and its text is not rewritten.
#[test]
fn a_file_the_parser_refuses_is_not_rewritten() {
    let directory =
        std::env::temp_dir().join(format!("ledger-renumber-bad-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let path = directory.join("refused.ledger");
    std::fs::write(&path, "lemma\n  1. 0 = 0\n").expect("a scratch file");
    let (code, text) = run(&["renumber", &path.display().to_string()]);
    assert_eq!(code, 2, "{text}");
    assert_eq!(
        std::fs::read_to_string(&path).expect("the scratch file"),
        "lemma\n  1. 0 = 0\n"
    );
    std::fs::remove_dir_all(&directory).expect("the scratch directory is gone");
}

/// Every file of the library is already numbered, so the verb leaves each byte of it alone.
#[test]
fn the_library_is_already_numbered() {
    for name in [
        "order/mod.ledger",
        "rational/mod.ledger",
        "real/ring.ledger",
        "int/induction.ledger",
        "int/division.ledger",
        "int/gcd.ledger",
        "int/euclid.ledger",
    ] {
        let directory =
            std::env::temp_dir().join(format!("ledger-renumber-lib-{}", std::process::id()));
        std::fs::create_dir_all(&directory).expect("a scratch directory");
        let path = directory.join("copy.ledger");
        let original = library(name);
        std::fs::copy(&original, &path).expect("the library file is copied");
        let before = std::fs::read(&path).expect("the copy");
        let (code, text) = run(&["renumber", &path.display().to_string()]);
        assert_eq!(code, 0, "{name}: {text}");
        assert_eq!(std::fs::read(&path).expect("the copy"), before, "{name}");
        std::fs::remove_dir_all(&directory).expect("the scratch directory is gone");
    }
}
