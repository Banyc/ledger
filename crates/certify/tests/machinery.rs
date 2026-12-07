//! `tests/machinery` through Lean: every tree whose module names Lean can import certifies, and the
//! `Any` fixture K4 closes is one of them. Lean is a 5 GB build, so the tests here are `#[ignore]`d:
//! `LEDGER_LEAN=<pin> cargo nextest run --run-ignored only -E 'test(machinery)'`.

use std::path::{Path, PathBuf};

use certify::{Failure, Request, run};

/// Every machinery root and file whose emitted module names Lean resolves.
const ROOTS: [&str; 19] = [
    "aliases.ledger",
    "audit.ledger",
    "file.ledger",
    "forward.ledger",
    "lets.ledger",
    "polynomial.ledger",
    "rules.ledger",
    "sets.ledger",
    "substitution.ledger",
    "std/trusted/opaque_sort.ledger",
    "std/trusted/product_sort.ledger",
    "std/trusted/predicate.ledger",
    "std/trusted/symbol.ledger",
    "std/trusted/systems.ledger",
    "std/trusted/report/imports/main.ledger",
    "std/trusted/report/mixed/main.ledger",
    "std/trusted/report/proved/main.ledger",
    "std/mathlib/mod.ledger",
    "tree/main.ledger",
];

/// The two roots whose emitted module name a filesystem that folds case collapses onto Lean's own:
/// `lean` onto `Lean`, `mathlib` onto `Mathlib`. The expected text is the imported name, not a step.
const COLLIDING: [(&str, &str); 2] = [
    (
        "generated/std/trusted/main.ledger",
        "Lean/Elab/Command.olean",
    ),
    ("std/trusted/report/many/main.ledger", "Stack overflow"),
];

/// The one root every host refuses, because a stem is the module name and `import` is a keyword.
const KEYWORD: (&str, &str) = ("std/trusted/import.ledger", "unexpected token 'import'");

fn root(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery")
        .join(name)
}

/// The pin package Lean runs in.
fn pin() -> PathBuf {
    certify::lean::pin_directory()
}

fn certify(root: &Path) -> Result<(), Failure> {
    run(&Request {
        roots: std::slice::from_ref(&root.to_path_buf()),
        out: None,
        lean_root: Some(&pin()),
        audit: false,
        core: false,
        run: true,
    })
    .map(|_| ())
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn every_machinery_root_certifies() {
    for name in ROOTS {
        let path = root(name);
        certify(&path).unwrap_or_else(|failure| panic!("{name}: {}", failure.message()));
    }
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_colliding_module_name_follows_the_filesystem() {
    let folding = folding();
    for (name, cause) in COLLIDING {
        let outcome = certify(&root(name));
        if folding {
            let failure = outcome.expect_err("the module name folds onto Lean's own");
            assert!(
                failure.message().contains(cause),
                "{name} must fail on `{cause}`: {}",
                failure.message()
            );
        } else {
            outcome.unwrap_or_else(|failure| panic!("{name}: {}", failure.message()));
        }
    }
}

/// Whether the filesystem holding the emitted tree tells cases apart: the two names above differ
/// from `Lean` and `Mathlib` in case alone, so this is the whole of the waiver's claim.
fn folding() -> bool {
    let directory =
        std::env::temp_dir().join(format!("ledger-certify-fold-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    std::fs::write(directory.join("lean.probe"), "").expect("a probe file");
    let folds = directory.join("Lean.probe").exists();
    let _ = std::fs::remove_dir_all(&directory);
    folds
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_keyword_stem_is_no_namespace_on_any_host() {
    let (name, cause) = KEYWORD;
    let failure = certify(&root(name)).expect_err("a keyword is no namespace");
    assert!(
        failure.message().contains(cause),
        "{name} must fail on `{cause}`: {}",
        failure.message()
    );
}
