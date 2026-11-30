//! `tests/machinery` through Lean: every tree whose module names Lean can import certifies, and the
//! `Any` fixture K4 closes is one of them. Lean is a 5 GB build, so the tests here are `#[ignore]`d:
//! `LEDGER_LEAN=<pin> cargo nextest run --run-ignored only -E 'test(machinery)'`.

use std::path::{Path, PathBuf};

use certify::{Failure, Request, run};

/// Every machinery root and file whose emitted module names Lean resolves.
const ROOTS: [&str; 18] = [
    "aliases.ledger",
    "audit.ledger",
    "file.ledger",
    "forward.ledger",
    "lets.ledger",
    "polynomial.ledger",
    "rules.ledger",
    "sets.ledger",
    "substitution.ledger",
    "assumptions/opaque_sort.ledger",
    "assumptions/predicate.ledger",
    "assumptions/symbol.ledger",
    "assumptions/systems.ledger",
    "assumptions/report/imports/main.ledger",
    "assumptions/report/mixed/main.ledger",
    "assumptions/report/proved/main.ledger",
    "std/mathlib/mod.ledger",
    "tree/main.ledger",
];

/// The three roots whose emitted module a case-insensitive filesystem or Lean's grammar refuses: a
/// `mod lean;` or `mod mathlib;` shadows `Lean` or `Mathlib` on macOS, and a keyword stem is no
/// namespace. The expected text is the imported name, not a step.
const BLOCKED: [(&str, &str); 3] = [
    (
        "generated/assumptions/main.ledger",
        "Lean/Elab/Command.olean",
    ),
    ("assumptions/report/many/main.ledger", "Stack overflow"),
    ("assumptions/import.ledger", "unexpected token 'import'"),
];

fn root(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery")
        .join(name)
}

/// The pin package Lean runs in.
fn pin() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("lean")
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
fn the_three_blocked_roots_name_a_module_the_host_cannot_import() {
    for (name, cause) in BLOCKED {
        let failure = certify(&root(name)).expect_err("the module name does not resolve");
        assert!(
            failure.message().contains(cause),
            "{name} must fail on `{cause}`: {}",
            failure.message()
        );
    }
}
