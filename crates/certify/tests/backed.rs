//! `from:` through Lean: a backed name abbreviates the definition the clause names, and a wrong
//! arity or sort fails Lean's elaboration under the declaration's line. Lean is a 5 GB build, so
//! every test here is `#[ignore]`d: `LEDGER_LEAN=<pin> cargo nextest run --run-ignored`.

use std::path::{Path, PathBuf};

use certify::{Failure, Request, run};

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!(
            "ledger-certify-backed-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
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

/// The pin package, which builds `Test/Defs.lean`: `Test.Defs.Short` is a `Prop`, `Test.Defs.zeta`
/// a `ℂ → ℂ`, and `Test.Defs.ill` a `ℂ → ℝ` for the case Lean must refuse.
fn pin() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("lean")
}

/// Certify one root, Lean included, against the pin package.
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
fn a_backed_predicate_and_symbol_certify() {
    let scratch = Scratch::new("backed");
    let file = scratch.write(
        "assumptions/backed.ledger",
        concat!(
            "predicate Short from: lean:Test.Defs.Short\n",
            "\n",
            "symbol zeta : Complex -> Complex from: lean:Test.Defs.zeta\n",
            "\n",
            "lemma The_backed_predicate_implies_itself:\n",
            "  prove: Short => Short\n",
            "  proof:\n",
            "    1. Short => Short by imply_intro\n",
            "      2. Short by suppose\n",
            "      end\n",
            "\n",
            "lemma The_backed_symbol_is_a_function:\n",
            "  prove: zeta(i) = zeta(i)\n",
            "  proof:\n",
            "    1. zeta(i) = zeta(i) by eq_refl\n",
        ),
    );
    certify(&file).unwrap_or_else(|failure| panic!("{}", failure.message()));
}

/// A definition of the wrong sort fails the abbreviation Lean elaborates, and the refusal names the
/// `.ledger` declaration's line, not the emitted position.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_definition_of_the_wrong_sort_fails_under_the_declaration_line() {
    let scratch = Scratch::new("wrong-sort");
    let file = scratch.write(
        "assumptions/wrong_sort.ledger",
        concat!(
            "symbol zeta : Complex -> Complex from: lean:Test.Defs.ill\n",
            "\n",
            "lemma Uses:\n",
            "  prove: zeta(i) = zeta(i)\n",
            "  proof:\n",
            "    1. zeta(i) = zeta(i) by eq_refl\n",
        ),
    );
    let failure = certify(&file).expect_err("Lean refuses the abbreviation's type");
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    let site = format!("{}:1", file.display());
    assert!(
        refusals
            .iter()
            .any(|refusal| refusal.site.unit == site && !refusal.reason.is_empty()),
        "the refusal names the declaration at {site}: {refusals:?}"
    );
}

/// A definition of the wrong arity fails the same elaboration under the declaration's line.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_definition_of_the_wrong_arity_fails_under_the_declaration_line() {
    let scratch = Scratch::new("wrong-arity");
    let file = scratch.write(
        "assumptions/wrong_arity.ledger",
        concat!(
            "symbol zeta : Complex -> Complex -> Complex from: lean:Test.Defs.zeta\n",
            "\n",
            "lemma Uses:\n",
            "  prove: zeta(i, i) = zeta(i, i)\n",
            "  proof:\n",
            "    1. zeta(i, i) = zeta(i, i) by eq_refl\n",
        ),
    );
    let failure = certify(&file).expect_err("Lean refuses the abbreviation's arity");
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    let site = format!("{}:1", file.display());
    assert!(
        refusals.iter().any(|refusal| refusal.site.unit == site),
        "the refusal names the declaration at {site}: {refusals:?}"
    );
}
