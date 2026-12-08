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

/// The pin package: `Ledger.length` is a `List` of any element to a `ℤ`, `Ledger.Range` a `ℤ`
/// predicate through `Set`, and `Ledger.length_eq` the one theorem the base states, so a `from:` and a
/// `source:` clause both reach a declaration the pin built.
fn pin() -> PathBuf {
    certify::lean::pin_directory()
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
        "std/trusted/backed.ledger",
        concat!(
            "predicate Below : Int -> Int from: lean:Ledger.Range\n",
            "\n",
            "symbol len : Seq Int -> Int from: lean:Ledger.length\n",
            "\n",
            "lemma The_backed_predicate_implies_itself:\n",
            "  prove: all a in Z: all n in Z: Below(a, n) => Below(a, n)\n",
            "  proof:\n",
            "    1. all a in Z: all n in Z: Below(a, n) => Below(a, n) by all_intro\n",
            "      2. a in Z by intro\n",
            "      3. all n in Z: Below(a, n) => Below(a, n) by all_intro\n",
            "        4. n in Z by intro\n",
            "        5. Below(a, n) => Below(a, n) by imply_intro\n",
            "          6. Below(a, n) by suppose\n",
            "          end\n",
            "        end\n",
            "      end\n",
            "\n",
            "lemma The_backed_symbol_is_a_function:\n",
            "  prove: all xs in Seq Int: len(xs) = len(xs)\n",
            "  proof:\n",
            "    1. all xs in Seq Int: len(xs) = len(xs) by all_intro\n",
            "      2. xs in Seq Int by intro\n",
            "      3. len(xs) = len(xs) by eq_refl\n",
            "      end\n",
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
        "std/trusted/wrong_sort.ledger",
        concat!(
            "symbol len : Seq Int -> Real from: lean:Ledger.length\n",
            "\n",
            "lemma Uses:\n",
            "  prove: len(nil) = len(nil)\n",
            "  proof:\n",
            "    1. len(nil) = len(nil) by eq_refl\n",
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
        "std/trusted/wrong_arity.ledger",
        concat!(
            "symbol len : Seq Int -> Seq Int -> Int from: lean:Ledger.length\n",
            "\n",
            "lemma Uses:\n",
            "  prove: all xs in Seq Int: all ys in Seq Int: len(xs, ys) = len(xs, ys)\n",
            "  proof:\n",
            "    1. all xs in Seq Int: all ys in Seq Int: len(xs, ys) = len(xs, ys) by all_intro\n",
            "      2. xs in Seq Int by intro\n",
            "      3. all ys in Seq Int: len(xs, ys) = len(xs, ys) by all_intro\n",
            "        4. ys in Seq Int by intro\n",
            "        5. len(xs, ys) = len(xs, ys) by eq_refl\n",
            "        end\n",
            "      end\n",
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

/// A `source:` clause is the pin's theorem, so the emitted `theorem` closes by
/// `exact Ledger.length_eq`: the fact the base states, read at the empty sequence the step writes.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn an_imported_base_fact_is_proved_by_the_pin() {
    let scratch = Scratch::new("imported");
    let file = scratch.write(
        "std/trusted/seq.ledger",
        concat!(
            "symbol len : Seq Int -> Int from: lean:Ledger.length\n",
            "\n",
            "lemma Length_of_empty:\n",
            "  prove: len(nil) = 0\n",
            "  source: lean:Ledger.length_eq\n",
        ),
    );
    certify(&file).unwrap_or_else(|failure| panic!("{}", failure.message()));
}
