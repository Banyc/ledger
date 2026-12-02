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
        "std/trusted/wrong_sort.ledger",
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
        "std/trusted/wrong_arity.ledger",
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

/// A `source:` clause is the pin's theorem, so each emitted `theorem` closes by
/// `exact Test.Seq.Name`: a permutation law, the guarded successor law, and a law over the
/// `All_positive` and `All_irreducible` predicates, whose statements are set-bounded `∀`s.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn an_imported_sequence_law_is_proved_by_the_pin() {
    let scratch = Scratch::new("imported");
    let file = scratch.write(
        "std/trusted/seq.ledger",
        concat!(
            "predicate Perm : Seq Int -> Seq Int\n",
            "\n",
            "def Range(n) = {k in Z: (0 < k || 0 = k) && k < n}\n",
            "\n",
            "def Divides(a, b) = some k in Z: b = a * k\n",
            "\n",
            "def Irreducible(p) =\n",
            "  !(p = 1) && !(p = 0 - 1) &&\n",
            "  (all d in Z: Divides(d, p) => d = 1 || d = 0 - 1 || d = p || d = 0 - p)\n",
            "\n",
            "def All_positive(xs) = all j in Range(length(xs)): 0 < nth(xs, j)\n",
            "\n",
            "def All_irreducible(xs) = all j in Range(length(xs)): Irreducible(nth(xs, j))\n",
            "\n",
            "lemma Perm_refl:\n",
            "  prove: all xs in Seq Int: Perm(xs, xs)\n",
            "  source: lean:Test.Seq.Perm_refl\n",
            "\n",
            "lemma Nth_succ:\n",
            "  prove:\n",
            "    all t in Z: all xs in Seq Int: all k in Z:\n",
            "      k in Range(length(xs)) => nth(cons(t, xs), k + 1) = nth(xs, k)\n",
            "  source: lean:Test.Seq.Nth_succ\n",
            "\n",
            "lemma Perm_preserves:\n",
            "  prove:\n",
            "    all xs in Seq Int: all ys in Seq Int: Perm(xs, ys) =>\n",
            "      (All_positive(xs) => All_positive(ys)) && (All_irreducible(xs) => All_irreducible(ys))\n",
            "  source: lean:Test.Seq.Perm_preserves\n",
        ),
    );
    certify(&file).unwrap_or_else(|failure| panic!("{}", failure.message()));
}
