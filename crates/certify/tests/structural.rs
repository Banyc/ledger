//! Opaque carriers through Lean: `certify` emits a carrier as the Lean type its `from:` clause
//! names, a member's set constant as `Set.univ` there, and the module it names. Lean is a 5 GB
//! build, so every test here is `#[ignore]`d: `LEDGER_LEAN=<pin> cargo nextest run --run-ignored`.

use std::path::{Path, PathBuf};

use certify::{Failure, Report, Request, run};

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!(
            "ledger-certify-structural-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A fixture of the trusted base, which is the only tree a carrier may be declared in.
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/assumptions")
        .join(name)
}

/// The package a `from:` clause resolves against: an identifier resolves an `.olean` under
/// `.lake/build/lib/lean`, the pin's own build holds `Test` alone, and its Mathlib is a package Lake
/// built under `.lake/packages`.
fn mathlib() -> PathBuf {
    certify::lean::pin_directory().join(".lake/packages/mathlib")
}

fn certify(root: &Path, out: Option<&Path>) -> Result<Report, Failure> {
    run(&Request {
        roots: std::slice::from_ref(&root.to_path_buf()),
        out,
        lean_root: Some(&mathlib()),
        audit: false,
        core: false,
        run: true,
    })
}

/// The text the run emitted for a fixture: the one module named by the file's stem.
fn module(report: &Report, name: &str) -> String {
    let path = report
        .modules
        .iter()
        .find(|module| module.file_stem().is_some_and(|stem| stem == name))
        .unwrap_or_else(|| panic!("{name} wrote no module: {:?}", report.modules));
    std::fs::read_to_string(path).expect("the emitted module is read")
}

/// The line the `.ledger` file writes a declaration at, so a refusal is read back to it.
fn declaration_line(file: &Path, header: &str) -> usize {
    std::fs::read_to_string(file)
        .expect("the fixture is read")
        .lines()
        .position(|line| line.trim_start().starts_with(header))
        .expect("the fixture writes the declaration")
        + 1
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_backed_carrier_is_the_lean_type_its_from_clause_names() {
    let scratch = Scratch::new("backed-carrier");
    let file = fixture("opaque_carrier_backed.ledger");
    let report =
        certify(&file, Some(&scratch.0)).unwrap_or_else(|failure| panic!("{}", failure.message()));
    let text = module(&report, "opaque_carrier_backed");
    for line in [
        "import Mathlib.Tactic.Linarith\n",
        "abbrev Monom : Type := Mathlib.Tactic.Linarith.Monom\n",
        "abbrev Sum : Type := Mathlib.Tactic.Linarith.Sum\n",
        "abbrev sum_of : Monom → Sum := Mathlib.Tactic.Linarith.SumOfMonom\n",
        "theorem The_carrier_is_a_set_constant (m : Monom) (h1 : m ∈ (Set.univ : Set Monom)) : \
         sum_of m ∈ (Set.univ : Set Sum)",
        "theorem The_carrier_is_quantified_over (m : Monom) (h1 : m ∈ (Set.univ : Set Monom)) : \
         ∀ z, z ∈ (Set.univ : Set Monom) → (z = z)",
    ] {
        assert!(text.contains(line), "{line:?} is not in\n{text}");
    }
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn an_unbacked_carrier_is_an_axiom_lean_takes_on_trust() {
    let scratch = Scratch::new("unbacked-carrier");
    let file = fixture("opaque_carrier_unbacked.ledger");
    let report =
        certify(&file, Some(&scratch.0)).unwrap_or_else(|failure| panic!("{}", failure.message()));
    let text = module(&report, "opaque_carrier_unbacked");
    assert!(text.contains("axiom G : Type\n"), "{text}");
    assert!(!text.contains("abbrev G :"), "{text}");
    assert!(
        text.contains("∀ z, z ∈ (Set.univ : Set G) → (z = z)"),
        "{text}"
    );
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_from_of_the_wrong_type_fails_under_the_declaration_line() {
    let file = fixture("opaque_carrier_mistyped.ledger");
    let failure = certify(&file, None).expect_err("a function is not a type");
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    let site = format!(
        "{}:{}",
        file.display(),
        declaration_line(&file, "opaque Bad")
    );
    assert!(
        refusals
            .iter()
            .any(|refusal| refusal.site.unit == site && !refusal.reason.is_empty()),
        "the refusal names the declaration at {site}: {refusals:?}"
    );
}
