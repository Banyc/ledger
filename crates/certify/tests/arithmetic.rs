//! The arithmetic emitters: the tactic each rule writes, the `≤` the comparison shapes are rewritten
//! to first, and Lean accepting the certificates. The tests that call Lean are `#[ignore]`d:
//! `LEDGER_LEAN=<pin> cargo nextest run --run-ignored only -E 'test(arithmetic)'`.

use std::path::{Path, PathBuf};

use certify::{Failure, Report, Request, run};

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!(
            "ledger-certify-arithmetic-{}-{name}",
            std::process::id()
        ));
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

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(name)
}

/// The fixtures whose steps are all arithmetic rules, and the tactic each one's steps must write.
fn arithmetic() -> Vec<(PathBuf, Vec<&'static str>)> {
    vec![
        (
            fixture("tests/notes/arithmetic/integer.ledger"),
            vec!["omega"],
        ),
        (
            fixture("tests/notes/arithmetic/rational.ledger"),
            vec!["linarith", "omega"],
        ),
        (
            fixture("tests/notes/arithmetic/complex.ledger"),
            vec![
                "apply Complex.ext",
                "Complex.ext_iff.mp",
                "simp only [Complex.add_re",
                "<;> linarith",
            ],
        ),
        (
            fixture("tests/machinery/polynomial.ledger"),
            vec![
                "nlinarith",
                "have h1' := not_lt.mp h1",
                "have h2' := le_iff_lt_or_eq.mpr h2",
                "rw [← le_iff_lt_or_eq]",
            ],
        ),
    ]
}

/// The `ring` an identity writes, and the `Nat.find` a well-ordering step writes. The tree's own
/// well-ordering steps sit behind the citing and `use` cases another change lands, so the recipe is
/// pinned here.
const IDENTITY: &str = "\
lemma Identity(a, b):
  prove: a = b * 0 + a
  proof:
    1. a = b * 0 + a by ring
";

const LEAST: &str = "\
lemma Least(A, t):
  given 1: t in A
  given 2: all v in A: 0 < v || 0 = v
  prove: some b in A: all n in A: b < n || b = n
  proof:
    3. some b in A: all n in A: b < n || b = n by well_ordering(1, 2) [A]
";

/// Emit one root: Lean is not called, so the offline gate and the caller differ only in that.
fn emit(root: &Path, out: &Path) -> Result<Report, Failure> {
    run(&Request {
        roots: std::slice::from_ref(&root.to_path_buf()),
        out: Some(out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
}

fn text(report: &Report) -> String {
    report
        .modules
        .iter()
        .map(|module| std::fs::read_to_string(module).expect("an emitted module"))
        .collect()
}

#[test]
fn every_arithmetic_rule_writes_its_tactic() {
    for (root, tactics) in arithmetic() {
        let scratch = Scratch::new("tactics");
        let report = emit(&root, &scratch.join("lean"))
            .unwrap_or_else(|failure| panic!("{}: {}", root.display(), failure.message()));
        let emitted = text(&report);
        assert!(
            !emitted.contains("skip"),
            "{} still emits `skip`:\n{emitted}",
            root.display()
        );
        for tactic in tactics {
            assert!(
                emitted.contains(tactic),
                "{} does not emit `{tactic}`:\n{emitted}",
                root.display()
            );
        }
    }
}

/// The one theorem of an emitted module, from its header to the next one.
fn theorem<'a>(emitted: &'a str, name: &str) -> &'a str {
    let header = format!("{name} ");
    emitted
        .split("\ntheorem ")
        .find(|block| block.starts_with(&header))
        .unwrap_or_else(|| panic!("the emitted text has no `{name}`:\n{emitted}"))
}

/// A goal that compares at `Complex` is no constraint's: `nlinarith` has no `ℂ` instance, so the step
/// writes `Complex.ext`'s two coordinates and each coordinate is one `linarith`. The fixture is the
/// shape gate's accepted tree, and a fact at another sort is left whole rather than split.
#[test]
fn a_step_at_complex_is_split_into_its_coordinates() {
    let scratch = Scratch::new("coordinates");
    let root = fixture("tests/shape/accepted.ledger");
    let report = emit(&root, &scratch.join("lean"))
        .unwrap_or_else(|failure| panic!("{}: {}", root.display(), failure.message()));
    let emitted = text(&report);
    let block = theorem(&emitted, "A_complex_linear_constraint");
    for tactic in [
        "obtain ⟨h1re, h1im⟩ := Complex.ext_iff.mp h1",
        "apply Complex.ext",
        "<;> linarith",
    ] {
        assert!(
            block.contains(tactic),
            "the step writes no `{tactic}`:\n{block}"
        );
    }
    assert!(
        !block.contains("nlinarith"),
        "the step writes the tactic `ℂ` has no instance for:\n{block}"
    );
}

#[test]
fn an_identity_is_ring_and_well_ordering_is_nat_find() {
    let scratch = Scratch::new("identity");
    let identity = scratch.write("identity.ledger", IDENTITY);
    let least = scratch.write("least.ledger", LEAST);
    for (root, tactics) in [
        (&identity, vec!["ring"]),
        (
            &least,
            vec![
                "Nat.find",
                "Classical.decPred",
                "Nat.find_min'",
                "le_iff_lt_or_eq.mpr",
                "omega",
            ],
        ),
    ] {
        let report = emit(root, &scratch.join("lean"))
            .unwrap_or_else(|failure| panic!("{}: {}", root.display(), failure.message()));
        let emitted = text(&report);
        for tactic in tactics {
            assert!(
                emitted.contains(tactic),
                "{} does not emit `{tactic}`:\n{emitted}",
                root.display()
            );
        }
    }
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn every_arithmetic_fixture_certifies() {
    let scratch = Scratch::new("lean-tactics");
    let mut roots = arithmetic()
        .into_iter()
        .map(|(root, _)| root)
        .collect::<Vec<_>>();
    roots.push(scratch.write("identity.ledger", IDENTITY));
    roots.push(scratch.write("least.ledger", LEAST));
    for (index, root) in roots.iter().enumerate() {
        let out = scratch.join(&format!("lean-{index}"));
        let report = emit(root, &out)
            .unwrap_or_else(|failure| panic!("{}: {}", root.display(), failure.message()));
        certify::lean::check(&report, None)
            .unwrap_or_else(|failure| panic!("{}: {}", root.display(), failure.message()));
    }
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_deleted_tactic_is_refused_at_the_ledger_step_that_wrote_it() {
    let scratch = Scratch::new("deleted-tactic");
    let root = fixture("tests/machinery/polynomial.ledger");
    let out = scratch.join("lean");
    let report = emit(&root, &out).expect("the fixture emits");
    let module = out.join("polynomial.lean");
    let written = std::fs::read_to_string(&module).expect("the emitted module");
    let lines: Vec<&str> = written.lines().collect();
    let marked = lines
        .iter()
        .position(|line| line.contains(":25:5"))
        .expect("step 5's marker");
    let at = marked
        + lines[marked..]
            .iter()
            .position(|line| line.trim() == "nlinarith")
            .expect("step 5's `nlinarith`");
    let mut broken = lines.clone();
    broken[at] = "    skip";
    std::fs::write(&module, broken.join("\n")).expect("the mutated module");
    let failure = certify::lean::check(&report, None).expect_err("the run refuses the tree");
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    let step = format!("{}:25 step 5: ", root.display());
    assert!(
        refusals
            .iter()
            .any(|refusal| refusal.to_string().starts_with(&step)),
        "{refusals:?}"
    );
}
