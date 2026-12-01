//! `primitives --certify`, the `from:` clause `check` ignores and `certify` resolves, and the release
//! gate: `std/` and `assumptions/` certify, and the cases that run Lean are `#[ignore]`d behind
//! `LEDGER_LEAN`.

mod harness;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use harness::{run, run_with};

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

/// The group toy tree: a carrier Lean names, two operations on it, and the laws Mathlib proves.
fn structural() -> String {
    fixture("tests/structure/std/mathlib/structural.ledger")
}

/// The package a `from:` clause resolves against: the pin's own build holds `Test` alone, and its
/// Mathlib is a package Lake built under `.lake/packages`.
fn mathlib() -> PathBuf {
    certify::lean::pin_directory().join(".lake/packages/mathlib")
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

/// A carrier is a name the trusted base grows: it is one Lean type, so the count says whether the
/// declaration names it.
#[test]
fn a_carrier_prints_backed_with_the_type_it_names() {
    let file = fixture("tests/machinery/assumptions/opaque_carrier.ledger");
    let (code, text) = run(&["primitives", "--certify", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("Group  backed: lean:Algebra.Group"),
        "the carrier names its Lean type: {text}"
    );
    assert!(
        counts(&text).contains("unbacked: 3, backed: 1, attributed: 0"),
        "{text}"
    );
}

/// The group toy tree's trust: the carrier the `from:` clause backs, the two operations nothing
/// defines, and the three laws attributed to Lean. A toy tree whose laws are all imported would
/// otherwise read as proved.
#[test]
fn the_group_toy_tree_counts_the_carrier_and_the_attributed_laws() {
    let file = structural();
    let (code, text) = run(&["primitives", "--certify", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("Group  backed: lean:Mathlib.Tactic.Linarith.Sum"),
        "the carrier names its Lean type: {text}"
    );
    for law in ["Assoc", "Mul_one", "One_mul"] {
        assert!(
            text.contains(&format!("{law}  attributed")),
            "{law} is attributed to Lean: {text}"
        );
    }
    assert!(
        counts(&text).contains("unbacked: 2, backed: 1, attributed: 3"),
        "{text}"
    );
}

/// The 99% path pays nothing: a file with no carrier and no import audits no carrier, counts
/// nothing, and emits no `abbrev` or `axiom` of its own. Two runs write the same bytes.
#[test]
fn a_core_file_pays_nothing_for_the_trusted_base() {
    let file = fixture("std/order.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("audit opaque"), "{text}");
    assert!(!text.contains("imported:"), "{text}");
    let (code, text) = run(&["primitives", "--certify", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.trim_end().ends_with("nothing"), "{text}");
    let scratch = Scratch::new("core");
    let mut trees = Vec::new();
    for pass in ["first", "second"] {
        let out = scratch.join(pass);
        let (code, text) = run(&["certify", &file, "--emit-lean", &out.display().to_string()]);
        assert_eq!(code, 0, "{pass}: {text}");
        trees.push(emitted(&out));
    }
    assert_eq!(trees[0], trees[1], "the two emitted core trees differ");
    let module = trees[0]
        .get("order.lean")
        .unwrap_or_else(|| panic!("the core file writes order.lean: {:?}", trees[0].keys()));
    let module = String::from_utf8_lossy(module);
    assert!(!module.contains("abbrev "), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The group toy tree certifies: Lean takes the carrier's abbreviation, the module its `from:`
/// clauses name, and the imported laws as axioms, and the audit then names both backends and the
/// carrier. The nested products are written with the parentheses Lean's application needs.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_group_toy_tree_certifies_and_audits_its_carrier() {
    let scratch = Scratch::new("group");
    let out = scratch.join("lean");
    let file = structural();
    let (code, text) = run(&[
        "certify",
        &file,
        "--lean-root",
        &mathlib().display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--audit",
    ]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("audit opaque Group: backed: lean:Mathlib.Tactic.Linarith.Sum\n"),
        "{text}"
    );
    assert!(
        text.contains(
            "audit lemma Inverse_unique: backend: check, certify, given: a in Group; b in Group; \
             c in Group, imported: 3 (lean Assoc, Mul_one, One_mul)\n"
        ),
        "{text}"
    );
    let module = std::fs::read_to_string(out.join("structural.lean")).expect("the emitted module");
    assert!(
        module.contains("abbrev Group : Type := Mathlib.Tactic.Linarith.Sum\n"),
        "{module}"
    );
    assert!(
        module.contains("mul (mul a b) c = mul a (mul b c)"),
        "{module}"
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
        assert!(!out.exists(), "{stem} wrote a tree: {text}");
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

/// The provisioned pin the release gate runs Lean in: `crates/certify/lean` unless `LEDGER_LEAN`
/// names another, which the binary reads for itself.
fn pin() -> String {
    fixture("crates/certify/lean")
}

/// Every file an `--emit-lean` run wrote, by path below its root, so two runs are compared byte for
/// byte and not by a listing.
fn emitted(directory: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut found = BTreeMap::new();
    let mut stack = vec![directory.to_path_buf()];
    while let Some(path) = stack.pop() {
        if path.is_dir() {
            for entry in std::fs::read_dir(&path).expect("a directory") {
                stack.push(entry.expect("an entry").path());
            }
        } else {
            let relative = path
                .strip_prefix(directory)
                .expect("a file below the root")
                .display()
                .to_string();
            found.insert(relative, std::fs::read(&path).expect("a file"));
        }
    }
    found
}

/// Whether the filesystem holding the emitted tree tells cases apart. `assumptions/main.ledger`
/// declares `mod lean;`, whose emitted module is `Lean`, so a folding filesystem collapses the two
/// names and Lean imports its own `Lean.Elab.Command` instead of the ledger's `lean`.
fn folding() -> bool {
    let directory = std::env::temp_dir().join(format!("ledger-cli-case-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    std::fs::write(directory.join("lean.probe"), "").expect("a probe file");
    let folds = directory.join("Lean.probe").exists();
    let _ = std::fs::remove_dir_all(&directory);
    folds
}

/// The release set's first leg: `std/` is certified unconditionally and twice in a row, and the two
/// emitted trees are identical. `std/int/...` is reached from `std/main.ledger`, never as a root.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_release_set_certifies_twice_with_identical_bytes() {
    let scratch = Scratch::new("release");
    let pin = pin();
    let root = fixture("std");
    let mut first: Option<BTreeMap<String, Vec<u8>>> = None;
    for pass in ["first", "second"] {
        let out = scratch.join(pass);
        let (code, text) = run(&[
            "certify",
            &root,
            "--emit-lean",
            &out.display().to_string(),
            "--lean-root",
            &pin,
            "--audit",
        ]);
        assert_eq!(code, 0, "std/{pass}: {text}");
        assert!(
            text.contains("audit lemma Zero_lt_one: arith, backend: check, certify\n"),
            "std/{pass} names the backend that accepted a lemma: {text}"
        );
        let bytes = emitted(&out);
        assert!(!bytes.is_empty(), "std/{pass} wrote no tree");
        match &first {
            None => first = Some(bytes),
            Some(previous) => assert_eq!(previous, &bytes, "the two emitted trees differ"),
        }
    }
}

/// The release set's second leg: `assumptions/` certifies on a filesystem that tells cases apart and
/// is refused by the one that does not. The refusal is environmental and the branch is loud: the
/// probe decides which leg runs, and neither leg skips.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_assumptions_tree_certifies_or_the_filesystem_refuses_it() {
    let folding = folding();
    eprintln!(
        "assumptions/ is checked on a filesystem that {} cases",
        if folding { "folds" } else { "distinguishes" }
    );
    let pin = pin();
    let root = fixture("assumptions/main.ledger");
    let (code, text) = run(&["certify", &root, "--lean-root", &pin, "--audit"]);
    if folding {
        assert_eq!(
            code, 1,
            "a folding filesystem refuses `mod lean` over `Lean`: {text}"
        );
        assert!(
            text.contains("Lean/Elab/Command.olean"),
            "the refusal names the shadowed module: {text}"
        );
    } else {
        assert_eq!(code, 0, "{text}");
        assert!(
            text.contains(
                "audit lemma Riemann_hypothesis: backend: check, certify, \
                 imported: 10 (lean 5, paper 5)\n"
            ),
            "the release set audits both backends and the ten attributions: {text}"
        );
    }
}

/// A copy of a release file with one step's formula changed: `check` reads the new formula as
/// well-sorted and `certify` refuses it under the `.ledger` line and step that wrote it.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_mutated_step_is_refused() {
    let scratch = Scratch::new("mutated");
    let source = std::fs::read_to_string(fixture("std/order.ledger")).expect("a release fixture");
    let mutated = source.replace("  prove: 0 < 1\n", "  prove: 0 < 0\n");
    let mutated = mutated.replace("    1. 0 < 1 by arith\n", "    1. 0 < 0 by arith\n");
    assert_ne!(mutated, source, "the mutation changed the step it names");
    let file = scratch.write("std/order.ledger", &mutated);
    let pin = pin();
    let (code, text) = run(&["certify", &file.display().to_string(), "--lean-root", &pin]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("order.ledger:21 step 1"),
        "the refusal names the file, line and step that wrote the mutated formula: {text}"
    );
}

/// A pin directory that does not exist is exit `2` with the pin file it wanted, not a skip.
#[test]
fn a_missing_pin_directory_exits_2() {
    let scratch = Scratch::new("no-pin");
    let file = scratch.write(
        "unit.ledger",
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let missing = scratch.join("missing");
    let missing = missing.display().to_string();
    let (code, text) = run_with(
        &[("LEDGER_LEAN", &missing)],
        &["certify", &file.display().to_string()],
    );
    assert_eq!(code, 2, "{text}");
    assert!(
        text.contains("lean-toolchain"),
        "the refusal names the pin file it wanted: {text}"
    );
}

/// A pin directory with the toolchain and the lakefile but no Mathlib manifest is exit `2` with the
/// file it wanted.
#[test]
fn a_missing_mathlib_manifest_exits_2() {
    let scratch = Scratch::new("no-manifest");
    let file = scratch.write(
        "unit.ledger",
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let environment = scratch.join("pin");
    std::fs::create_dir_all(environment.join(".lake")).expect("a .lake directory");
    for name in ["lean-toolchain", "lakefile.toml"] {
        std::fs::copy(Path::new(&pin()).join(name), environment.join(name)).expect("a pin file");
    }
    let environment = environment.display().to_string();
    let (code, text) = run_with(
        &[("LEDGER_LEAN", &environment)],
        &["certify", &file.display().to_string()],
    );
    assert_eq!(code, 2, "{text}");
    assert!(
        text.contains("lake-manifest.json"),
        "the refusal names the missing manifest: {text}"
    );
}

/// `--audit` runs Lean even beside `--emit-lean`, which alone calls none: a `backend:` field is a
/// run that happened, so a missing pin refuses the audit rather than printing a backend over a tree
/// no Lean read.
#[test]
fn the_audit_forces_the_lean_run() {
    let scratch = Scratch::new("audit-run");
    let file = scratch.write(
        "unit.ledger",
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let file = file.display().to_string();
    let missing = scratch.join("missing");
    let missing = missing.display().to_string();
    let audited = scratch.join("audited");
    let (code, text) = run_with(
        &[("LEDGER_LEAN", &missing)],
        &[
            "certify",
            &file,
            "--emit-lean",
            &audited.display().to_string(),
            "--audit",
        ],
    );
    assert_eq!(code, 2, "the audit runs Lean: {text}");
    assert!(
        !text.contains("audit lemma"),
        "a run that did not happen prints no audit: {text}"
    );
    let plain = scratch.join("plain");
    let (code, text) = run_with(
        &[("LEDGER_LEAN", &missing)],
        &[
            "certify",
            &file,
            "--emit-lean",
            &plain.display().to_string(),
        ],
    );
    assert_eq!(code, 0, "`--emit-lean` alone calls no Lean: {text}");
}
