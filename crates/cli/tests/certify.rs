//! `primitives --certify`, the `from:` clause `check` ignores and `certify` resolves, and the release
//! gate: `std/` and `assumptions/` certify, and the cases that run Lean are `#[ignore]`d behind
//! `LEDGER_LEAN`.

mod harness;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use harness::{Scratch, copy_tree, run, run_with};

fn fixture(path: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
        .display()
        .to_string()
}

/// The group toy tree: a carrier Lean names, two operations on it, and the three laws it imports.
fn structural() -> String {
    harness::tree("structure/std/mathlib/structural.ledger")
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
        "std/trusted/backed.ledger",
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
    let file = fixture("tests/machinery/std/trusted/predicate.ledger");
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
    let file = fixture("tests/machinery/std/trusted/opaque_carrier.ledger");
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
/// defines, and the three laws attributed to Mathlib. A toy tree whose laws are all imported would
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
            "{law} is attributed to Mathlib: {text}"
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
    let file = fixture("std/order/mod.ledger");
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

/// An `axiom` declaration is emitted with the marker its line names, as every other declaration is:
/// the runner reads a Lean refusal back through the nearest marker, so a missing one moves the site
/// to the certificate's own file or to a declaration above it.
#[test]
fn an_emitted_axiom_carries_the_marker_of_its_line() {
    let file = harness::tree("machinery/axiom.ledger");
    let scratch = Scratch::new("axiom-marker");
    let out = scratch.join("out");
    let (code, text) = run(&["certify", &file, "--emit-lean", &out.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let tree = emitted(&out);
    let axiom = tree
        .get("axiom.lean")
        .unwrap_or_else(|| panic!("the file writes axiom.lean: {:?}", tree.keys()));
    let axiom = String::from_utf8_lossy(axiom);
    assert!(
        axiom.contains(&format!("--@ {file}:7:0\naxiom Short_holds")),
        "the axiom carries the marker of its line: {axiom}"
    );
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
        &certify::lean::mathlib_package().display().to_string(),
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
            "audit lemma Inverse_unique: backend: check, certify, sorts: a: Group, b: Group, \
             c: Group, given: a in Group; b in Group; c in Group, \
             imported: 3 (mathlib Assoc, Mul_one, One_mul)\n"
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

/// A predicate parameter is one function at one sort in the emitted Lean, so a lemma that applies one
/// at two sorts is a shape only `check` accepts: the audit names both tuples and `certify` refuses
/// the file, naming the two sorts.
#[test]
fn a_predicate_parameter_at_two_sorts_audits_both_and_refuses_to_certify() {
    let scratch = Scratch::new("two-sorts");
    let file = scratch.write(
        "two.ledger",
        "lemma Two_sorts(P/1):\n  given 1: P(0)\n  given 2: P(1/2)\n  prove: P(1/2)\n  proof:\n    3. P(1/2) by hypothesis(2)\n",
    );
    let path = file.display().to_string();
    let (code, text) = run(&["check", "--audit", &path]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{path}: audit lemma Two_sorts: backend: check, sorts: P: (Int); (Rat), \
             given: P(0); P(1/2)\n"
        )),
        "{text}"
    );
    let out = scratch.join("out");
    let (code, text) = run(&["certify", "--emit-lean", &out.display().to_string(), &path]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "`P` is applied at Int and at Rat, and a predicate parameter is one function at one sort"
        ),
        "{text}"
    );
}

/// A generic lemma's header names one type parameter per free sort its own text writes, and one
/// `Inhabited` for the element `nth` reads: the noted element variable is resolved to the sort it
/// ended at, so a header that kept the noted index would leave Lean guessing at every citation.
#[test]
fn a_generic_lemma_binds_the_type_its_own_text_names() {
    let scratch = Scratch::new("generic-header");
    let out = scratch.join("out");
    let (code, text) = run(&[
        "certify",
        &harness::library("main.ledger"),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let tree = emitted(&out);
    let module = tree
        .get("set/cardinality.lean")
        .unwrap_or_else(|| panic!("the tree writes set/cardinality.lean: {:?}", tree.keys()));
    let module = String::from_utf8_lossy(module);
    for law in ["Append_in", "Append_covers_at", "Card_append_at"] {
        let header = module
            .lines()
            .find(|line| line.starts_with(&format!("theorem {law} ")))
            .unwrap_or_else(|| panic!("`{law}` is emitted: {module}"));
        assert_eq!(header.matches(" : Type}").count(), 1, "{law}: {header}");
        assert_eq!(header.matches("[Inhabited ").count(), 1, "{law}: {header}");
    }
    let at_set_int = module
        .lines()
        .find(|line| line.starts_with("theorem Card_append:"))
        .unwrap_or_else(|| panic!("`Card_append` is emitted"));
    assert!(!at_set_int.contains(" : Type}"), "{at_set_int}");
    assert!(
        at_set_int.contains("xs : List (Set \u{2124})"),
        "{at_set_int}"
    );
}

#[test]
fn an_import_prints_attributed() {
    let file = fixture("tests/machinery/std/trusted/import.ledger");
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
/// an identifier with no module, and a module the root has not built.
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
        ("no-module", "from: lean:Short", false, "names no module"),
        (
            "unbuilt",
            "from: lean:New.Endgame.Short",
            true,
            "has not built it",
        ),
    ] {
        let file = scratch.write(
            &format!("std/trusted/{stem}.ledger"),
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

/// A `from:` is read anywhere: the declaration's kind is what makes it trusted, not its path.
#[test]
fn a_from_clause_is_read_wherever_the_declaration_stands() {
    let scratch = Scratch::new("gate");
    let file = scratch.write(
        "notes/backed.ledger",
        "predicate Short : Complex from: lean:New.Endgame.Short\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   symbol Short"), "{text}");
}

/// `check` reads the clause and ignores it: the declaration still checks as it did, and the printed
/// form is the one the parser reads back.
#[test]
fn check_reads_and_ignores_the_clause() {
    let scratch = Scratch::new("check");
    let file = scratch.write(
        "std/trusted/backed.ledger",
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
    std::env::var("LEDGER_LEAN").unwrap_or_else(|_| fixture("crates/certify/lean"))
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

/// The prelude every emitted file imports, and the tree the cache test certifies: three modules, of
/// which `main` imports the other two.
const MODULES: usize = 4;

/// How many modules a run compiled and how many it reused, from the line `LEDGER_CACHE_STATS=1`
/// prints. `environment` is added to the run's, so a pass can name another pin.
fn cached(root: &Path, pass: &str, environment: &[(&str, &str)]) -> (usize, usize) {
    let mut variables = vec![("LEDGER_CACHE_STATS", "1")];
    variables.extend_from_slice(environment);
    let (code, text) = run_with(&variables, &["certify", &root.display().to_string()]);
    assert_eq!(code, 0, "{pass}: {text}");
    let line = text
        .lines()
        .find_map(|line| line.strip_prefix("ledger cache: "))
        .unwrap_or_else(|| panic!("{pass} prints no `ledger cache` line: {text}"));
    let (compiled, reused) = line
        .strip_suffix(" reused")
        .and_then(|rest| rest.rsplit_once(" compiled, "))
        .unwrap_or_else(|| panic!("{pass} prints no counts: {line}"));
    (
        compiled
            .parse()
            .unwrap_or_else(|_| panic!("{pass}: {line}")),
        reused.parse().unwrap_or_else(|_| panic!("{pass}: {line}")),
    )
}

/// The olean cache: a second run of an unchanged tree runs no Lean, a changed file costs its own
/// module and the modules that import it, and a pin of another identity reuses none of it.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_olean_cache_reuses_what_an_unchanged_tree_compiled() {
    let scratch = Scratch::new("olean-cache");
    scratch.write(
        "tree/main.ledger",
        "mod leaf;\nmod other;\n\nlemma Main_self:\n  prove: 1 = 1\n  proof:\n    1. 1 = 1 by eq_refl\n",
    );
    scratch.write(
        "tree/leaf.ledger",
        "lemma Leaf_self:\n  prove: 2 = 2\n  proof:\n    1. 2 = 2 by eq_refl\n",
    );
    scratch.write(
        "tree/other.ledger",
        "lemma Other_self:\n  prove: 3 = 3\n  proof:\n    1. 3 = 3 by eq_refl\n",
    );
    let root = scratch.join("tree");

    let (compiled, reused) = cached(&root, "first", &[]);
    assert!(
        compiled > 0,
        "the first run compiles what the cache holds not"
    );
    assert_eq!(
        compiled + reused,
        MODULES,
        "the run accounts for every module"
    );
    assert_eq!(
        cached(&root, "second", &[]),
        (0, MODULES),
        "the second run of an unchanged tree compiles nothing"
    );

    scratch.write(
        "tree/leaf.ledger",
        "lemma Leaf_kept:\n  prove: 2 = 2\n  proof:\n    1. 2 = 2 by eq_refl\n",
    );
    assert_eq!(
        cached(&root, "leaf", &[]),
        (2, MODULES - 2),
        "a changed module is recompiled with the module that imports it, and nothing else"
    );

    scratch.write(
        "tree/main.ledger",
        "mod leaf;\nmod other;\n\nlemma Main_kept:\n  prove: 1 = 1\n  proof:\n    1. 1 = 1 by eq_refl\n",
    );
    assert_eq!(
        cached(&root, "main", &[]),
        (1, MODULES - 1),
        "nothing imports the root module, so it is recompiled alone"
    );

    let elsewhere = pin_of_another_identity(&scratch);
    assert_eq!(
        cached(
            &root,
            "elsewhere",
            &[("LEDGER_LEAN", &elsewhere.display().to_string())]
        ),
        (MODULES, 0),
        "a cache keyed for one pin reuses nothing under another"
    );
}

/// The pin's own library is an input to every key: the prelude imports the pin's module `Ledger` and
/// that module is not an emitted one, so a rebuilt library is an olean no key names, and a cache that
/// misses it certifies a tree Lean never checked.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_rebuilt_pin_library_reuses_nothing() {
    let scratch = Scratch::new("olean-rebuilt");
    scratch.write(
        "tree/main.ledger",
        "symbol thing : Any\n\nlemma The_thing_is_itself:\n  prove: thing = thing\n  proof:\n    1. thing = thing by eq_refl\n",
    );
    let root = scratch.join("tree");
    let pin = a_pin_a_test_can_rebuild(&scratch);
    let elsewhere = pin.display().to_string();
    let named = [("LEDGER_LEAN", elsewhere.as_str())];

    let (compiled, reused) = cached(&root, "first", &named);
    assert!(
        compiled > 0,
        "the first run compiles what the cache holds not"
    );
    assert_eq!(reused, 0, "an empty cache reuses nothing");
    assert_eq!(
        cached(&root, "second", &named),
        (0, compiled),
        "the second run of an unchanged tree compiles nothing"
    );

    let source = std::fs::read_to_string(pin.join("Ledger.lean")).expect("the pin's source");
    std::fs::write(
        pin.join("Ledger.lean"),
        source.replace("axiom Any :", "axiom Any_rebuilt :"),
    )
    .expect("a rebuilt source");
    let built = std::process::Command::new("lake")
        .current_dir(&pin)
        .args(["build"])
        .output()
        .expect("lake runs");
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let (code, text) = run_with(&named, &["certify", &root.display().to_string()]);
    assert_eq!(
        code, 1,
        "a rebuilt pin library is an input the cache must not reuse: {text}"
    );
    assert!(
        text.contains("Any"),
        "the refusal names the constant the rebuilt library lacks: {text}"
    );
}

/// A pin of the real pin's identity whose library a test can rebuild: the pin files and sources are
/// the real ones, and the build is a copy rather than the link `pin_of_another_identity` makes.
fn a_pin_a_test_can_rebuild(scratch: &Scratch) -> PathBuf {
    let real = certify::lean::pin_directory();
    let toolchain = std::fs::read_to_string(real.join("lean-toolchain")).expect("a toolchain");
    let pin = pin_at_another_path(scratch, "rebuilt", toolchain.trim());
    std::fs::copy(real.join("Ledger.lean"), pin.join("Ledger.lean")).expect("the pin's base");
    let build = pin.join(".lake/build");
    std::fs::remove_file(&build).expect("the build, linked");
    copy_tree(&real.join(".lake/build"), &build);
    pin
}

/// A pin of another identity whose build is the real pin's: the test links what `lake env` reads
/// rather than copying a 7 GiB pin, and names the toolchain by the bare version elan resolves to the
/// same Lean, so the identity names another string and `check_toolchain` still reads Lean's version.
fn pin_of_another_identity(scratch: &Scratch) -> PathBuf {
    let real = certify::lean::pin_directory();
    let toolchain = std::fs::read_to_string(real.join("lean-toolchain")).expect("a toolchain");
    let bare = toolchain.trim().rsplit(':').next().expect("a version");
    assert_ne!(
        bare,
        toolchain.trim(),
        "the pin's toolchain names the version on its own after a colon"
    );
    pin_at_another_path(scratch, "pin", bare)
}

/// The real pin's files at `scratch/name`, naming `toolchain`, with the real `.lake` linked where a run
/// reads it.
fn pin_at_another_path(scratch: &Scratch, name: &str, toolchain: &str) -> PathBuf {
    let real = certify::lean::pin_directory();
    let elsewhere = scratch.join(name);
    std::fs::create_dir_all(elsewhere.join(".lake")).expect("a pin");
    std::fs::write(elsewhere.join("lean-toolchain"), toolchain).expect("a toolchain");
    for file in ["lakefile.toml", "lake-manifest.json"] {
        std::fs::copy(real.join(file), elsewhere.join(file)).expect("a pin file");
    }
    for entry in std::fs::read_dir(real.join(".lake")).expect("the pin's build") {
        let entry = entry.expect("an entry");
        if entry.file_name() == "ledger-cache" {
            continue;
        }
        std::os::unix::fs::symlink(
            entry.path(),
            elsewhere.join(".lake").join(entry.file_name()),
        )
        .expect("a build directory");
    }
    elsewhere
}

/// A macro writes both a statement and a set, so a citation's argument may name one where a schema
/// parameter or a value parameter takes it: the argument is unfolded before its sort is read, as the
/// replay unfolds the citation, and the emitted line is the unfolded body.
#[test]
fn a_citation_argument_that_names_a_def_is_unfolded() {
    let scratch = Scratch::new("citation-def");
    let file = scratch.write(
        "schema.ledger",
        "def Same(n) = n = n\n\n\
         def Universe = Z\n\n\
         lemma Every(P/1):\n  prove: all v in Z: P(v) => P(v)\n  proof:\n    1. all v in Z: P(v) => P(v) by all_intro\n      2. v in Z by intro\n      3. P(v) => P(v) by imply_intro\n        4. P(v) by suppose\n        5. P(v) by hypothesis(4)\n        end\n      end\n\n\
         lemma Cites_every:\n  prove: all v in Z: Same(v) => Same(v)\n  proof:\n    1. all v in Z: Same(v) => Same(v) by Every(P = Same(v))\n\n\
         lemma Member(x, S):\n  given 1: x in S\n  prove: x in S\n  proof:\n    2. x in S by hypothesis(1)\n\n\
         lemma Cites_member(x):\n  given 1: x in Universe\n  prove: x in Universe\n  proof:\n    2. x in Universe by Member(1, S = Universe)\n",
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("schema.lean")).expect("the emitted module");
    assert!(
        module.contains("exact Every (P := fun v => v = v)"),
        "the schema argument is unfolded: {module}"
    );
    assert!(
        module.contains("exact Member (x := x) (S := (Set.univ : Set ℤ)) h1"),
        "the value argument is unfolded: {module}"
    );
}

/// The kernel replaces the equality's left by its right when that is the direction that reaches the
/// statement, so `eq_subst` rewrites the cited fact forward and the emitted line says `rw [h]`.
#[test]
fn an_eq_subst_step_takes_the_direction_the_kernel_replayed() {
    let scratch = Scratch::new("eq-subst-direction");
    let file = scratch.write(
        "shift.ledger",
        "lemma Shift(a, b):\n  given 1: a = 1\n  given 2: a * b = 1\n  prove: 1 * b = 1\n  proof:\n    3. 1 * b = 1 by eq_subst(1, 2)\n",
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("shift.lean")).expect("the emitted module");
    assert!(
        module.contains("rw [h1] at h2"),
        "the kernel replaces `a` by `1`, so the rewrite is forward: {module}"
    );
    assert!(
        !module.contains("rw [← h1]"),
        "the backward rewrite would spell `a * b = a`: {module}"
    );
}

/// The two premises of `seq_induction` over `z = z`, and the rule at them, with the conclusion's
/// binder as the caller names it.
fn seq_induction_rule(binder: &str) -> String {
    format!(
        "lemma Every_sequence_is_itself(xs):\n\
         \x20 prove: xs = xs\n\
         \x20 proof:\n\
         \x20   1. nil = nil by eq_refl\n\
         \x20   2. all a in Z: all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by all_intro\n\
         \x20     3. a in Z by intro\n\
         \x20     4. all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by all_intro\n\
         \x20       5. xs in Seq Int by intro\n\
         \x20       6. (xs = xs) => (cons(a, xs) = cons(a, xs)) by imply_intro\n\
         \x20         7. xs = xs by suppose\n\
         \x20         8. cons(a, xs) = cons(a, xs) by eq_refl\n\
         \x20         end\n\
         \x20       end\n\
         \x20     end\n\
         \x20   9. all {binder} in Seq Int: {binder} = {binder} by seq_induction(1, 2, P = z = z)\n\
         \x20  10. xs in Seq Int by z_in\n\
         \x20  11. xs = xs by all_elim(9, 10) [xs]\n"
    )
}

/// A `cons_inj` step is Lean's own constructor law: the emitted tactic is `Eq.mp` at
/// `List.cons.injEq`, so the pin checks the statement the replay read and no second theorem states
/// what a `cons` spine is.
#[test]
fn a_cons_inj_step_emits_the_constructor_law() {
    let scratch = Scratch::new("cons-inj");
    let file = scratch.write(
        "cons.ledger",
        "lemma The_two_halves_of_a_spine(t : Int, xs : Seq Int, u : Int, ys : Seq Int):\n\
         \x20 given 1: cons(t, xs) = cons(u, ys)\n\
         \x20 prove: t = u && xs = ys\n\
         \x20 proof:\n\
         \x20   2. t = u && xs = ys by cons_inj(1)\n",
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("cons.lean")).expect("the emitted module");
    assert!(
        module.contains("exact Eq.mp (List.cons.injEq _ _ _ _) h1"),
        "the rule is the pin's constructor law at the two spines: {module}"
    );
}

/// The same rule at the element sort `Set Int`, whose set constant is `power_set(Z)`, and at the
/// element sort `Seq Int`, whose constant is `Seq Int` and whose members carry no membership premise.
fn seq_induction_over(constant: &str, sequence: &str) -> String {
    format!(
        "lemma Every_sequence_is_itself(xs):\n\
         \x20 prove: xs = xs\n\
         \x20 proof:\n\
         \x20   1. nil = nil by eq_refl\n\
         \x20   2. all a in {constant}: all D in {sequence}: (D = D) => (cons(a, D) = cons(a, D)) by all_intro\n\
         \x20     3. a in {constant} by intro\n\
         \x20     4. all D in {sequence}: (D = D) => (cons(a, D) = cons(a, D)) by all_intro\n\
         \x20       5. D in {sequence} by intro\n\
         \x20       6. (D = D) => (cons(a, D) = cons(a, D)) by imply_intro\n\
         \x20         7. D = D by suppose\n\
         \x20         8. cons(a, D) = cons(a, D) by eq_refl\n\
         \x20         end\n\
         \x20       end\n\
         \x20     end\n\
         \x20   9. all D in {sequence}: D = D by seq_induction(1, 2, P = z = z)\n\
         \x20  10. xs in {sequence} by z_in\n\
         \x20  11. xs = xs by all_elim(9, 10) [xs]\n"
    )
}

/// A `seq_induction` step is Lean's `List.rec` at the predicate argument, with both premises, and
/// the declaration's `nil`s are the `List ℤ` the rule quantifies over.
#[test]
fn a_seq_induction_step_emits_list_rec() {
    let scratch = Scratch::new("seq-induction");
    let file = scratch.write("seq.ledger", &seq_induction_rule("xs"));
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("seq.lean")).expect("the emitted module");
    assert!(
        module.contains("theorem Every_sequence_is_itself (xs : List ℤ) : xs = xs := by"),
        "the rule's `nil` is one `List ℤ`: {module}"
    );
    assert!(
        module.contains("have h1 : ([] : List ℤ) = ([] : List ℤ) := by"),
        "{module}"
    );
    assert!(
        module.contains(
            "exact fun xs => List.rec (motive := fun z => z = z) h1 \
             (fun a xs ih => h2 a (Set.mem_univ a) xs ih) xs"
        ),
        "{module}"
    );
}

/// The three guarded `nth` laws over one `def Range`: a standalone file states the range for
/// itself, as the shape fixture does.
fn guarded_nth_rules() -> String {
    "def Range(n : Int) = {k in Z: (0 < k || 0 = k) && k < n}\n\n\
     lemma The_successor_sheds_the_head(t : Int, xs : Seq Int, k : Int):\n\
     \x20 given 1: k in Range(length(xs))\n\
     \x20 prove: nth(cons(t, xs), k + 1) = nth(xs, k)\n\
     \x20 proof:\n\
     \x20   2. nth(cons(t, xs), k + 1) = nth(xs, k) by nth_cons_succ(1)\n\n\
     lemma Below_the_first_length(xs : Seq Int, ys : Seq Int, k : Int):\n\
     \x20 given 1: k in Range(length(xs))\n\
     \x20 prove: nth(append(xs, ys), k) = nth(xs, k)\n\
     \x20 proof:\n\
     \x20   2. nth(append(xs, ys), k) = nth(xs, k) by nth_append_left(1)\n\n\
     lemma At_the_first_length_plus_an_index(xs : Seq Int, ys : Seq Int, k : Int):\n\
     \x20 given 1: k in Range(length(ys))\n\
     \x20 prove: nth(append(xs, ys), length(xs) + k) = nth(ys, k)\n\
     \x20 proof:\n\
     \x20   2. nth(append(xs, ys), length(xs) + k) = nth(ys, k) by nth_append_right(1)\n"
        .to_owned()
}

/// A guarded `nth` step is Lean's own `List` library at the equation's terms: the index reads the
/// list's element where it came from, and the append laws split at that element. Nothing is cited from
/// the pin here, so the terms the rule read are the ones Lean is given.
#[test]
fn a_guarded_nth_step_emits_the_pinned_law() {
    let scratch = Scratch::new("guarded-nth");
    let file = scratch.write("guarded.ledger", &guarded_nth_rules());
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("guarded.lean")).expect("the emitted module");
    for expected in [
        "have hk : (0 : ℤ) ≤ k := Ledger.range_nonneg h1",
        "  _ = Ledger.nth xs k := congrArg (Ledger.nth xs) hone",
        "  _ = xs[k.toNat] := List.getElem_append_left hlt",
        "  _ = ys[k.toNat] := (List.getElem_append_right' xs hlt).symm",
    ] {
        assert!(module.contains(expected), "{expected}: {module}");
    }
}

/// An `of_fn` whose count holds a set constant of its own: the entry law's guard is a range membership
/// over that count, so the emitted proof reads one spelling of it. The sequence counts `lv = 0`, and
/// `premise` is the count the premise states: `0` is that count, `1` is another one.
fn count_holding_a_set_constant(premise: u8) -> String {
    format!(
        "def Range(n : Int) = {{k in Z: (0 < k || 0 = k) && k < n}}\n\n\
         def Filtered(xs : Seq Int) = of_fn(length(filter(xs, y, some lv in Z: lv = 0)), j, nth(xs, j))\n\n\
         lemma Filtered_nth(xs : Seq Int, k : Int):\n\
         \x20 given 1: k in Range(length(filter(xs, y, some lv in Z: lv = {premise})))\n\
         \x20 prove: nth(Filtered(xs), k) = nth(xs, k)\n\
         \x20 proof:\n\
         \x20   2. nth(Filtered(xs), k) = nth(xs, k) by of_fn_nth(1)\n"
    )
}

/// The count is written once: the guard names the sequence's count, and the bound comes from
/// `Ledger.range_lt` at that membership rather than from a `simp` that would rewrite the count's own
/// `lv in Z` to `True` and bound the index below a term the goal does not name.
#[test]
fn an_of_fn_count_holding_a_set_constant_is_bounded_by_its_own_spelling() {
    let scratch = Scratch::new("of_fn-set-constant");
    let file = scratch.write("filtered.ledger", &count_holding_a_set_constant(0));
    let path = file.display().to_string();
    let (code, text) = run(&["check", &path]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(", 0 refused"), "{text}");
    let out = scratch.join("lean");
    let (code, text) = run(&["certify", &path, "--emit-lean", &out.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("filtered.lean")).expect("the emitted module");
    let count = "(Ledger.length (Ledger.filter xs (fun y => ∃ lv, lv ∈ (Set.univ : Set ℤ) ∧ \
                 (lv = (0 : ℤ)))))";
    for expected in [
        "have hi0 : (0 : ℤ) ≤ k := Ledger.range_nonneg h1".to_owned(),
        format!("have hik : k.toNat < ({count}).toNat := by"),
        format!("  have hbound : k < {count} := Ledger.range_lt h1"),
    ] {
        assert!(module.contains(&expected), "{expected}: {module}");
    }
    assert!(
        !module.contains("Set.mem_univ, true_and] at h1"),
        "the guard is read, never rewritten: {module}"
    );
}

/// Under the pin: the count that holds a set constant certifies, so the emitted bound is the one the
/// goal names, and the guard over another count is refused by Lean rather than by the kernel —
/// `Ledger.range_lt` is expected at the sequence's count and gets the premise's.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn an_of_fn_guard_over_another_count_is_refused_by_lean_too() {
    let pin = pin();
    let scratch = Scratch::new("of_fn-guard-lean");
    let accepted = scratch.write("filtered.ledger", &count_holding_a_set_constant(0));
    let (code, text) = run(&[
        "certify",
        &accepted.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "the count's own guard: {text}");
    let wrong = scratch.write("wrong.ledger", &count_holding_a_set_constant(1));
    let (code, text) = run(&["certify", &wrong.display().to_string(), "--lean-root", &pin]);
    assert_eq!(code, 1, "{text}");
    assert!(refused_by_lean(&text), "Lean refuses it: {text}");
    assert!(
        text.contains("Ledger.range_lt h1"),
        "the guard is expected at the sequence's count: {text}"
    );
}

/// The kernel's half: `check` names both counts, so a step whose guard bounds the index below one
/// count while reading a sequence of another is refused before any Lean is written.
#[test]
fn an_of_fn_guard_over_another_count_is_refused() {
    let scratch = Scratch::new("of_fn-wrong-count");
    let file = scratch.write("wrong.ledger", &count_holding_a_set_constant(1));
    let path = file.display().to_string();
    let (code, text) = run(&["check", &path]);
    assert_eq!(code, 1, "{text}");
    for expected in [
        "of_fn_nth's premise guards `k` below `length(filter(xs, y, some lv in Z: lv = 1))`",
        "and the sequence is read at `length(filter(xs, y, some lv in Z: lv = 0))` positions",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

/// A statement whose binder repeats a name the declaration binds is refused before any Lean is
/// written, and with the kernel's own message: `check` and `certify` read one walk, so the two halves
/// refuse the same file for the same reason.
#[test]
fn a_binder_that_shadows_a_parameter_is_refused_before_lean() {
    let file = fixture("tests/refusals/binder_shadows_a_parameter.ledger");
    let scratch = Scratch::new("shadowed-binder");
    let out = scratch.join("lean");
    let (code, text) = run(&["certify", &file, "--emit-lean", &out.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("k is in scope, and cannot also be bound"),
        "{text}"
    );
}

/// The rule's term is Lean's whatever the conclusion's binder is called: the bound names are the
/// emitter's, so a binder named after a premise cannot shadow it.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_seq_induction_rule_certifies_under_the_pinned_lean() {
    let scratch = Scratch::new("seq-induction-rule");
    let file = scratch.write("seq.ledger", &seq_induction_rule("h1"));
    let (code, text) = run(&["certify", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
}

/// The `List.rec` motive carries the element sort the conclusion names: over `Seq (Set Int)` the
/// rule's `nil`s are `List (Set ℤ)` and the step's `a` is a `Set ℤ`, whose membership in
/// `power_set(Z)` is the subset chain `Set.mem_univ` alone does not prove.
#[test]
fn a_seq_induction_step_over_sets_carries_its_element_type() {
    let scratch = Scratch::new("seq-induction-sets");
    let file = scratch.write(
        "seq.ledger",
        &seq_induction_over("power_set(Z)", "Seq (Set Int)"),
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("seq.lean")).expect("the emitted module");
    assert!(
        module.contains("theorem Every_sequence_is_itself (xs : List (Set ℤ)) : xs = xs := by"),
        "the rule's `nil` is one `List (Set ℤ)`: {module}"
    );
    assert!(
        module.contains("have h1 : ([] : List (Set ℤ)) = ([] : List (Set ℤ)) := by"),
        "{module}"
    );
    assert!(
        module.contains(
            "exact fun xs => List.rec (motive := fun z => z = z) h1 \
             (fun a xs ih => h2 a (fun x0 _ => Set.mem_univ x0) xs ih) xs"
        ),
        "{module}"
    );
}

/// A member of `Seq U` is every sequence of its sort, so the emitted binder writes no membership and
/// the step takes none: the element sort the conclusion names is one `List` of the other.
#[test]
fn a_seq_induction_step_over_sequences_takes_no_membership() {
    let scratch = Scratch::new("seq-induction-sequences");
    let file = scratch.write(
        "seq.ledger",
        &seq_induction_over("Seq Int", "Seq (Seq Int)"),
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("seq.lean")).expect("the emitted module");
    assert!(
        module.contains(
            "exact fun xs => List.rec (motive := fun z => z = z) h1 \
             (fun a xs ih => h2 a xs ih) xs"
        ),
        "{module}"
    );
}

/// The two element sorts above are Lean's too: the emitted `List.rec` at `List (Set ℤ)` and at
/// `List (List ℤ)` is checked by the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_seq_induction_over_another_element_sort_certifies_under_the_pinned_lean() {
    for (name, constant, sequence) in [
        ("sets", "power_set(Z)", "Seq (Set Int)"),
        ("sequences", "Seq Int", "Seq (Seq Int)"),
    ] {
        let scratch = Scratch::new(&format!("seq-induction-{name}"));
        let file = scratch.write("seq.ledger", &seq_induction_over(constant, sequence));
        let (code, text) = run(&["certify", &file.display().to_string()]);
        assert_eq!(code, 0, "{name}: {text}");
    }
}

/// The release set emits: a `def` named in `Induction`'s schema parameter is unfolded where it is
/// written, so `Product_nonneg` is emitted and the lemmas citing it find its parameters' sorts.
#[test]
fn the_release_set_leaves_no_def_macro_unfolded() {
    let scratch = Scratch::new("release-unfolded");
    let out = scratch.join("lean");
    let file = fixture("std/main.ledger");
    let (code, text) = run(&["certify", &file, "--emit-lean", &out.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("is a macro and was not unfolded"), "{text}");
    assert!(
        !text.contains("is cited before this file writes it"),
        "{text}"
    );
}

/// A copy of a release file with one step's formula changed: `check` reads the new formula as
/// well-sorted and `certify` refuses it under the `.ledger` line and step that wrote it.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_mutated_step_is_refused() {
    let scratch = Scratch::new("mutated");
    let source =
        std::fs::read_to_string(fixture("std/order/mod.ledger")).expect("a release fixture");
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

/// The sequence translation the release set rests on: `nth` is total at the ledger's `ℤ` index,
/// `length` is the `ℤ` the ledger term is, and a `Seq_induction` citation is the structural
/// induction at the citation's predicate, with the declaration's `nil`s one instantiation.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_sequence_translation_certifies_under_the_pinned_lean() {
    let scratch = Scratch::new("sequence");
    let file = scratch.write(
        "seq.ledger",
        "axiom Seq_induction(P/1) :\n\
         \x20 (P(nil) && (all a in Z: all xs in Seq Int: P(xs) => P(cons(a, xs)))) =>\n\
         \x20   all xs in Seq Int: P(xs)\n\n\
         axiom Nth_total :\n\
         \x20 all xs in Seq Int: all k in Z: nth(xs, k) = nth(xs, k)\n\n\
         axiom Length_added :\n\
         \x20 all xs in Seq Int: length(xs) + 1 = 1 + length(xs)\n\n\
         lemma Every_sequence_is_itself(xs):\n\
         \x20 prove: xs = xs\n\
         \x20 proof:\n\
         \x20   1. (nil = nil && (all a in Z: all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)))) => all xs in Seq Int: xs = xs by Seq_induction(P = z = z)\n\
         \x20   2. nil = nil by eq_refl\n\
         \x20   3. all a in Z: all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by all_intro\n\
         \x20     4. a in Z by intro\n\
         \x20     5. all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by all_intro\n\
         \x20       6. xs in Seq Int by intro\n\
         \x20       7. (xs = xs) => (cons(a, xs) = cons(a, xs)) by imply_intro\n\
         \x20         8. xs = xs by suppose\n\
         \x20         9. cons(a, xs) = cons(a, xs) by eq_refl\n\
         \x20         end\n\
         \x20       end\n\
         \x20     end\n\
         \x20   10. nil = nil && (all a in Z: all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs))) by and_intro(2, 3)\n\
         \x20   11. all xs in Seq Int: xs = xs by modus_ponens(10, 1)\n\
         \x20   12. xs in Seq Int by z_in\n\
         \x20   13. xs = xs by all_elim(11, 12) [xs]\n",
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("seq.lean")).expect("the emitted module");
    assert!(
        module.contains("axiom Nth_total: ∀ xs : List ℤ, ∀ k, k ∈ (Set.univ : Set ℤ) → ((Ledger.nth xs k) = (Ledger.nth xs k))"),
        "{module}"
    );
    assert!(
        module.contains("axiom Length_added: ∀ xs : List ℤ, ((Ledger.length xs) + (1 : ℤ)) = ((1 : ℤ) + (Ledger.length xs))"),
        "{module}"
    );
    assert!(
        module.contains("exact Seq_induction (P := fun z => z = z)"),
        "{module}"
    );
    assert!(
        module.contains("theorem Every_sequence_is_itself (xs : List ℤ) : xs = xs := by"),
        "the `nil`s are one instantiation, so no type parameter is left: {module}"
    );
}

/// The release gate: the pinned Lean reads every declaration `std/main.ledger` reaches, so a
/// statement the translation writes ill-typed refuses the release. The pin is the one `LEDGER_LEAN`
/// names, which the binary reads for itself and an inherited environment supplies here.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_release_gate_certifies_std_main() {
    let file = fixture("std/main.ledger");
    let (code, text) = run(&["certify", &file]);
    assert_eq!(code, 0, "{text}");
}

/// Every rule that reads a term or formula shape and may rely only on the sort the elaboration
/// fixed: the fixture under `tests/shape/refused/`, the kernel reason that names the rule, and the
/// layer `certify` refuses it at.
const SHAPE_REFUSALS: [(&str, &str, Layer); 59] = [
    ("all_elim", "the instance's membership", Layer::Lean),
    ("arith", "arith does not decide", Layer::Lean),
    ("comprehend_in", "the condition is", Layer::Lean),
    (
        "cond_neg",
        "cond_neg reads `!c` as its premise",
        Layer::Lean,
    ),
    (
        "cond_pos",
        "the condition the conclusion writes",
        Layer::Lean,
    ),
    (
        "cons_inj",
        "cons_inj reads `cons(a, xs) = cons(b, ys)` as its premise",
        Layer::Lean,
    ),
    (
        "cons_inj_nil",
        "cons_inj reads `cons(a, xs) = cons(b, ys)` as its premise",
        Layer::Lean,
    ),
    (
        "cons_inj_other_pair",
        "the two halves of the spine",
        Layer::Lean,
    ),
    ("cons_inj_split", "the two halves of the spine", Layer::Lean),
    ("comprehend_out", "comprehend_out needs", Layer::Lean),
    ("empty_elim", "empty_elim needs", Layer::Lean),
    (
        "eq_subst",
        "the statement with the equal term replaced",
        Layer::Emitter,
    ),
    (
        "filter_distinct",
        "the sequence the filter reads",
        Layer::Lean,
    ),
    (
        "filter_in",
        "the formula the filter keeps the entry by",
        Layer::Lean,
    ),
    ("filter_out", "filter_out reads", Layer::Lean),
    ("gfold_cons", "gfold_cons needs a reference", Layer::Emitter),
    (
        "gfold_equal",
        "gfold_equal reads an equality of the folds' sequences",
        Layer::Lean,
    ),
    ("nlinarith", "nlinarith cannot read", Layer::Lean),
    (
        "nlinarith_cross_sort",
        "nlinarith reads one sort",
        Layer::Emitter,
    ),
    (
        "of_fn_length",
        "of_fn_length reads `0 < n || 0 = n` as its premise",
        Layer::Lean,
    ),
    (
        "of_fn_nth",
        "of_fn_nth's premise guards `r` below `k + 1`",
        Layer::Lean,
    ),
    (
        "nlinarith_sign_at_complex",
        "nlinarith reads a sign only where `<` orders the terms",
        Layer::Emitter,
    ),
    (
        "nth_append_left",
        "nth_append_left needs a reference",
        Layer::Emitter,
    ),
    (
        "nth_append_right",
        "nth_append_right needs a reference",
        Layer::Emitter,
    ),
    (
        "nth_cons_zero",
        "nth_cons_zero reads `0 = k` as its premise",
        Layer::Lean,
    ),
    (
        "nth_cons_zero_guard",
        "nth_cons_zero's premise fixes",
        Layer::Lean,
    ),
    (
        "nth_cons_zero_head",
        "nth_cons_zero concludes `nth(cons(t, xs), k) = t`",
        Layer::Emitter,
    ),
    (
        "nth_cons_zero_list",
        "nth_cons_zero concludes `nth(cons(t, xs), k) = t`",
        Layer::Emitter,
    ),
    (
        "nth_cons_zero_unguarded",
        "nth_cons_zero needs a reference",
        Layer::Emitter,
    ),
    (
        "nth_cons_succ",
        "nth_cons_succ needs a reference",
        Layer::Emitter,
    ),
    ("power_set_in", "every member of the subset", Layer::Lean),
    ("power_set_out", "every member of the subset", Layer::Lean),
    (
        "union_in",
        "the element is in one of the two sets",
        Layer::Lean,
    ),
    ("union_out", "union_out needs a union", Layer::Lean),
    (
        "s_union_in",
        "the element is in a member of the family",
        Layer::Lean,
    ),
    (
        "s_union_out",
        "s_union_out needs a family union",
        Layer::Lean,
    ),
    ("append_length", "append_length concludes", Layer::Emitter),
    (
        "pair_in",
        "the second component is in the second set",
        Layer::Lean,
    ),
    ("pair_out", "the pair its two components form", Layer::Lean),
    (
        "product_equal",
        "product_equal reads an equality of the products' sequences",
        Layer::Lean,
    ),
    (
        "product_repeat_succ",
        "product_repeat_succ needs a reference",
        Layer::Emitter,
    ),
    (
        "powers_length",
        "powers_length reads `0 < k || 0 = k` as its premise",
        Layer::Lean,
    ),
    (
        "powers_nth",
        "powers_nth's premise guards `r` below `k + 1`",
        Layer::Lean,
    ),
    ("rat_arith", "rat_arith does not decide", Layer::Lean),
    (
        "repeat_length",
        "repeat_length reads `0 < k || 0 = k` as its premise",
        Layer::Lean,
    ),
    (
        "repeat_nth",
        "repeat_nth's premise guards `idx` below `j + 1`",
        Layer::Lean,
    ),
    (
        "repeat_nonpos",
        "repeat_nonpos reads `!(0 < k)` as its premise",
        Layer::Lean,
    ),
    (
        "repeat_succ",
        "repeat_succ needs a reference",
        Layer::Emitter,
    ),
    ("ring", "ring does not decide", Layer::Lean),
    ("the_intro", "the_intro reads", Layer::Lean),
    (
        "the_intro_another_formula",
        "the formula at the one value",
        Layer::Lean,
    ),
    ("the_intro_no_existence", "the_intro reads", Layer::Lean),
    ("the_intro_no_variable", "does not name it", Layer::Lean),
    (
        "the_intro_other_sort",
        "the_intro describes a value of",
        Layer::Lean,
    ),
    ("seq_induction", "the step's hypothesis", Layer::Lean),
    ("set_ext", "the equality of the two sets", Layer::Lean),
    ("well_ordering", "takes an element of", Layer::Lean),
    ("some_intro", "the witness is in the set", Layer::Lean),
    ("z_in", "z_in concludes", Layer::Lean),
];

/// Which authority refused a `certify` run: the emitter, before Lean sees the tree, or Lean itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Layer {
    Emitter,
    Lean,
}

/// A Lean refusal names the file and the line it read, so the site is `<file>.ledger:<line> step
/// <n>`. The emitter's refusal names the declaration instead, and `check`'s names the lemma.
fn refused_by_lean(text: &str) -> bool {
    text.lines().any(|line| {
        let Some((_, rest)) = line.rsplit_once(".ledger:") else {
            return false;
        };
        let digits = rest.chars().take_while(char::is_ascii_digit).count();
        digits > 0 && rest[digits..].starts_with(" step ")
    })
}

/// The shape rule is a kernel rule, so `check` is its authority: each false shape is refused by the
/// rule, in the fast suite and with no Lean run. `certify` emits tactics and never runs the rule,
/// so the ignored test's Lean refusal there is a second gate, not evidence the rule fired.
#[test]
fn every_shape_rule_refuses_a_false_shape() {
    for (rule, reason, _) in SHAPE_REFUSALS {
        let file = harness::tree(&format!("shape/refused/{rule}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{rule}: {text}");
        assert!(
            text.contains("FAIL lemma") && text.contains(reason),
            "the refusal names the shape rule `{rule}` and not a parse or sort error: {text}"
        );
    }
}

/// The accepted shape uses are the kernel's too: every one checks with no Lean run, and the two spine
/// reads are `eq_subst`'s — a statement stuck at a variable sequence and a fact the reducer took past
/// the occurrence, which meet only in the normal form the substitution gives.
#[test]
fn every_accepted_shape_use_checks() {
    let accepted = harness::tree("shape/accepted.ledger");
    let (code, text) = run(&["check", &accepted]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(", 0 refused"), "{text}");
}

/// The positive side under the pin: one accepted use of each shape rule certifies, and each false
/// shape is refused end to end. A Lean refusal does not prove the kernel rule fired, so the layer
/// is asserted: the rule itself is what `check` refuses above.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn every_shape_rule_certifies_its_own_shape_and_refuses_a_false_one() {
    let pin = pin();
    let accepted = harness::tree("shape/accepted.ledger");
    let (code, text) = run(&["certify", &accepted, "--lean-root", &pin]);
    assert_eq!(code, 0, "the accepted shape uses: {text}");
    for (rule, reason, layer) in SHAPE_REFUSALS {
        let file = harness::tree(&format!("shape/refused/{rule}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{rule} is the kernel's to refuse: {text}");
        assert!(text.contains(reason), "{rule}: {text}");
        let (code, text) = run(&["certify", &file, "--lean-root", &pin]);
        assert_eq!(code, 1, "{rule}: {text}");
        assert_eq!(
            refused_by_lean(&text),
            layer == Layer::Lean,
            "the {layer:?} refusal of `{rule}` is not the one certify printed: {text}"
        );
    }
}

/// The citation rule is a kernel rule: `check` refuses a wrong or a narrowed sort in the fast suite
/// and Lean refuses each emitted call, so the two halves agree. The check's `↑` is not what this pins,
/// since Lean inserts it too: `a_narrower_argument_is_read_at_the_declared_sort` pins the text.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_citation_at_a_wrong_sort_is_refused_by_lean_too() {
    for name in [
        "citation_wrong_sort",
        "citation_narrower_sort",
        "citation_narrower_literal",
        "citation_narrower_premise",
        "citation_narrower_disjunction",
        "citation_narrower_premise_disjunction",
        "citation_narrower_comprehension",
        "citation_narrower_comprehension_set",
        "citation_narrower_comprehension_premise",
        "citation_narrower_not",
        "citation_narrower_implication",
        "citation_narrower_term",
        "citation_wider_parameter",
    ] {
        let file = harness::tree(&format!("refusals/{name}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{name} is the kernel's to refuse: {text}");
        let (code, text) = run(&["certify", &file]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(refused_by_lean(&text), "{name} is refused by Lean: {text}");
    }
}

/// A narrowed argument the step writes only inside a comprehension fills no atom sort: `in` reads its
/// left operand at the element sort, `=` its operands at the comparison's, and `n` sits in neither.
/// `check` takes both citations and Lean reads both emitted calls.
#[test]
fn a_narrower_argument_that_reaches_only_a_comprehension_fills_no_atom_sort() {
    let scratch = Scratch::new("narrower-comprehension-only");
    let file = scratch.write(
        "inside.ledger",
        concat!(
            "axiom K(a : Rat, x : Int, r : Rat): x in {y in Z: a + r = 1}\n",
            "\n",
            "lemma K_at_int(n : Int, x : Int, r : Rat):\n",
            "  prove: x in {y in Z: n + r = 1}\n",
            "  proof:\n",
            "    1. x in {y in Z: n + r = 1} by K(a = n, x = x, r = r)\n",
            "\n",
            "symbol card : Set Complex -> Int\n",
            "\n",
            "axiom L(a : Complex, c : Complex): card({y in Complex: a = c}) = 0\n",
            "\n",
            "lemma L_at_int(n : Int, c : Complex):\n",
            "  prove: card({y in Complex: n = c}) = 0\n",
            "  proof:\n",
            "    1. card({y in Complex: n = c}) = 0 by L(a = n, c = c)\n",
        ),
    );
    let path = file.display().to_string();
    let (code, text) = run(&["check", &path]);
    assert_eq!(code, 0, "{text}");
    let out = scratch.join("out");
    let (code, text) = run(&["certify", "--emit-lean", &out.display().to_string(), &path]);
    assert_eq!(code, 0, "{text}");
    let emitted = std::fs::read_to_string(out.join("inside.lean")).expect("the emitted module");
    let membership = "x ∈ {y ∈ (Set.univ : Set ℤ) | ((↑n : ℚ) + r) = (1 : ℚ)}";
    let comparison = "card {y ∈ (Set.univ : Set ℂ) | (↑n : ℂ) = c} = (0 : ℤ)";
    for (theorem, statement) in [
        ("theorem K_at_int (n : ℤ) (x : ℤ) (r : ℚ) : ", membership),
        ("theorem L_at_int (n : ℤ) (c : ℂ) : ", comparison),
    ] {
        assert!(
            emitted.contains(&format!("{theorem}{statement}")),
            "{emitted}"
        );
        assert!(
            emitted.contains(&format!("have h1 : {statement} := by")),
            "{emitted}"
        );
    }
    assert!(
        emitted.contains("exact K (a := (↑n : ℚ)) (x := x) (r := r)"),
        "{emitted}"
    );
    assert!(
        emitted.contains("exact L (a := (↑n : ℂ)) (c := c)"),
        "{emitted}"
    );
}

/// The narrowed argument the rule accepts: `tests/machinery/narrowed_argument.ledger` holds the
/// shapes where every relation the argument fills is at the declared sort, which the fast suite
/// checks and Lean reads here.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_narrowed_argument_whose_relations_are_at_the_declared_sort_certifies() {
    let file = harness::tree("machinery/narrowed_argument.ledger");
    let (code, text) = run(&["certify", &file]);
    assert_eq!(code, 0, "{text}");
}

/// A step whose binder takes the name a premise it cites is about reads another variable there: the
/// kernel refuses the citation, and the emitter writes the premise under a shadowing `intro`, so Lean
/// reports the same step.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_citation_that_reads_a_rebound_name_is_refused_by_lean_too() {
    let name = "citation_reads_a_rebound_name";
    let file = harness::tree(&format!("refusals/{name}.ledger"));
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 1, "{name} is the kernel's to refuse: {text}");
    let (code, text) = run(&["certify", &file]);
    assert_eq!(code, 1, "{name}: {text}");
    assert!(refused_by_lean(&text), "{name} is refused by Lean: {text}");
}

/// A scratch copy of the library with `extra` appended to its root, so a lemma that cites the image
/// laws is certified in the tree that declares them.
fn image_tree(name: &str, extra: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!(
        "ledger-cli-certify-image-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    let source = Path::new(&harness::library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy_tree(&source, &root);
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str(extra);
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// The uses and the three-premise `Image_nth_at` citation a caller of the pair law writes.
const IMAGE_CITATION: &str = "\nuse crate::int::modular::Range;\nuse crate::set::image::Image;\n\
     use crate::set::image::Image_nth_at;\nuse crate::set::image::Pairs_right;\n\n";

/// The image pair law cites the totality it needs: without it Lean refuses the emitted `exact`
/// against the theorem's arity, so the false shape is the shape the citation does not have. `check`
/// refuses the same citation in the fast suite, in `tree.rs`.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_image_pair_law_without_the_totality_premise_is_refused() {
    let main = image_tree(
        "missing",
        &format!(
            "{IMAGE_CITATION}lemma Image_nth_without_the_totality(R, xs, k):\n  \
             given 1: k in Range(length(xs))\n  \
             prove: some y in power_set(Z): [nth(xs, k), y] in R && nth(Image(R, xs), k) = y\n  \
             proof:\n    \
             2. some y in power_set(Z): [nth(xs, k), y] in R && nth(Image(R, xs), k) = y by Image_nth_at(1)\n"
        ),
    );
    let (code, text) = run(&["certify", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(refused_by_lean(&text), "{text}");
    let _ = std::fs::remove_dir_all(main.parent().expect("the scratch root"));
}

/// The positive side under the pin: a caller that cites the pair law with every premise it needs
/// certifies, so the totality and the single-valuedness the law carries are the two Lean accepts.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_image_pair_law_certifies_with_the_totality_premise() {
    let main = image_tree(
        "cited",
        &format!(
            "{IMAGE_CITATION}lemma Image_pair_at(R, xs, k):\n  \
             given 1: k in Range(length(xs))\n  \
             given 2: all w in Range(length(xs)): some y in power_set(Z): [nth(xs, w), y] in R\n  \
             given 3: Pairs_right(power_set(Z), power_set(Z), R)\n  \
             prove: some y in power_set(Z): [nth(xs, k), y] in R && nth(Image(R, xs), k) = y\n  \
             proof:\n    \
             4. some y in power_set(Z): [nth(xs, k), y] in R && nth(Image(R, xs), k) = y by Image_nth_at(1, 2, 3)\n"
        ),
    );
    let (code, text) = run(&["certify", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let _ = std::fs::remove_dir_all(main.parent().expect("the scratch root"));
}

/// The product sort's emissions: `A * B` is a Lean product type, `pair(a, b)` is `Prod.mk`, and
/// `pair_set(A, B)` is the set product `×ˢ`, entered by `Set.mk_mem_prod`, left by `Set.mem_prod`, and
/// reached by `z_in` through the product of the two constants.
#[test]
fn the_product_sort_emits_prod_mk_and_the_set_product() {
    let scratch = Scratch::new("product-sort");
    let file = scratch.write(
        "products.ledger",
        "lemma Into(A, B, a, b):\n\
         \x20 given 1: a in A\n\
         \x20 given 2: b in B\n\
         \x20 prove: pair(a, b) in pair_set(A, B)\n\
         \x20 proof:\n\
         \x20   3. pair(a, b) in pair_set(A, B) by pair_in(1, 2)\n\n\
         lemma Out(A, B, p):\n\
         \x20 given 1: p in pair_set(A, B)\n\
         \x20 prove: some a in A: some b in B: p = pair(a, b)\n\
         \x20 proof:\n\
         \x20   2. some a in A: some b in B: p = pair(a, b) by pair_out(1)\n\n\
         lemma Constant(p : Int * Rat):\n\
         \x20 prove: p in pair_set(Z, Rat)\n\
         \x20 proof:\n\
         \x20   1. p in pair_set(Z, Rat) by z_in\n\n\
         lemma Works(p : Int * Rat):\n\
         \x20 prove: p = p\n\
         \x20 proof:\n\
         \x20   1. p = p by eq_refl\n",
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &file.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("products.lean")).expect("the emitted module");
    assert!(
        module.contains("theorem Works (p : ℤ × ℚ) : p = p := by"),
        "the sort is a Lean product type: {module}"
    );
    assert!(
        module.contains(": (Prod.mk a b) ∈ (A ×ˢ B) := by"),
        "the pair is `Prod.mk` and the pair set is `×ˢ`: {module}"
    );
    assert!(module.contains("exact Set.mk_mem_prod h1 h2"), "{module}");
    assert!(
        module
            .contains("exact ⟨(p).1, (Set.mem_prod.mp h1).1, (p).2, (Set.mem_prod.mp h1).2, rfl⟩"),
        "{module}"
    );
    assert!(
        module.contains("p ∈ ((Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℚ)) := by"),
        "the product constant is the product of the two constants: {module}"
    );
    assert!(
        module.contains("exact Set.mem_prod.mpr ⟨Set.mem_univ p.1, Set.mem_univ p.2⟩"),
        "{module}"
    );
}
