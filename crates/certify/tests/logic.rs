//! The logic fixtures emit a proof term for every rule they use, and Lean accepts the tree. Lean is
//! a 5 GB build, so the two tests that call it are `#[ignore]`d: `LEDGER_LEAN=<pin directory> cargo
//! nextest run --run-ignored only -E 'test(logic)'`. A missing or mismatched pin is a refusal.

use std::path::{Path, PathBuf};

use certify::{Failure, Report, Request, run};

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!(
            "ledger-certify-logic-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::write(&path, text).expect("a scratch file");
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn fixtures() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/notes/logic");
    let mut found = Vec::new();
    let mut pending = vec![root];
    while let Some(directory) = pending.pop() {
        for entry in std::fs::read_dir(&directory).expect("the logic fixtures") {
            let path = entry.expect("a fixture").path();
            if path.is_dir() {
                pending.push(path);
            } else if path
                .extension()
                .is_some_and(|extension| extension == "ledger")
            {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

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

/// The `.olean` directories this process still has: a run removes its own, refused or not.
fn oleans() -> Vec<PathBuf> {
    let prefix = format!("ledger-certify-olean-{}-", std::process::id());
    std::fs::read_dir(std::env::temp_dir())
        .expect("the temp directory")
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            let name = path.file_name()?.to_str()?.to_owned();
            name.starts_with(&prefix).then_some(path)
        })
        .collect()
}

fn name(fixture: &Path) -> String {
    fixture
        .file_stem()
        .and_then(|stem| stem.to_str())
        .expect("a fixture name")
        .to_owned()
}

#[test]
fn every_logic_fixture_emits_a_proof_term() {
    for fixture in fixtures() {
        let scratch = Scratch::new(&name(&fixture));
        let out = scratch.0.join("lean");
        let report = emit(&fixture, &out)
            .unwrap_or_else(|failure| panic!("{}: {}", fixture.display(), failure.message()));
        for module in report.modules {
            let text = std::fs::read_to_string(&module).expect("an emitted module");
            assert!(
                !text.contains("skip"),
                "{}: {} still emits `skip`:\n{text}",
                fixture.display(),
                module.display()
            );
        }
    }
}

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn every_logic_fixture_certifies() {
    for fixture in fixtures() {
        let scratch = Scratch::new(&name(&fixture));
        let out = scratch.0.join("lean");
        let report = emit(&fixture, &out)
            .unwrap_or_else(|failure| panic!("{}: {}", fixture.display(), failure.message()));
        certify::lean::check(&report, None)
            .unwrap_or_else(|failure| panic!("{}: {}", fixture.display(), failure.message()));
        assert!(
            oleans().is_empty(),
            "the run left its `.olean`s behind: {report:?}"
        );
    }
}

const TWO: &str = "\
lemma Two(x):
  given 1: x = x
  prove: x = x
  proof:
    2. x = x by hypothesis(1)
    3. x = x by hypothesis(2)
";

#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn a_deleted_have_is_refused_at_the_ledger_step_that_wrote_it() {
    let scratch = Scratch::new("deleted");
    let file = scratch.write("deleted.ledger", TWO);
    let out = scratch.0.join("lean");
    let report = emit(&file, &out).expect("the file emits");
    let module = out.join("deleted.lean");
    let text = std::fs::read_to_string(&module).expect("the emitted module");
    let lines: Vec<&str> = text.lines().collect();
    let at = lines
        .iter()
        .position(|line| line.trim_start().starts_with("have h2 : "))
        .expect("the first step's `have`");
    let mut broken = lines.clone();
    let deleted = broken.drain(at..at + 3).collect::<Vec<_>>();
    assert_eq!(
        deleted[0].trim_start(),
        "have h2 : x = x := by",
        "{deleted:?}"
    );
    std::fs::write(&module, broken.join("\n")).expect("the mutated module");
    let failure = certify::lean::check(&report, None).expect_err("the run refuses the tree");
    assert!(
        oleans().is_empty(),
        "the refused run left its `.olean`s behind"
    );
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    let step = format!("{}:6 step 3: ", file.display());
    assert!(
        refusals
            .iter()
            .any(|refusal| refusal.to_string().starts_with(&step)),
        "{refusals:?}"
    );
    assert!(
        !failure.message().contains(&module.display().to_string()),
        "the refusal names the emitted position: {}",
        failure.message()
    );
}
