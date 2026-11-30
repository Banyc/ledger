//! The pins: `kernel::rules` is reached by the replay alone, so a certificate cannot name it; and
//! the runner refuses an environment whose toolchain or `.lake` is not the pin, rather than
//! building one.

use std::path::{Path, PathBuf};
use std::time::Duration;

use certify::{Failure, Report, Request, run};

#[test]
fn a_certificate_cannot_name_the_kernel_rules() {
    let cases = trybuild::TestCases::new();
    cases.compile_fail("tests/ui/rules.rs");
}

/// A directory the test writes an environment into and removes afterwards.
struct Environment(PathBuf);

impl Environment {
    fn new(name: &str) -> Environment {
        let path =
            std::env::temp_dir().join(format!("ledger-certify-pin-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Environment(path)
    }

    /// The three pin files, then whatever the caller changes.
    fn pinned(self, toolchain: &str) -> Environment {
        let pins = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean");
        for file in ["lakefile.toml", "lake-manifest.json"] {
            std::fs::copy(pins.join(file), self.0.join(file)).expect("a pin file");
        }
        std::fs::write(self.0.join("lean-toolchain"), toolchain).expect("a toolchain");
        self
    }
}

impl Drop for Environment {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A one-lemma tree, emitted without Lean, for a check that refuses before Lean runs.
fn tree(name: &str) -> (Environment, Report) {
    let scratch = Environment::new(name);
    let file = scratch.0.join("unit.ledger");
    std::fs::write(
        &file,
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    )
    .expect("a fixture");
    let out = scratch.0.join("lean-out");
    let report = run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
    .expect("the fixture emits");
    (scratch, report)
}

/// The refusal `check` reaches within `SECONDS`, so a guard that ran `lake` would be a failure
/// rather than a build.
const SECONDS: u64 = 30;

fn refuse(report: &Report, environment: &Path) -> Failure {
    let (sender, receiver) = std::sync::mpsc::channel();
    let report = Report {
        modules: report.modules.clone(),
        root: report.root.clone(),
    };
    let environment = environment.to_path_buf();
    std::thread::spawn(move || {
        let _ = sender.send(certify::lean::check(&report, Some(&environment)));
    });
    receiver
        .recv_timeout(Duration::from_secs(SECONDS))
        .expect("the refusal does not run lake")
        .expect_err("the environment is not the pin")
}

#[test]
fn a_mismatched_toolchain_is_refused_with_the_pin() {
    let (_scratch, report) = tree("mismatched");
    let environment = Environment::new("mismatched-env").pinned("leanprover/lean4:v4.30.0");
    let failure = refuse(&report, &environment.0);
    let Failure::Unreadable(message) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    assert!(message.contains("v4.30.0"), "{message}");
    assert!(message.contains("v4.35.0"), "{message}");
}

#[test]
fn an_environment_without_a_lake_is_refused_with_the_pin() {
    let (_scratch, report) = tree("unbuilt");
    let pins = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean");
    let toolchain = std::fs::read_to_string(pins.join("lean-toolchain")).expect("the pin");
    let environment = Environment::new("unbuilt-env").pinned(&toolchain);
    let failure = refuse(&report, &environment.0);
    let Failure::Unreadable(message) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    assert!(message.contains("no `.lake`"), "{message}");
    assert!(message.contains("Mathlib"), "{message}");
}
