//! The logic fixtures emit a proof term for every rule they use, and none falls back to `skip`.

use std::path::{Path, PathBuf};

use certify::{Request, run};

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

#[test]
fn every_logic_fixture_emits_a_proof_term() {
    for fixture in fixtures() {
        let scratch = Scratch::new(
            fixture
                .file_stem()
                .and_then(|stem| stem.to_str())
                .expect("a fixture name"),
        );
        let out = scratch.0.join("lean");
        let report = run(&Request {
            roots: std::slice::from_ref(&fixture),
            out: Some(&out),
            lean_root: None,
            audit: false,
            core: false,
            run: false,
        })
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
