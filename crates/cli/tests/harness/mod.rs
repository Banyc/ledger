//! What every integration test needs: run the binary, and walk a directory of fixtures.
#![allow(dead_code)] // each test binary links the whole harness and uses part of it.

use std::path::{Path, PathBuf};
use std::process::Command;

pub fn run(arguments: &[&str]) -> (i32, String) {
    run_in(None, arguments)
}

/// The same, with extra environment variables, for a verb whose pin `LEDGER_LEAN` names.
pub fn run_with(environment: &[(&str, &str)], arguments: &[&str]) -> (i32, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ledger"));
    command.args(arguments);
    for (name, value) in environment {
        command.env(name, value);
    }
    let output = command.output().expect("the binary runs");
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    (output.status.code().unwrap_or(-1), text)
}

/// The same, from a chosen directory, for a verb whose argument is read relative to it.
pub fn run_in(directory: Option<&Path>, arguments: &[&str]) -> (i32, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ledger"));
    command.args(arguments);
    if let Some(directory) = directory {
        command.current_dir(directory);
    }
    let output = command.output().expect("the binary runs");
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    (output.status.code().unwrap_or(-1), text)
}

/// Every fixture under `tests/<directory>`, in path order.
pub fn fixtures(directory: &str) -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    let mut found = Vec::new();
    walk(&root.join(directory), &mut found);
    found.sort();
    found
}

/// A path under `tests/`, for the fixtures that need a whole tree.
pub fn tree(name: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    root.join(name).display().to_string()
}

pub fn library(name: &str) -> String {
    at("std", name)
}

pub fn assumption(name: &str) -> String {
    at("std", name)
}

fn at(directory: &str, name: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    root.join(directory).join(name).display().to_string()
}

fn walk(directory: &Path, found: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path: PathBuf = entry.path();
        if path.is_dir() {
            walk(&path, found);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            found.push(path.display().to_string());
        }
    }
}

/// Every `.ledger` file of the library, in path order.
pub fn library_files() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut found = Vec::new();
    walk(&root, &mut found);
    found.sort();
    found
}

/// A scratch directory that removes itself, so a failed test leaves nothing behind.
pub struct Scratch(PathBuf);

impl Scratch {
    pub fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!("ledger-cli-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }

    pub fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    pub fn write(&self, name: &str, text: &str) -> PathBuf {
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

/// Every file under `from` into `to`, so a copied tree reads as the tree it copied.
pub fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a scratch directory");
    for entry in std::fs::read_dir(from).expect("a directory is read") {
        let path = entry.expect("an entry").path();
        let target = to.join(path.file_name().expect("a name"));
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target).expect("a copied file");
        }
    }
}

/// A file installed as `std/<module>.ledger` in a copy of the library, so its `use` lines resolve.
pub fn installed_file(scratch: &Scratch, file: &str, module: &str) -> PathBuf {
    let root = scratch.join("std");
    let source = Path::new(&library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy_tree(&source, &root);
    std::fs::copy(file, root.join(format!("{module}.ledger"))).expect("the file is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str(&format!("\nmod {module};\n"));
    std::fs::write(&main, text).expect("the root is written");
    main
}
