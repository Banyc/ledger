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
