//! `ledger certify`: the statement translation, the Lean tree `--emit-lean` writes, and the Lean
//! run that checks it.

pub mod emit;
pub mod lean;
pub mod translate;

/// The version of the statement translation, printed by `primitives --certify` beside the pins so a
/// reader knows which translation the counts belong to.
pub const TRANSLATION_VERSION: &str = "1";

use std::path::PathBuf;

use kernel::Refusal;

/// Why a certify run stopped: a tree or a flag it could not read, or declarations it refused.
#[derive(Debug)]
pub enum Failure {
    Unreadable(String),
    Unsupported(String),
    Refused(Vec<Refusal>),
}

impl Failure {
    pub fn message(&self) -> String {
        match self {
            Failure::Unreadable(message) | Failure::Unsupported(message) => message.clone(),
            Failure::Refused(refusals) => refusals
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        }
    }
}

/// What one run wrote, and the directory it wrote it under.
#[derive(Debug)]
pub struct Report {
    pub modules: Vec<PathBuf>,
    pub root: PathBuf,
}

/// What a certify run is asked for. Without `run` the tree is written and Lean is not called.
/// `lean_root` is the Lake package the run and a `from:` clause resolve against, and `--core` is
/// refused because printing the elaborated terms is version two.
pub struct Request<'a> {
    pub roots: &'a [PathBuf],
    pub out: Option<&'a std::path::Path>,
    pub lean_root: Option<&'a std::path::Path>,
    pub audit: bool,
    pub core: bool,
    pub run: bool,
}

/// Run one certify request.
pub fn run(request: &Request) -> Result<Report, Failure> {
    if request.core {
        return Err(Failure::Unsupported(
            "`--core` prints the elaborated terms, and this version emits Lean text only"
                .to_owned(),
        ));
    }
    if !request.run && request.out.is_none() {
        return Err(Failure::Unsupported(
            "this version emits source, so it needs `--emit-lean <dir>`".to_owned(),
        ));
    }
    let temporary;
    let out = match request.out {
        Some(path) => path.to_path_buf(),
        None => {
            temporary = scratch();
            temporary.clone()
        }
    };
    let report = emit::tree(request, &out)?;
    let checked = if request.run {
        lean::check(&report, request.lean_root)
    } else {
        Ok(())
    };
    if request.out.is_none() {
        let _ = std::fs::remove_dir_all(&out);
    }
    checked?;
    Ok(report)
}

fn scratch() -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|elapsed| elapsed.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("ledger-certify-{}-{nanos}", std::process::id()))
}
