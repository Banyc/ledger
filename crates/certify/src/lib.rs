//! `ledger certify`: the statement translation and the Lean tree `--emit-lean` writes. Version one
//! emits Lean source and calls no Lean; the tactics and the run are the next stage's.

pub mod emit;
pub mod translate;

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

/// What one `--emit-lean` run wrote.
#[derive(Debug)]
pub struct Report {
    pub modules: Vec<PathBuf>,
}

/// What a certify run is asked for. `--lean-root` and `--audit` parse and are read by later
/// stages; `--core` is refused, because printing the elaborated terms is version two.
pub struct Request<'a> {
    pub roots: &'a [PathBuf],
    pub out: Option<&'a std::path::Path>,
    pub lean_root: Option<&'a std::path::Path>,
    pub audit: bool,
    pub core: bool,
}

/// Run one certify request.
pub fn run(request: &Request) -> Result<Report, Failure> {
    if request.core {
        return Err(Failure::Unsupported(
            "`--core` prints the elaborated terms, and this version emits Lean text only"
                .to_owned(),
        ));
    }
    let Some(out) = request.out else {
        return Err(Failure::Unsupported(
            "this version emits source, so it needs `--emit-lean <dir>`".to_owned(),
        ));
    };
    emit::tree(request, out)
}
