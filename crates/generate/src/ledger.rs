//! The ledger side: the text one module's file holds, and the pair of declarations that attributes
//! one Lean declaration -- a `predicate` standing in for its statement and an `import` citing it.

use std::path::{Path, PathBuf};

use crate::lean::{self, Module};

/// Why a tree could not be emitted: the Lean tree or the output could not be read or written, or the
/// text written was refused by the parser or the kernel.
#[derive(Debug)]
pub enum Failure {
    Unreadable(String),
    Refused(String),
}

impl Failure {
    pub fn message(&self) -> &str {
        match self {
            Failure::Unreadable(message) | Failure::Refused(message) => message,
        }
    }
}

/// One declaration the generator would not name, and why.
#[derive(Debug)]
pub struct Skip {
    pub module: String,
    pub declaration: String,
    pub detail: String,
}

/// What one run wrote, over the whole tree.
#[derive(Debug)]
pub struct Report {
    pub files: usize,
    pub declarations: usize,
    pub skipped: Vec<Skip>,
}

/// The suffix an import carries, so a file names both halves of one attribution without repeating a
/// name: `X` states the stand-in and `X_attributed` cites the Lean declaration.
const ATTRIBUTED: &str = "_attributed";

/// The ledger name a Lean declaration is written under: a ledger name takes no dot, so each one is
/// `_`. A name the parser would refuse is `None`, and the declaration is reported rather than mangled.
pub fn mapped(declaration: &str) -> Option<String> {
    let mapped = declaration.replace('.', "_");
    let mut rest = mapped.as_str();
    match parse::lexeme::ident(&mut rest) {
        Ok(name) if rest.is_empty() => Some(name),
        _ => None,
    }
}

/// Emit one file per Lean module under `out/develop`, then parse and check every file written: a
/// generator that emits text this tree refuses has failed, so the run reports it and not a warning.
pub fn emit(root: &Path, out: &Path) -> Result<Report, Failure> {
    let modules = lean::tree(root).map_err(Failure::Unreadable)?;
    let mut report = Report {
        files: 0,
        declarations: 0,
        skipped: Vec::new(),
    };
    for module in modules {
        let (text, declarations, skipped) = file_of(&module)?;
        let path = out.join("develop").join(named(&module));
        write(&path, &text)?;
        check(&path, &text)?;
        report.files += 1;
        report.declarations += declarations;
        report.skipped.extend(skipped);
    }
    Ok(report)
}

/// The file one module emits, the declarations it attributes, and the ones it left out.
fn file_of(module: &Module) -> Result<(String, usize, Vec<Skip>), Failure> {
    let path = module.path();
    let mut used: Vec<String> = Vec::new();
    let mut skipped = Vec::new();
    let mut body = String::new();
    for declaration in &module.declarations {
        let Some(name) = mapped(declaration) else {
            skipped.push(Skip {
                module: path.clone(),
                declaration: declaration.clone(),
                detail: "not a ledger name".to_owned(),
            });
            continue;
        };
        let cited = format!("{name}{ATTRIBUTED}");
        if used.contains(&name) || used.contains(&cited) {
            skipped.push(Skip {
                module: path.clone(),
                declaration: declaration.clone(),
                detail: format!("maps to {name}, already declared here"),
            });
            continue;
        }
        used.push(name.clone());
        used.push(cited.clone());
        body.push_str(&format!(
            "predicate {name}\n\nlemma {cited}:\n  prove: {name}\n  source: lean:{path}.{declaration}\n\n"
        ));
    }
    let declarations = used.len() / 2;
    let printed = parse::parse_file(&body)
        .map(|declarations| ast::render(&declarations))
        .map_err(|error| {
            Failure::Refused(format!(
                "{path}: generated text does not parse: {}",
                error.message
            ))
        })?;
    let header = header(module, declarations, skipped.len());
    Ok((format!("{header}\n{printed}"), declarations, skipped))
}

/// The file header: what the module is, the counts, the naming rule, and the claim the file does and
/// does not make.
fn header(module: &Module, declarations: usize, skipped: usize) -> String {
    let counts = if skipped == 0 {
        format!("{declarations} declarations, all attributed")
    } else {
        format!("{declarations} declarations, all attributed, {skipped} skipped")
    };
    format!(
        "# Lean module {}, {counts}.\n\
         # A Lean name is written here with `_` for its `.`, since a ledger name takes no dot.\n\
         # A statement stands in for the Lean one and is not a transcription; the import cites it.\n",
        module.path()
    )
}

fn named(module: &Module) -> PathBuf {
    let mut path = PathBuf::new();
    for component in &module.components {
        path.push(component);
    }
    path.with_extension("ledger")
}

fn write(path: &Path, text: &str) -> Result<(), Failure> {
    if let Some(directory) = path.parent() {
        std::fs::create_dir_all(directory)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", directory.display())))?;
    }
    std::fs::write(path, text)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", path.display())))
}

fn check(path: &Path, text: &str) -> Result<(), Failure> {
    let declarations = parse::parse_file(text)
        .map_err(|error| Failure::Refused(format!("{}: {}", path.display(), error.message)))?;
    for report in kernel::check_file(&declarations, path) {
        if let Err(refusal) = report.result {
            return Err(Failure::Refused(format!("{}: {refusal}", path.display())));
        }
    }
    Ok(())
}
