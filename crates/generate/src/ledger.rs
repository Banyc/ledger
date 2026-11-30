//! The ledger side: the text one module's file holds, and the pair of declarations that attributes
//! one Lean declaration -- a `predicate` standing in for its statement and an `import` citing it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use kernel::under_assumptions;

use crate::lean::{self, Module};

/// Why a tree could not be emitted: the output is not somewhere a declaration may stand, the Lean
/// tree or the output could not be read or written, or the text written was refused by the parser or
/// the kernel.
#[derive(Debug)]
pub enum Failure {
    Misplaced(String),
    Unreadable(String),
    Refused(String),
}

impl Failure {
    pub fn message(&self) -> &str {
        match self {
            Failure::Misplaced(message)
            | Failure::Unreadable(message)
            | Failure::Refused(message) => message,
        }
    }
}

/// Why one declaration is not in the file its module emitted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason {
    /// The Lean name is not one a ledger file can write.
    Unnamable,
    /// Another declaration in this module already maps to the same ledger name.
    Collision { name: String },
}

impl Reason {
    /// The category the closing line counts.
    pub fn category(&self) -> &'static str {
        match self {
            Reason::Unnamable => "not a ledger name",
            Reason::Collision { .. } => "already declared",
        }
    }

    /// The whole phrase one skip prints, which for a collision names the name it lost to.
    pub fn detail(&self) -> String {
        match self {
            Reason::Unnamable => self.category().to_owned(),
            Reason::Collision { name } => format!("maps to {name}, already declared here"),
        }
    }
}

/// One declaration the generator would not name, and why.
#[derive(Debug)]
pub struct Skip {
    pub module: String,
    pub declaration: String,
    pub reason: Reason,
}

/// What one run wrote, over the whole tree.
#[derive(Debug)]
pub struct Report {
    pub files: usize,
    pub declarations: usize,
    pub skipped: Vec<Skip>,
}

impl Report {
    /// The line a run ends with: the counts it wrote, and every category of declaration it left
    /// out, so a tree of thousands of declarations cannot be read as complete when it is not.
    pub fn summary(&self) -> String {
        let mut line = format!(
            "{} files, {} declarations, all attributed, {} skipped",
            self.files,
            self.declarations,
            self.skipped.len()
        );
        if self.skipped.is_empty() {
            return line;
        }
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for skip in &self.skipped {
            *counts.entry(skip.reason.category()).or_default() += 1;
        }
        let categories: Vec<String> = counts
            .iter()
            .map(|(category, count)| format!("{count} {category}"))
            .collect();
        line.push_str(": ");
        line.push_str(&categories.join(", "));
        line
    }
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

/// Emit one file per Lean module under `out/develop`. Every file is parsed and checked before any is
/// written, so a tree this process refuses leaves nothing on disk; and `out` is refused before the
/// Lean tree is even read, since `<out>/develop` is where every predicate and import must stand.
pub fn emit(root: &Path, out: &Path) -> Result<Report, Failure> {
    if !under_assumptions(out) {
        return Err(Failure::Misplaced(format!(
            "{}: `--out` must sit under a directory named `assumptions`, since a predicate and an \
             import may be declared only in a file there",
            out.display()
        )));
    }
    let modules = lean::tree(root).map_err(Failure::Unreadable)?;
    let mut report = Report {
        files: 0,
        declarations: 0,
        skipped: Vec::new(),
    };
    let mut planned: Vec<(PathBuf, String)> = Vec::with_capacity(modules.len());
    for module in modules {
        let (text, declarations, skipped) = file_of(&module)?;
        let path = out.join("develop").join(named(&module));
        check(&path, &text)?;
        planned.push((path, text));
        report.files += 1;
        report.declarations += declarations;
        report.skipped.extend(skipped);
    }
    for (path, text) in &planned {
        write(path, text)?;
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
                reason: Reason::Unnamable,
            });
            continue;
        };
        let cited = format!("{name}{ATTRIBUTED}");
        if used.contains(&name) || used.contains(&cited) {
            skipped.push(Skip {
                module: path.clone(),
                declaration: declaration.clone(),
                reason: Reason::Collision { name },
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

/// The path one module's file is written at. The `.lean` is replaced, not the last extension: a
/// module `Main.v2` and a module `Main` are two files, and neither overwrites the other.
fn named(module: &Module) -> PathBuf {
    let (stem, directories) = module
        .components
        .split_last()
        .expect("a module has a file name");
    let mut path: PathBuf = directories.iter().map(String::as_str).collect();
    path.push(format!("{stem}.ledger"));
    path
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
