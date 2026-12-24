//! `ledger verify`: every citation under a crate root, resolved against the Lean source it names.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use ast::{Decl, Source};

use crate::position;
use crate::structure::{self, Failure};

/// What a run found: one line per unresolved citation, and the counts that end the run.
pub struct Report {
    pub lines: Vec<String>,
    pub unresolved: usize,
    summary: String,
}

impl Report {
    pub fn summary(&self) -> &str {
        &self.summary
    }
}

enum Outcome {
    Resolved,
    NoFile,
    NoDeclaration,
    Invalid(String),
}

/// Resolve every citation the tree reaches. `Ok` is a run that finished, whether or not a citation
/// resolved; a tree it cannot read or a source file it cannot read is a refusal.
pub fn run(root: &Path, lean: &Path) -> Result<Report, Failure> {
    std::fs::read_dir(lean)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", lean.display())))?;
    let tree = structure::tree(root)?;
    let mut cache = BTreeMap::new();
    let mut lines = Vec::new();
    let mut cited = 0;
    let mut resolved = 0;
    let mut unresolved = 0;
    let mut not_checkable = 0;
    for (module, file) in tree.layout.modules() {
        let text = tree.text(module);
        for citation in tree.declarations(module).iter().filter_map(source) {
            cited += 1;
            let line = position::line(text, citation.offset);
            if citation.system != generate::SYSTEM {
                not_checkable += 1;
                continue;
            }
            match outcome(citation, lean, &mut cache)? {
                Outcome::Resolved => resolved += 1,
                Outcome::NoFile => {
                    unresolved += 1;
                    lines.push(unresolved_line(file, line, citation, "no such file"));
                }
                Outcome::NoDeclaration => {
                    unresolved += 1;
                    lines.push(unresolved_line(file, line, citation, "no such declaration"));
                }
                Outcome::Invalid(component) => {
                    unresolved += 1;
                    lines.push(unresolved_line(
                        file,
                        line,
                        citation,
                        &format!("no such file: {component}"),
                    ));
                }
            }
        }
    }
    Ok(Report {
        lines,
        unresolved,
        summary: format!(
            "cited {cited}, resolved {resolved}, unresolved {unresolved}, not-checkable \
             {not_checkable}"
        ),
    })
}

fn unresolved_line(file: &str, line: usize, citation: &Source, reason: &str) -> String {
    format!("{file}:{line}: {citation} does not resolve ({reason})")
}

fn source(declaration: &Decl) -> Option<&Source> {
    match declaration {
        Decl::Lemma(lemma) => lemma.body.source(),
        Decl::Def(_)
        | Decl::Symbol(_)
        | Decl::Predicate(_)
        | Decl::Opaque(_)
        | Decl::Carrier(_)
        | Decl::Alias(_)
        | Decl::Data(_)
        | Decl::Function(_)
        | Decl::Relation(_)
        | Decl::Quotient(_)
        | Decl::Module(_)
        | Decl::Use(_) => None,
    }
}

/// Whether one component of a citation's module path is one a path below the Lean root can hold: a
/// component that is empty, or that carries a separator, would name a file outside that root.
fn is_component(component: &str) -> bool {
    !component.is_empty() && !component.contains(['/', '\\'])
}

/// A declaration name may hold dots, so every split of the identifier is a candidate module prefix;
/// the longest that names a file holding the declaration is the citation. Only when none does is
/// the reason chosen, and a split whose module path cannot be a file is why the run says so.
fn outcome(
    citation: &Source,
    lean: &Path,
    cache: &mut BTreeMap<PathBuf, Option<BTreeSet<String>>>,
) -> Result<Outcome, Failure> {
    let mut invalid = None;
    let mut file_found = false;
    for (index, _) in citation.identifier.match_indices('.').rev() {
        let module = &citation.identifier[..index];
        let declaration = &citation.identifier[index + 1..];
        let components: Vec<&str> = module.split('.').collect();
        if let Some(component) = components.iter().find(|component| !is_component(component)) {
            invalid.get_or_insert_with(|| match *component {
                "" => "a module path component is empty".to_owned(),
                _ => format!("`{component}` is not a module path component"),
            });
            continue;
        }
        let path = components
            .iter()
            .fold(lean.to_path_buf(), |path, component| path.join(component))
            .with_extension("lean");
        if !cache.contains_key(&path) {
            let names = match std::fs::read_to_string(&path) {
                Ok(text) => Some(generate::lean::declared_names(&text)),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
                Err(error) => {
                    return Err(Failure::Unreadable(format!("{}: {error}", path.display())));
                }
            };
            cache.insert(path.clone(), names);
        }
        if let Some(Some(names)) = cache.get(&path) {
            file_found = true;
            if names.contains(declaration) {
                return Ok(Outcome::Resolved);
            }
        }
    }
    Ok(match invalid {
        Some(component) => Outcome::Invalid(component),
        None if file_found => Outcome::NoDeclaration,
        None => Outcome::NoFile,
    })
}
