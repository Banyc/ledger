//! `ledger verify`: every citation under a crate root, resolved against the Lean source it names.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use ast::{Decl, LemmaBody, Source};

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
    let root = if root.is_dir() {
        root.join("main.ledger")
    } else {
        root.to_path_buf()
    };
    let tree = structure::tree(&root)?;
    let directory = root
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut cache = BTreeMap::new();
    let mut lines = Vec::new();
    let mut cited = 0;
    let mut resolved = 0;
    let mut unresolved = 0;
    let mut not_checkable = 0;
    for (module, file) in tree.layout.modules() {
        let text = std::fs::read_to_string(directory.join(file))
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", file)))?;
        let mut sources = text.lines().enumerate().filter_map(|(index, line)| {
            line.trim()
                .strip_prefix("source:")
                .map(|rest| (index + 1, rest.trim()))
        });
        for citation in tree.declarations(module).iter().filter_map(source) {
            cited += 1;
            let (line, _) = sources.next().ok_or_else(|| {
                Failure::Unreadable(format!("{file}: the citation has no `source:` line"))
            })?;
            if citation.system != "lean" {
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
        Decl::Lemma(lemma) => match &lemma.body {
            LemmaBody::Import(source) => Some(source),
            LemmaBody::Both { source, .. } => Some(source),
            LemmaBody::Proof(_) => None,
        },
        Decl::Def(_) | Decl::Symbol(_) | Decl::Predicate(_) | Decl::Module(_) | Decl::Use(_) => {
            None
        }
    }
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
        if let Some(component) = components
            .iter()
            .find(|component| component.is_empty() || **component == "..")
        {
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
                Ok(text) => Some(declarations(&text)),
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

fn declarations(text: &str) -> BTreeSet<String> {
    text.lines()
        .filter_map(|line| {
            let line = line.trim_start();
            let rest = ["theorem", "lemma", "def"]
                .into_iter()
                .find_map(|keyword| line.strip_prefix(keyword))
                .filter(|rest| rest.starts_with(char::is_whitespace))?
                .trim_start();
            let end = rest
                .find(|character: char| {
                    character.is_whitespace() || matches!(character, ':' | '(' | '{' | '[')
                })
                .unwrap_or(rest.len());
            (end > 0).then(|| rest[..end].to_owned())
        })
        .collect()
}
