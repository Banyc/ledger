//! The Lean tree `--emit-lean` writes: one file per module, at the module's path, in the order the
//! replay checks a file's declarations, because Lean has no forward reference.

mod arith;
mod blocks;
mod connectives;
mod equality;
mod quantifiers;
mod sets;
mod structure;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use ast::{Decl, Name, Predicate, SortName, Symbol};
use kernel::env::{Env, Quiet, Recorded};
use kernel::schedule;
use kernel::sort::{Scope, Sorts};
use kernel::{Refusal, Site};

use crate::translate::{Collected, Ctx};
use crate::{Failure, Report, Request};

/// The prelude every emitted file imports: one opaque `Any` for the whole tree, and Mathlib, which is
/// where `Set`, `ℂ`, `𝒫` and the Lean tactics came from. A copy of `Any` per file would be a second
/// type.
const PRELUDE: &str = "\
/-
  The prelude every emitted file imports. `Any` is one opaque type for the whole tree, so a symbol
  of sort `Any` is one function; a type parameter per declaration would prove `False`.
-/
import Mathlib

/-- The ledger's opaque sort: a type with no equations, so an unbacked symbol keeps its freedom. -/
axiom Any : Type
";

/// The module name of the emitted prelude.
const PRELUDE_MODULE: &str = "Ledger.Prelude";

/// One file of a read tree: where it is, what it says, and the source lines its declarations open
/// at, so a Lean message names the `.ledger` line and step rather than the emitted position.
struct Read {
    path: PathBuf,
    declarations: Vec<Decl>,
    lines: SourceLines,
}

/// A crate root and every file its `mod` lines reach.
struct Rooted {
    layout: modules::Layout,
    root: String,
    files: BTreeMap<String, Read>,
}

/// Where each declaration and each numbered step starts in a `.ledger` file.
#[derive(Default)]
pub(super) struct SourceLines {
    headers: BTreeMap<Name, usize>,
    steps: BTreeMap<Name, BTreeMap<u32, usize>>,
}

impl SourceLines {
    pub(super) fn header(&self, name: &str) -> Option<usize> {
        self.headers.get(name).copied()
    }

    pub(super) fn step(&self, name: &str, number: u32) -> Option<usize> {
        self.steps
            .get(name)
            .and_then(|steps| steps.get(&number))
            .copied()
    }
}

/// Write the Lean tree a certify request names.
pub fn tree(request: &Request, out: &Path) -> Result<Report, Failure> {
    let mut total: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut texts: Vec<(PathBuf, String)> = Vec::new();
    for root in request.roots {
        let rooted = read_tree(root)?;
        for (module, path) in rooted.layout.modules() {
            let lean = lean_name(
                module,
                &rooted.root,
                rooted.files.get(path).map(|read| &read.path),
            );
            let target = out.join(lean.replace('.', "/")).with_extension("lean");
            if let Some(held) = total.insert(target.clone(), lean.clone()) {
                return Err(Failure::Refused(vec![refusal(
                    &held,
                    &format!(
                        "{} names module {lean} a second time, and one emit directory holds one file \
                         of that name",
                        target.display()
                    ),
                )]));
            }
            let read = rooted
                .files
                .get(path)
                .expect("the layout names a file the walk read");
            let imports = imports(read, module);
            texts.push((target, module_text(read, &lean, &imports)?));
        }
    }
    let prelude = out
        .join(PRELUDE_MODULE.replace('.', "/"))
        .with_extension("lean");
    write(&prelude, PRELUDE)?;
    let mut modules = vec![prelude];
    for (target, text) in texts {
        write(&target, &text)?;
        modules.push(target);
    }
    modules.sort();
    modules.dedup();
    Ok(Report {
        modules,
        root: out.to_path_buf(),
    })
}

fn write(target: &Path, text: &str) -> Result<(), Failure> {
    if let Some(parent) = target.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", parent.display())))?;
    }
    std::fs::write(target, text)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", target.display())))
}

/// The imports a module's file writes: the prelude, then the module of every `mod` it declares.
fn imports(read: &Read, module: &modules::Module) -> Vec<String> {
    let mut imports = vec![format!("import {PRELUDE_MODULE}")];
    for declaration in &read.declarations {
        let Decl::Module(child) = declaration else {
            continue;
        };
        imports.push(format!("import {}", lean_path(&module.child(child))));
    }
    imports
}

/// A child module's Lean name: the layout's path with `crate` dropped and `::` written `.`.
fn lean_path(module: &modules::Module) -> String {
    module
        .to_string()
        .trim_start_matches("crate::")
        .replace("::", ".")
}

/// The Lean module name of a module: its path, except that the root is named by its file's stem, or
/// by its directory's name when the file is a directory module.
fn lean_name(module: &modules::Module, root: &str, path: Option<&PathBuf>) -> String {
    if !module.is_root() {
        return lean_path(module);
    }
    let file = path
        .and_then(|path| path.file_name())
        .and_then(|name| name.to_str())
        .unwrap_or(root);
    if file == modules::WIRING {
        return path
            .and_then(|path| path.parent())
            .and_then(|parent| parent.file_name())
            .and_then(|name| name.to_str())
            .unwrap_or(root)
            .to_owned();
    }
    Path::new(file)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or(root)
        .to_owned()
}

/// Read a root file and every file its `mod` lines reach. A root that declares no `mod` is a module
/// of its own and nothing beside it is read, because the files beside a library root belong to
/// another tree.
fn read_tree(root: &Path) -> Result<Rooted, Failure> {
    let root = if root.is_dir() {
        root.join(modules::ROOT)
    } else {
        root.to_path_buf()
    };
    let directory = root
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let read = read_file(&root)?;
    let mut files = BTreeMap::new();
    let mut sources = Vec::new();
    let mut paths = Vec::new();
    if read
        .declarations
        .iter()
        .any(|declaration| matches!(declaration, Decl::Module(_)))
    {
        walk(&directory, &mut paths).map_err(Failure::Unreadable)?;
    } else {
        paths.push(root.clone());
    }
    for path in paths {
        let key = key(&path, &directory);
        let read = read_file(&path)?;
        sources.push(source(&key, &read.declarations));
        files.insert(key, read);
    }
    let root_key = key(&root, &directory);
    let layout = modules::Layout::build(&root_key, sources).map_err(|errors| {
        Failure::Unreadable(
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })?;
    Ok(Rooted {
        layout,
        root: root_key,
        files,
    })
}

fn key(path: &Path, directory: &Path) -> String {
    path.strip_prefix(directory)
        .unwrap_or(path)
        .to_string_lossy()
        .trim_start_matches('/')
        .to_owned()
}

fn read_file(path: &Path) -> Result<Read, Failure> {
    let text = std::fs::read_to_string(path)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", path.display())))?;
    let declarations = parse::parse_file(&text)
        .map_err(|error| Failure::Unreadable(format!("{}: {}", path.display(), error.message)))?;
    Ok(Read {
        path: path.to_path_buf(),
        declarations,
        lines: scan_lines(&text),
    })
}

/// The declaration and step lines of a `.ledger` file, for the marker each emitted step carries.
fn scan_lines(text: &str) -> SourceLines {
    let mut lines = SourceLines::default();
    let mut lemma: Option<Name> = None;
    for (index, line) in text.lines().enumerate() {
        let number = index + 1;
        let trimmed = line.trim_start();
        let header = |keyword: &str| -> Option<Name> {
            let rest = trimmed.strip_prefix(keyword)?.strip_prefix(' ')?;
            Some(
                rest.chars()
                    .take_while(|character| character.is_alphanumeric() || *character == '_')
                    .collect(),
            )
        };
        if let Some(name) = header("lemma") {
            lines.headers.insert(name.clone(), number);
            lines.steps.insert(name.clone(), BTreeMap::new());
            lemma = Some(name);
            continue;
        }
        if let Some(name) = header("symbol").or_else(|| header("predicate")) {
            lines.headers.insert(name, number);
            continue;
        }
        let Some(name) = &lemma else {
            continue;
        };
        let Some((digits, _)) = trimmed.split_once('.') else {
            continue;
        };
        if digits.is_empty() || !digits.chars().all(|character| character.is_ascii_digit()) {
            continue;
        }
        let Ok(step) = digits.parse::<u32>() else {
            continue;
        };
        lines
            .steps
            .get_mut(name)
            .expect("a step follows its lemma")
            .insert(step, number);
    }
    lines
}

fn source(path: &str, declarations: &[Decl]) -> modules::Source {
    let mut provides = Vec::new();
    let mut declares = Vec::new();
    let mut uses = Vec::new();
    for declaration in declarations {
        match declaration {
            Decl::Def(def) => provides.push(def.name.clone()),
            Decl::Lemma(lemma) => provides.push(lemma.name.clone()),
            Decl::Symbol(symbol) => provides.push(symbol.name.clone()),
            Decl::Predicate(predicate) => provides.push(predicate.name.clone()),
            Decl::Module(name) => declares.push(name.clone()),
            Decl::Use(path) => uses.push(modules::Named {
                start: match path.start {
                    ast::Start::Crate => modules::Start::Crate,
                    ast::Start::This => modules::Start::This,
                    ast::Start::Up(times) => modules::Start::Up(times),
                },
                segments: path.segments.clone(),
            }),
        }
    }
    modules::Source {
        path: path.to_owned(),
        provides,
        declares,
        uses,
    }
}

fn walk(directory: &Path, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|error| format!("{}: {error}", directory.display()))?
            .path();
        if path.is_dir() {
            walk(&path, found)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            found.push(path);
        }
    }
    found.sort();
    Ok(())
}

/// One module's text: the namespace, its declarations in the replay's order, and the module's end.
fn module_text(read: &Read, lean: &str, imports: &[String]) -> Result<String, Failure> {
    let mut env = Env::default();
    let mut sorts = Sorts::default();
    let gated = kernel::check::gate(&read.declarations, &mut env, &read.path);
    let ordered = schedule::build(&read.declarations);
    let mut refused: Vec<Option<String>> = ordered.refused.clone();
    for (position, index) in ordered.declarations.iter().enumerate() {
        if refused[position].is_none() {
            refused[position] = gated[*index].clone();
        }
    }

    let mut body = String::new();
    let mut refusals = Vec::new();
    let mut signatures = structure::Signatures::default();
    // A declaration the schedule dropped sits at no sequence position, so its reason is reported here;
    // without this the run would write a tree the declaration is silently missing from.
    for (position, reason) in refused.iter().enumerate() {
        if let Some(reason) = reason
            && !ordered.sequence.contains(&position)
        {
            refusals.push(refusal(&ordered.names[position], reason));
        }
    }
    for position in &ordered.sequence {
        let index = ordered.declarations[*position];
        if let Some(reason) = &refused[*position] {
            refusals.push(refusal(&ordered.names[*position], reason));
            continue;
        }
        let emitted = match &read.declarations[index] {
            Decl::Def(def) => {
                kernel::check::define(&mut env, def, &Scope::default(), &mut sorts, &mut Quiet)
                    .map(|()| String::new())
            }
            Decl::Lemma(lemma) => structure::lemma_text(
                &mut env,
                &mut sorts,
                lemma,
                &read.path,
                &read.lines,
                &mut signatures,
            ),
            Decl::Symbol(symbol) => symbol_text(&mut sorts, symbol, read),
            Decl::Predicate(predicate) => predicate_text(&mut sorts, predicate, read),
            Decl::Module(_) | Decl::Use(_) => Ok(String::new()),
        };
        match emitted {
            Ok(text) => body.push_str(&text),
            Err(reason) => refusals.push(refusal(&ordered.names[*position], &reason)),
        }
    }
    if !refusals.is_empty() {
        return Err(Failure::Refused(refusals));
    }
    let mut text = String::new();
    for line in imports {
        text.push_str(line);
        text.push('\n');
    }
    text.push('\n');
    if !body.is_empty() {
        text.push_str(&format!("namespace {lean}\n\n"));
        text.push_str(&body);
        text.push_str(&format!("\nend {lean}\n"));
    }
    Ok(text)
}

fn symbol_text(sorts: &mut Sorts, symbol: &Symbol, read: &Read) -> Result<String, String> {
    let mut collected = Collected::default();
    let signature = translate_signature(
        &Env::default(),
        sorts,
        &mut collected,
        &symbol.arguments,
        Some(&symbol.result),
    )?;
    Ok(format!(
        "{}axiom {} : {signature}\n\n",
        header_marker(read, &symbol.name),
        symbol.name
    ))
}

fn predicate_text(sorts: &mut Sorts, predicate: &Predicate, read: &Read) -> Result<String, String> {
    let mut collected = Collected::default();
    let signature = translate_signature(
        &Env::default(),
        sorts,
        &mut collected,
        &predicate.arguments,
        None,
    )?;
    Ok(format!(
        "{}axiom {} : {signature}\n\n",
        header_marker(read, &predicate.name),
        predicate.name
    ))
}

fn header_marker(read: &Read, name: &str) -> String {
    match read.lines.header(name) {
        Some(line) => format!("{}\n", marker(&read.path, line, 0)),
        None => String::new(),
    }
}

fn translate_signature(
    env: &Env,
    sorts: &mut Sorts,
    collected: &mut Collected,
    arguments: &[SortName],
    result: Option<&SortName>,
) -> Result<String, String> {
    let recorded = Recorded::default();
    let mut ctx = Ctx::new(env, sorts, &recorded, collected);
    ctx.signature(arguments, result)
}

/// The marker an emitted step carries: the `.ledger` file, line and step it came from, so the
/// runner reads Lean's position back into the source. It is a comment, so Lean ignores it, and
/// this module is the one place that writes and reads its spelling.
const MARKER: &str = "--@";

/// One marker: where it sits in the emitted file, and the `.ledger` line and step it came from.
#[derive(Debug)]
pub struct Marker {
    pub line: usize,
    pub source: PathBuf,
    pub source_line: usize,
    pub step: u32,
}

pub(super) fn marker(path: &Path, line: usize, step: u32) -> String {
    format!("{MARKER} {}:{line}:{step}", path.display())
}

/// The marker on one line of an emitted file, or `None` for a line that carries none.
pub fn marker_at(text: &str, line: usize) -> Option<Marker> {
    let rest = text.trim_start().strip_prefix(MARKER)?.strip_prefix(' ')?;
    let mut parts = rest.rsplitn(3, ':');
    let step = parts.next()?.parse().ok()?;
    let source_line = parts.next()?.parse().ok()?;
    let source = PathBuf::from(parts.next()?);
    Some(Marker {
        line,
        source,
        source_line,
        step,
    })
}

pub(super) fn line(out: &mut String, depth: usize, text: &str) {
    for _ in 0..depth {
        out.push_str("  ");
    }
    out.push_str(text);
    out.push('\n');
}

pub(super) fn lines_at(depth: usize, lines: &[String]) -> String {
    let mut out = String::new();
    for text in lines {
        line(&mut out, depth, text);
    }
    out
}

fn refusal(unit: &str, reason: &str) -> Refusal {
    Refusal {
        site: Site {
            unit: unit.to_owned(),
            path: Vec::new(),
        },
        reason: reason.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ast::{Atom, Formula, Term};
    use kernel::env::Recorded;
    use kernel::sort::{Scope, Sorts};

    #[test]
    fn the_marker_a_step_writes_reads_back() {
        let written = marker(Path::new("tests/notes/logic/a.ledger"), 12, 3);
        let read = marker_at(&written, 7).expect("the marker reads back");
        assert_eq!(read.line, 7);
        assert_eq!(read.source, PathBuf::from("tests/notes/logic/a.ledger"));
        assert_eq!(read.source_line, 12);
        assert_eq!(read.step, 3);
    }

    #[test]
    fn an_unresolved_goal_sort_is_found() {
        let env = Env::default();
        let mut sorts = Sorts::default();
        let mut scope = Scope::default();
        let sort = sorts.fresh();
        scope.bind("x".to_owned(), sort);
        let formula = Formula::Atom(Atom::Eq(
            Term::Var("x".to_owned()),
            Term::Var("x".to_owned()),
        ));
        let normalized = env.normalize(&formula).expect("the formula normalizes");
        let mut recorded = Recorded::default();
        crate::translate::elaborate(&env, &mut sorts, &mut recorded, &normalized, &scope)
            .expect("x = x is well sorted");
        assert!(
            structure::unresolved(&normalized, &recorded, &mut sorts).is_some(),
            "x's sort was never fixed"
        );
    }
}
