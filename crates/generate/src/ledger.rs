//! The ledger side: the text one module's file holds, the `mod` wiring that reaches every file from
//! one root, and the pair of declarations that attributes one Lean declaration -- a `predicate`
//! standing in for its statement and an `import` citing it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use kernel::under_assumptions;
use modules::{ROOT, WIRING};

use ast::{Atom, Bind, Formula, SortName, Term};

use crate::lean::{self, Module, Unread};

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

/// Why one declaration is not in the file its module emitted: its Lean name is not one a ledger
/// file can write, another declaration already took the name, or its binders could not be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason {
    Unnamable,
    Collision { name: String },
    Unreadable { detail: String },
}

impl Reason {
    /// The category the closing line counts.
    pub fn category(&self) -> &'static str {
        match self {
            Reason::Unnamable => "not a ledger name",
            Reason::Collision { .. } => "already declared",
            Reason::Unreadable { .. } => "unreadable signature",
        }
    }

    /// The whole phrase one skip prints, which for a collision names the name it lost to.
    pub fn detail(&self) -> String {
        match self {
            Reason::Unnamable => self.category().to_owned(),
            Reason::Collision { name } => format!("maps to {name}, already declared here"),
            Reason::Unreadable { detail } => format!("{}: {detail}", self.category()),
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
    /// Every `mod` line written: one per file and directory the tree reaches, plus the root's own.
    pub modules: usize,
    pub files: usize,
    pub declarations: usize,
    pub parameters: usize,
    pub hypotheses: usize,
    pub skipped: Vec<Skip>,
}

impl Report {
    /// The line a run ends with: the counts it wrote, and every category of declaration it left
    /// out, so a tree of thousands of declarations cannot be read as complete when it is not.
    pub fn summary(&self) -> String {
        let mut line = format!(
            "{} mod units, {} files, {} declarations, all attributed, {} skipped",
            self.modules,
            self.files,
            self.declarations,
            self.skipped.len()
        );
        if !self.skipped.is_empty() {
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
        }
        if self.hypotheses > 0 {
            let noun = if self.hypotheses == 1 {
                "hypothesis binder"
            } else {
                "hypothesis binders"
            };
            line.push_str(&format!("; {} {noun} dropped", self.hypotheses));
        }
        line
    }
}

/// The suffix an import carries, so a file names both halves of one attribution without repeating a
/// name: `X` states the stand-in and `X_attributed` cites the Lean declaration.
const ATTRIBUTED: &str = "_attributed";

/// The directory under `<out>` that names the system the tree comes from: every file, and the `mod`
/// that reaches it, sits below it, so `<out>/main.ledger` reaches the whole development. It is also
/// the token every `source:` carries, which is what `ledger verify` reads back.
pub const SYSTEM: &str = "lean";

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

/// Emit one file per Lean module under `<out>/lean` and the `mod` wiring from `<out>/main.ledger`.
/// `out` is refused before the Lean tree is read; every file is parsed and checked before any is
/// written, so a refused file writes nothing; whether that tree is one tree is the caller's check.
pub fn emit(root: &Path, out: &Path) -> Result<Report, Failure> {
    if !under_assumptions(out) {
        return Err(Failure::Misplaced(format!(
            "{}: `--out` must sit under a directory named `assumptions` or `std/mathlib`, since a \
             predicate and an import may be declared only in a file there",
            out.display()
        )));
    }
    let modules = lean::tree(root).map_err(Failure::Unreadable)?;
    let plan = Plan::build(&modules)?;
    let mut report = Report {
        modules: 1,
        files: 0,
        declarations: 0,
        parameters: 0,
        hypotheses: 0,
        skipped: Vec::new(),
    };
    let mut planned: Vec<(PathBuf, String)> = Vec::with_capacity(modules.len());
    for (directory, names) in plan.wiring() {
        let path = out.join(SYSTEM).join(&directory).join(WIRING);
        let text = mod_file(&directory, &names);
        check(&path, &text)?;
        planned.push((path, text));
        report.modules += names.len();
    }
    for module in &modules {
        let file = file_of(module)?;
        let path = out.join(SYSTEM).join(plan.path(module));
        check(&path, &file.text)?;
        planned.push((path, file.text));
        report.files += 1;
        report.declarations += file.declarations;
        report.parameters += file.parameters;
        report.hypotheses += file.hypotheses;
        report.skipped.extend(file.skipped);
    }
    let root_path = out.join(ROOT);
    let root_text = root_file();
    check(&root_path, &root_text)?;
    planned.push((root_path, root_text));
    for (path, text) in &planned {
        write(path, text)?;
    }
    Ok(report)
}

/// The ledger name of every file and directory below the Lean root: two entries in a directory
/// cannot share one, so the file beside a directory of its own name takes a trailing `_`.
struct Plan {
    /// every directory below the root, keyed by its Lean path
    directories: BTreeMap<String, Vec<Entry>>,
}

struct Entry {
    component: String,
    is_dir: bool,
    name: String,
}

impl Plan {
    fn build(modules: &[Module]) -> Result<Plan, Failure> {
        let mut found: BTreeMap<String, BTreeSet<(bool, String)>> = BTreeMap::new();
        // The root holds the `mod` that reaches the tree, so it holds a wiring file of its own even
        // when no module is below it: `main.ledger` declares `mod lean;`, and the file that `mod`
        // names is the one this writes.
        found.insert(String::new(), BTreeSet::new());
        for module in modules {
            let mut directory = String::new();
            let last = module.components.len() - 1;
            for (at, component) in module.components.iter().enumerate() {
                found
                    .entry(directory.clone())
                    .or_default()
                    .insert((at < last, component.clone()));
                directory = join(&directory, component);
            }
        }
        let mut directories = BTreeMap::new();
        for (directory, entries) in found {
            directories.insert(directory.clone(), names(&directory, entries)?);
        }
        Ok(Plan { directories })
    }

    /// The ledger name of one entry of `directory`.
    fn name(&self, directory: &str, component: &str, is_dir: bool) -> &str {
        let entries = self
            .directories
            .get(directory)
            .unwrap_or_else(|| panic!("`{directory}` is a directory of the tree"));
        entries
            .iter()
            .find(|entry| entry.component == component && entry.is_dir == is_dir)
            .unwrap_or_else(|| panic!("`{component}` is an entry of `{directory}`"))
            .name
            .as_str()
    }

    /// The path one module's file is written at, under the names its directory gave it. The `.lean`
    /// is replaced, not the last extension: a module `Main.v2` and a module `Main` are two files.
    fn path(&self, module: &Module) -> PathBuf {
        let mut path = PathBuf::new();
        let mut directory = String::new();
        let last = module.components.len() - 1;
        for (at, component) in module.components.iter().enumerate() {
            let name = self.name(&directory, component, at < last);
            if at < last {
                path.push(name);
            } else {
                path.push(file_of_component(name));
            }
            directory = join(&directory, component);
        }
        path
    }

    /// The ledger path of the directory whose Lean path is `directory`.
    fn directory_path(&self, directory: &str) -> String {
        let mut path = String::new();
        let mut below = String::new();
        for component in directory.split('/').filter(|part| !part.is_empty()) {
            path = join(&path, self.name(&below, component, true));
            below = join(&below, component);
        }
        path
    }

    /// Every directory below `<out>/lean`, against the names of the files and directories below it.
    fn wiring(&self) -> BTreeMap<String, Vec<String>> {
        self.directories
            .keys()
            .map(|directory| {
                let entries = self
                    .directories
                    .get(directory)
                    .expect("a directory the map holds");
                (
                    self.directory_path(directory),
                    entries.iter().map(|entry| entry.name.clone()).collect(),
                )
            })
            .collect()
    }
}

/// One directory's entries named: a directory first, so it keeps the name it shares with a file
/// beside it, and a name another entry holds takes a trailing `_`, so the tree is written whatever
/// two Lean components are called.
fn names(directory: &str, found: BTreeSet<(bool, String)>) -> Result<Vec<Entry>, Failure> {
    let mut entries: Vec<(bool, String)> = found.into_iter().collect();
    entries.sort_by_key(|(is_dir, component)| (!is_dir, component.clone()));
    let mut taken: BTreeSet<String> = BTreeSet::new();
    let mut named = Vec::with_capacity(entries.len());
    for (is_dir, component) in entries {
        let mut name = mod_name(&component).ok_or_else(|| {
            Failure::Refused(format!(
                "{}: `{component}` cannot be a `mod` name, so no `mod` line could reach it",
                system_path(directory)
            ))
        })?;
        while !taken.insert(name.clone()) {
            name.push('_');
        }
        named.push(Entry {
            component,
            is_dir,
            name,
        });
    }
    named.sort_by(|one, two| one.name.cmp(&two.name));
    Ok(named)
}

/// Two parts of a path, one separator, and no separator when the first is empty.
fn join(directory: &str, name: &str) -> String {
    if directory.is_empty() {
        name.to_owned()
    } else {
        format!("{directory}/{name}")
    }
}

/// The file one module component is written as, which is what a `mod` line names and what the
/// wiring file collides with.
fn file_of_component(name: &str) -> String {
    format!("{name}.ledger")
}

/// The name one module component is written under, or `None` when no ledger name can carry it. A
/// ledger keyword cannot be an identifier, and `mod` is a directory's wiring file, so each takes a
/// trailing `_`; the `source:` citation keeps the Lean path, which is what a reader looks up.
fn mod_name(component: &str) -> Option<String> {
    let name = if parse::lexeme::KEYWORDS.contains(&component)
        || file_of_component(component).eq_ignore_ascii_case(WIRING)
    {
        format!("{component}_")
    } else {
        component.to_owned()
    };
    is_name(&name).then_some(name)
}

/// Whether a path component is one a `mod` line can name, and so one a file below it is reached by.
fn is_name(component: &str) -> bool {
    let mut rest = component;
    parse::lexeme::ident(&mut rest).is_ok() && rest.is_empty()
}

/// One `mod.ledger`: what the directory below it declares, one line each.
fn mod_file(directory: &str, names: &[String]) -> String {
    let mut text = format!(
        "# The modules of {}: one `mod` per file and directory below it.\n",
        system_path(directory)
    );
    for name in names {
        text.push_str(&format!("mod {name};\n"));
    }
    text
}

/// The crate root: the one file a reader opens, and the one `mod` that reaches the development.
fn root_file() -> String {
    format!(
        "# The generated crate root: `{SYSTEM}/` is the system the declarations come from.\n\
         mod {SYSTEM};\n"
    )
}

/// The file one module emits, the declarations it attributes, the ones it left out, and the
/// parameter and hypothesis counts its header reports.
struct Emitted {
    text: String,
    declarations: usize,
    parameters: usize,
    hypotheses: usize,
    skipped: Vec<Skip>,
}

fn file_of(module: &Module) -> Result<Emitted, Failure> {
    let path = module.path();
    let mut used: Vec<String> = Vec::new();
    let mut skipped = Vec::new();
    let mut body = String::new();
    let mut parameters = 0;
    let mut hypotheses = 0;
    for declaration in &module.declarations {
        let Some(name) = mapped(&declaration.name) else {
            skipped.push(Skip {
                module: path.clone(),
                declaration: declaration.name.clone(),
                reason: Reason::Unnamable,
            });
            continue;
        };
        let binders = match &declaration.binders {
            Ok(binders) => binders,
            Err(unread) => {
                skipped.push(Skip {
                    module: path.clone(),
                    declaration: declaration.name.clone(),
                    reason: reason_of(unread),
                });
                continue;
            }
        };
        let cited = format!("{name}{ATTRIBUTED}");
        if used.contains(&name) || used.contains(&cited) {
            skipped.push(Skip {
                module: path.clone(),
                declaration: declaration.name.clone(),
                reason: Reason::Collision { name },
            });
            continue;
        }
        used.push(name.clone());
        used.push(cited.clone());
        parameters += binders.sorts.len();
        hypotheses += binders.dropped;
        body.push_str(&format!(
            "{}\nlemma {cited}:\n  prove: {}\n  source: {SYSTEM}:{path}.{}\n\n",
            predicate(&name, &binders.sorts),
            closure(&name, &binders.sorts),
            declaration.name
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
    let header = header(module, declarations, skipped.len(), parameters, hypotheses);
    Ok(Emitted {
        text: format!("{header}\n{printed}"),
        declarations,
        parameters,
        hypotheses,
        skipped,
    })
}

fn reason_of(unread: &Unread) -> Reason {
    Reason::Unreadable {
        detail: unread.detail.clone(),
    }
}

/// `predicate Name : Int -> Rat`, or `predicate Name` when no binder is a ledger sort: the
/// declaration's own printer is what spells it.
fn predicate(name: &str, sorts: &[SortName]) -> String {
    ast::Predicate {
        name: name.to_owned(),
        arguments: sorts.to_vec(),
        from: None,
    }
    .to_string()
}

/// The ledger set term whose elements have this sort, as `all x in …` writes its domain: the term
/// printer is what spells it.
fn set(sort: SortName) -> Term {
    match sort {
        SortName::Int => Term::Ints,
        SortName::Rat => Term::Rats,
        SortName::Real => Term::Reals,
        SortName::Complex => Term::Complexes,
        SortName::Any => Term::Any,
        SortName::Opaque(name) => Term::Opaque(name),
    }
}

/// The universal closure of the stand-in over its parameter sets: `all x0 in Z: all x1 in Rat:
/// Name(x0, x1)`, and `Name` when the predicate is nullary. The formula's own printer spells it.
fn closure(name: &str, sorts: &[SortName]) -> String {
    let arguments: Vec<Term> = (0..sorts.len())
        .map(|at| Term::Var(format!("x{at}")))
        .collect();
    let mut formula = Formula::Atom(Atom::Call(name.to_owned(), arguments));
    for (at, sort) in sorts.iter().enumerate().rev() {
        formula = Formula::All(Bind {
            var: format!("x{at}"),
            set: set(sort.clone()),
            body: formula.boxed(),
        });
    }
    formula.to_string()
}

/// The file header: what the module is, the counts, the naming rule, and the claim the file does and
/// does not make.
fn header(
    module: &Module,
    declarations: usize,
    skipped: usize,
    parameters: usize,
    hypotheses: usize,
) -> String {
    let counts = if skipped == 0 {
        format!("{declarations} declarations, all attributed")
    } else {
        format!("{declarations} declarations, all attributed, {skipped} skipped")
    };
    format!(
        "# Lean module {}, {counts}, {parameters} parameters, {hypotheses} hypotheses dropped.\n\
         # A Lean name is written here with `_` for its `.`, since a ledger name takes no dot.\n\
         # A predicate stands in for the Lean statement and is not a transcription.\n\
         # Its `prove:` is the universal closure of that stand-in over the parameter sorts, a claim\n\
         # about the sorts and not the Lean statement; `source:` cites the declaration.\n\
         # A ∀-style binder after the top-level `:` is not part of the extracted arity and is not\n\
         # emitted.\n",
        module.path()
    )
}

/// A directory below `<out>/lean`, as a reader of the tree names it.
fn system_path(directory: &str) -> String {
    if directory.is_empty() {
        SYSTEM.to_owned()
    } else {
        format!("{SYSTEM}/{directory}")
    }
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
