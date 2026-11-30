//! `ledger check` of a crate root: every module the root's `mod` lines reach, each replayed with
//! the declarations its own `use` lines bind.

use std::path::{Path, PathBuf};

use ast::Decl;
use modules::Module;

use crate::output::{self, Audit, Backend};
use crate::structure::{self, Failure, Tree};

/// Whether a path is a crate root: `main.ledger` is the file a verb reads when it is given a
/// directory, so it is the file whose `mod` lines make the tree. Every other file is checked alone.
pub fn root(file: &Path) -> bool {
    file.file_name().is_some_and(|name| name == modules::ROOT)
}

/// Check every module the root reaches and print them in the tree's order; the return value says
/// whether anything was refused.
pub fn tree(root: &Path, quiet: bool, audit: Option<Audit>) -> Result<bool, Failure> {
    let (tree, replayed) = replay(root)?;
    let mut refused = false;
    for replayed in &replayed {
        refused |= output::print(
            &replayed.file,
            &replayed.reports,
            tree.declarations(&replayed.module),
            quiet,
            audit,
            Backend::Check,
        );
    }
    Ok(refused)
}

/// The audit lines of a tree `certify` accepted: the replay runs to fill the `backend:` field and
/// nothing else, so its verdict is printed per lemma and never returned as a refusal.
pub fn certified(root: &Path, level: Audit) -> Result<(), Failure> {
    let file = structure::root_file(root);
    if !self::root(&file) {
        let text = crate::read_text(&file).map_err(Failure::Unreadable)?;
        let declarations = crate::parse_text(&file, &text).map_err(Failure::Unreadable)?;
        let reports = kernel::check_file(&declarations, &file);
        output::print(
            &file.display().to_string(),
            &reports,
            &declarations,
            true,
            Some(level),
            Backend::Certify,
        );
        return Ok(());
    }
    let (tree, replayed) = replay(root)?;
    for replayed in &replayed {
        output::print(
            &replayed.file,
            &replayed.reports,
            tree.declarations(&replayed.module),
            true,
            Some(level),
            Backend::Certify,
        );
    }
    Ok(())
}

/// One module's file and its replay: the module the tree names, the path the audit prints, and the
/// reports the kernel wrote.
struct Replayed {
    module: Module,
    file: String,
    reports: Vec<kernel::Report>,
}

/// Every module's file and its replay, in the tree's order. One walk, so the audit a `check` prints
/// and the `backend:` field a `certify` prints read the same reports.
fn replay(root: &Path) -> Result<(Tree, Vec<Replayed>), Failure> {
    let tree = structure::tree(root)?;
    let directory = directory(root);
    let mut replayed = Vec::new();
    for (module, file) in tree.modules() {
        let imported = bindings(&tree, module)?;
        let reports = kernel::check_file_with(
            tree.declarations(module),
            Path::new(&display(directory.as_deref(), file)),
            &imported,
        );
        replayed.push(Replayed {
            module: module.clone(),
            file: display(directory.as_deref(), file),
            reports,
        });
    }
    Ok((tree, replayed))
}

/// The directory the root's file names are relative to, and `None` for a root named without one.
fn directory(root: &Path) -> Option<PathBuf> {
    structure::root_file(root)
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .map(Path::to_path_buf)
}

/// The path a module's file is named by on the command line: the root's directory, then the file.
fn display(directory: Option<&Path>, file: &str) -> String {
    match directory {
        Some(directory) => directory.join(file).display().to_string(),
        None => file.to_owned(),
    }
}

/// The declarations a module's `use` lines name, so the replay binds what the file asks for and
/// nothing else. The layout resolved each `use` to a module and a symbol, so a name whose file does
/// not declare it is a refusal about the tree.
fn bindings<'a>(tree: &'a Tree, module: &Module) -> Result<Vec<&'a Decl>, Failure> {
    let file = tree.path(module);
    let mut imported = Vec::new();
    for (_short, resolved) in tree.imports(module) {
        let symbol = resolved.symbol.as_str();
        let declaration = tree
            .declarations(&resolved.module)
            .iter()
            .find(|declaration| declaration.name() == Some(symbol))
            .ok_or_else(|| {
                Failure::Refused(vec![modules::Error::new(
                    file,
                    format!(
                        "`use` names {symbol}, and {} declares no such name",
                        resolved.module
                    ),
                )])
            })?;
        imported.push(declaration);
    }
    Ok(imported)
}
