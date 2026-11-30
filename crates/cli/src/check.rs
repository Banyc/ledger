//! `ledger check` of a crate root: every module the root's `mod` lines reach, each replayed with
//! the declarations its own `use` lines bind.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use ast::Decl;
use modules::Module;

use crate::output::{self, Audit};
use crate::structure::{self, Failure, Tree};

/// Whether a path is a crate root: `main.ledger` is the file a verb reads when it is given a
/// directory, so it is the file whose `mod` lines make the tree. Every other file is checked alone.
pub fn root(file: &Path) -> bool {
    file.file_name().is_some_and(|name| name == modules::ROOT)
}

/// Check every module the root reaches and print them in the tree's order; the return value says
/// whether anything was refused.
pub fn tree(root: &Path, quiet: bool, audit: Option<Audit>) -> Result<bool, Failure> {
    let tree = structure::tree(root)?;
    let directory = directory(root);
    let mut reports: BTreeMap<String, Vec<kernel::Report>> = BTreeMap::new();
    for (module, file) in tree.modules() {
        let imported = bindings(&tree, module)?;
        let checked = kernel::check_file_with(
            tree.declarations(module),
            Path::new(&display(directory.as_deref(), file)),
            &imported,
        );
        reports.insert(file.to_owned(), checked);
    }
    let mut refused = false;
    for (module, file) in tree.modules() {
        refused |= output::print(
            &display(directory.as_deref(), file),
            &reports[file],
            tree.declarations(module),
            quiet,
            audit,
        );
    }
    Ok(refused)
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
            .find(|declaration| structure::name(declaration) == Some(symbol))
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
