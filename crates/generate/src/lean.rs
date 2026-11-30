//! The Lean side read as line shapes: a module is a path below the tree root, and a declaration is a
//! line at column 0 that says `theorem` or `lemma` and then a name. No Lean is parsed.

use std::path::{Path, PathBuf};

/// One Lean module: the components of its path below the root, and its declaration names in the
/// order the file writes them.
pub struct Module {
    pub components: Vec<String>,
    pub declarations: Vec<String>,
}

impl Module {
    /// The module path as Lean writes it, dots between the components.
    pub fn path(&self) -> String {
        self.components.join(".")
    }
}

/// Every `.lean` file under `root`, in path order, so one tree in gives one tree out.
pub fn tree(root: &Path) -> Result<Vec<Module>, String> {
    let mut files = Vec::new();
    walk(root, &mut files)?;
    files.sort();
    let mut modules = Vec::new();
    for file in &files {
        let relative = file
            .strip_prefix(root)
            .map_err(|error| format!("{}: {error}", file.display()))?;
        let mut components: Vec<String> = relative
            .components()
            .map(|component| component.as_os_str().to_string_lossy().into_owned())
            .collect();
        let stem = components
            .last_mut()
            .ok_or_else(|| format!("{}: no file name", file.display()))?;
        stem.truncate(stem.len() - ".lean".len());
        let text = std::fs::read_to_string(file)
            .map_err(|error| format!("{}: {error}", file.display()))?;
        modules.push(Module {
            components,
            declarations: declarations(&text),
        });
    }
    Ok(modules)
}

/// Every declaration name the text holds, in file order.
pub(crate) fn declarations(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(declared)
        .map(str::to_owned)
        .collect()
}

/// The name a declaration line states, if the line is one: `theorem` or `lemma` at column 0, then
/// whitespace, then a name that ends where Lean ends it.
fn declared(line: &str) -> Option<&str> {
    let rest = line
        .strip_prefix("theorem")
        .or_else(|| line.strip_prefix("lemma"))?;
    if !rest.starts_with(char::is_whitespace) && !rest.is_empty() {
        return None;
    }
    let name = rest.trim_start();
    let end = name
        .find(|c: char| c.is_whitespace() || matches!(c, ':' | '(' | '[' | '{'))
        .unwrap_or(name.len());
    Some(&name[..end])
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
            .is_some_and(|extension| extension == "lean")
        {
            found.push(path);
        }
    }
    Ok(())
}
