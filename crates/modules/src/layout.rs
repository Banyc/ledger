//! The tree: which file is which module, and what each `use` names.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::error::Error;
use crate::path::{Module, Named, Start};

/// The file a directory names as its crate root: the file whose `mod` lines are the tree's wiring.
pub const ROOT: &str = "main.ledger";

/// The file a directory module is written in: `mod` naming a directory stands in
/// `dir/name/mod.ledger`, beside `dir/name.ledger`, so the file and the `mod` that would be named
/// after it are one name, and no module may be called `mod`.
pub const WIRING: &str = "mod.ledger";

/// A file that belongs to the crate, and what it says about the rest.
#[derive(Clone, Debug)]
pub struct Source {
    pub path: String,
    pub provides: Vec<String>,
    pub declares: Vec<String>,
    pub uses: Vec<Named>,
}

/// A resolved `use`: the module the symbol comes from, and the symbol itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolved {
    pub module: Module,
    pub symbol: String,
}

/// The module tree of a crate, built from the files it holds.
#[derive(Debug)]
pub struct Layout {
    modules: Vec<(Module, String)>,
    provides: BTreeMap<Module, BTreeSet<String>>,
    imports: BTreeMap<String, BTreeMap<String, Resolved>>,
}

impl Layout {
    /// Build the tree from the root file and every file the caller holds. A `mod` name finds
    /// `dir/name.ledger` or `dir/name/mod.ledger`, `dir` being the declaring file's directory for the
    /// root and for a directory module, and the file's stem otherwise.
    pub fn build(root: &str, sources: Vec<Source>) -> Result<Layout, Vec<Error>> {
        let by_path: BTreeMap<&str, &Source> = sources
            .iter()
            .map(|source| (source.path.as_str(), source))
            .collect();
        let mut errors = Vec::new();
        let mut modules = Vec::new();
        let mut provides = BTreeMap::new();
        let mut visited: BTreeSet<&str> = BTreeSet::new();
        if !by_path.contains_key(root) {
            return Err(vec![Error::new(
                root,
                "the crate root is not one of the files".to_owned(),
            )]);
        }
        let mut pending = VecDeque::from([(Module::root(), root.to_owned())]);
        while let Some((module, path)) = pending.pop_front() {
            let Some(source) = by_path.get(path.as_str()) else {
                continue;
            };
            if !visited.insert(source.path.as_str()) {
                errors.push(Error::new(&path, format!("{module} is declared twice")));
                continue;
            }
            modules.push((module.clone(), source.path.clone()));
            provides.insert(module.clone(), source.provides.iter().cloned().collect());
            for name in &source.declares {
                let directory = directory_of(&path, module.is_root());
                let plain = join(&directory, &format!("{name}.ledger"));
                let nested = join(&directory, &format!("{name}/{WIRING}"));
                let child = match (
                    by_path.contains_key(plain.as_str()),
                    by_path.contains_key(nested.as_str()),
                ) {
                    (true, true) => {
                        errors.push(Error::new(
                            &path,
                            format!("`mod {name};` finds both {plain} and {nested}"),
                        ));
                        continue;
                    }
                    (true, false) => plain,
                    (false, true) => nested,
                    (false, false) => {
                        errors.push(Error::new(
                            &path,
                            format!("`mod {name};` finds neither {plain} nor {nested}"),
                        ));
                        continue;
                    }
                };
                pending.push_back((module.child(name), child));
            }
        }
        for source in &sources {
            if !visited.contains(source.path.as_str()) {
                errors.push(Error::new(
                    &source.path,
                    "no `mod` reaches this file".to_owned(),
                ));
            }
        }
        let mut layout = Layout {
            modules,
            provides,
            imports: BTreeMap::new(),
        };
        let mut imports = BTreeMap::new();
        for (module, path) in &layout.modules {
            let Some(source) = by_path.get(path.as_str()) else {
                continue;
            };
            let mut bound: BTreeMap<String, Resolved> = BTreeMap::new();
            let mut local: BTreeSet<String> =
                layout.provides.get(module).cloned().unwrap_or_default();
            local.extend(source.declares.iter().cloned());
            for use_path in &source.uses {
                match layout.resolve(module, use_path) {
                    Ok(resolved) => {
                        let short = resolved.symbol.clone();
                        if local.contains(&short) {
                            errors.push(Error::new(
                                path,
                                format!("{short} is already a name here, so `use {use_path};` is a second one"),
                            ));
                            continue;
                        }
                        if let Some(held) = bound.get(&short)
                            && *held != resolved
                        {
                            errors.push(Error::new(
                                path,
                                format!("`use {use_path};` and an earlier use both bind {short}"),
                            ));
                            continue;
                        }
                        bound.insert(short, resolved);
                    }
                    Err(reason) => errors.push(Error::new(path, reason)),
                }
            }
            imports.insert(path.clone(), bound);
        }
        layout.imports = imports;
        if errors.is_empty() {
            Ok(layout)
        } else {
            Err(errors)
        }
    }

    /// Every module and the file that holds it, the root first.
    pub fn modules(&self) -> impl Iterator<Item = (&Module, &str)> {
        self.modules
            .iter()
            .map(|(module, path)| (module, path.as_str()))
    }

    /// The file a module lives in.
    pub fn file_of(&self, module: &Module) -> Option<&str> {
        self.modules
            .iter()
            .find(|(known, _)| known == module)
            .map(|(_, path)| path.as_str())
    }

    /// What a `use` path names, from the module that carries it.
    pub fn resolve(&self, from: &Module, path: &Named) -> Result<Resolved, String> {
        let Some(symbol) = path.symbol() else {
            return Err(format!("`{path}` names no symbol"));
        };
        let mut module = match path.start {
            Start::Crate => Module::root(),
            Start::This | Start::Up(0) => from.clone(),
            Start::Up(times) => {
                let mut current = from.clone();
                for _ in 0..times {
                    let Some(parent) = current.parent() else {
                        return Err(format!("`{path}` walks above the crate root"));
                    };
                    current = parent;
                }
                current
            }
        };
        for segment in &path.segments[..path.segments.len() - 1] {
            module = module.child(segment);
        }
        self.symbol_in(&module, symbol, path)
    }

    fn symbol_in(&self, module: &Module, symbol: &str, path: &Named) -> Result<Resolved, String> {
        let Some(provided) = self.provides.get(module) else {
            return Err(format!("`{path}` names {module}, which no file is"));
        };
        if !provided.contains(symbol) {
            return Err(format!(
                "{module} declares no {symbol}, so `{path}` names nothing"
            ));
        }
        Ok(Resolved {
            module: module.clone(),
            symbol: symbol.to_owned(),
        })
    }

    /// What the module of a file imports, by short name.
    pub fn imports(&self, path: &str) -> impl Iterator<Item = (&String, &Resolved)> {
        self.imports
            .get(path)
            .into_iter()
            .flat_map(|bound| bound.iter())
    }
}

/// The directory a `mod` name in this file is looked up in.
fn directory_of(path: &str, is_root: bool) -> String {
    if is_root {
        return parent(path);
    }
    match path.strip_suffix(WIRING) {
        Some(directory) => directory.trim_end_matches('/').to_owned(),
        None => path.strip_suffix(".ledger").unwrap_or(path).to_owned(),
    }
}

fn parent(path: &str) -> String {
    match path.rfind('/') {
        Some(at) => path[..at].to_owned(),
        None => String::new(),
    }
}

fn join(directory: &str, name: &str) -> String {
    if directory.is_empty() {
        name.to_owned()
    } else {
        format!("{directory}/{name}")
    }
}
