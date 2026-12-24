//! `ledger structure`: the module tree of a crate root, as the files under it lay it out.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use ast::{Decl, Path as UsePath};
use modules::Module;

/// Why `structure` could not print a tree: a refusal about the tree, or a file it could not read.
pub enum Failure {
    Refused(Vec<modules::Error>),
    Unreadable(String),
}

/// One file the tree read: the text it holds and the declarations parsed from it.
struct Read {
    text: String,
    declarations: Vec<Decl>,
}

/// A crate root read: every file under it, parsed, and the modules they lay out.
pub struct Tree {
    pub layout: modules::Layout,
    files: BTreeMap<String, Read>,
}

impl Tree {
    /// The file a module lives in, as the tree read it. A module the layout built is a file the
    /// walk handed in, so the two tables cannot disagree about one.
    fn read(&self, module: &Module) -> &Read {
        let file = self
            .layout
            .file_of(module)
            .expect("a module of the tree names a file");
        self.files
            .get(file)
            .expect("the walk handed in the file its module names")
    }

    /// The declarations of the file a module lives in.
    pub fn declarations(&self, module: &Module) -> &[Decl] {
        &self.read(module).declarations
    }

    /// Every module and the file that holds it, the root first.
    pub fn modules(&self) -> impl Iterator<Item = (&Module, &str)> {
        self.layout.modules()
    }

    /// The file a module lives in, as the tree read it, relative to the root's directory.
    pub fn path(&self, module: &Module) -> &str {
        self.layout
            .file_of(module)
            .expect("a module of the tree names a file")
    }

    /// What the module of a file `use`s, by short name, resolved by the layout.
    pub fn imports(&self, module: &Module) -> impl Iterator<Item = (&String, &modules::Resolved)> {
        self.layout.imports(self.path(module))
    }

    /// The text of the file a module lives in, as the tree read it, so a verb that needs a line's
    /// number reads the text the declarations came from rather than the file a second time.
    pub fn text(&self, module: &Module) -> &str {
        &self.read(module).text
    }
}

/// The root a verb reads: a directory is the `main.ledger` it holds, and a file is itself, so
/// `verify` and `report` do not each decide which file is the root.
pub fn root_file(root: &Path) -> PathBuf {
    if root.is_dir() {
        root.join(modules::ROOT)
    } else {
        root.to_path_buf()
    }
}

/// The tree `root` names, by the one walk: `structure` prints it and `report` counts it, so a file
/// either verb reaches is the same file.
pub fn tree(root: &Path) -> Result<Tree, Failure> {
    let root = &root_file(root);
    // A root named without a directory is read beside itself, which is what an empty parent means.
    let directory = root
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = root
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| Failure::Unreadable(format!("{}: not a file name", root.display())))?;
    let mut sources = Vec::new();
    let mut files = BTreeMap::new();
    let mut found = Vec::new();
    walk(directory, &mut found).map_err(Failure::Unreadable)?;
    for file in found {
        let text = std::fs::read_to_string(&file)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", file.display())))?;
        let declarations = parse::parse_file(&text).map_err(|error| {
            Failure::Unreadable(format!("{}: {}", file.display(), error.message))
        })?;
        let path = file
            .strip_prefix(directory)
            .unwrap_or(&file)
            .to_string_lossy()
            .trim_start_matches('/')
            .to_owned();
        sources.push(source(path.clone(), &declarations));
        files.insert(path, Read { text, declarations });
    }
    let layout = modules::Layout::build(name, sources).map_err(Failure::Refused)?;
    let mut tree = Tree { layout, files };
    tree.qualify()?;
    Ok(tree)
}

impl Tree {
    /// Resolve every qualified sort name the tree writes, each file against the modules this tree lays
    /// out: a sort whose name is also a keyword (`Seq`) is written `data::seq::Seq` where it is used,
    /// and the kernel and the emission both read the name the declaration took.
    fn qualify(&mut self) -> Result<(), Failure> {
        let mut by_file: BTreeMap<String, modules::Module> = BTreeMap::new();
        for (module, path) in self.layout.modules() {
            by_file.insert(path.to_owned(), module.clone());
        }
        let mut declarations = Vec::new();
        for (path, read) in self.files.iter_mut() {
            if let Some(module) = by_file.get(path) {
                declarations.push((module.clone(), &mut read.declarations));
            }
        }
        parse::qualify::resolve(&mut declarations, &self.layout)
            .map_err(|reason| Failure::Refused(vec![modules::Error::new("a sort", reason)]))
    }
}

/// The tree of modules, one line per module, with what it imports under it.
pub fn run(root: &Path) -> Result<String, Failure> {
    let tree = tree(root)?;
    let mut text = String::new();
    for (module, file) in tree.layout.modules() {
        text.push_str(&format!("{module} = {file}\n"));
        for (short, resolved) in tree.layout.imports(file) {
            text.push_str(&format!(
                "  {short} = {}::{symbol}\n",
                resolved.module,
                symbol = resolved.symbol
            ));
        }
    }
    Ok(text)
}

fn source(path: String, declarations: &[Decl]) -> modules::Source {
    let mut provides = Vec::new();
    let mut declares = Vec::new();
    let mut uses = Vec::new();
    for declaration in declarations {
        if let Some(name) = declaration.name() {
            provides.push(name.to_owned());
        }
        match declaration {
            Decl::Module(module) => declares.push(module.clone()),
            Decl::Use(path) => uses.push(named(path)),
            Decl::Def(_)
            | Decl::Lemma(_)
            | Decl::Symbol(_)
            | Decl::Predicate(_)
            | Decl::Opaque(_)
            | Decl::Carrier(_)
            | Decl::Alias(_)
            | Decl::Data(_)
            | Decl::Function(_)
            | Decl::Relation(_)
            | Decl::Quotient(_) => {}
        }
    }
    modules::Source {
        path,
        provides,
        declares,
        uses,
    }
}

fn named(path: &UsePath) -> modules::Named {
    modules::Named {
        start: match path.start {
            ast::Start::Crate => modules::Start::Crate,
            ast::Start::This => modules::Start::This,
            ast::Start::Up(times) => modules::Start::Up(times),
        },
        segments: path.segments.clone(),
    }
}

/// Every `.ledger` file below `directory`. A directory that cannot be read is an error, not a
/// shorter tree: a file behind it would otherwise be a file no `mod` reaches and no check sees.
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
    Ok(())
}

#[cfg(test)]
mod tests {
    /// An entry that is not a directory stands in for any directory the walk cannot open, so the
    /// test reads the same on every host and needs no permission to fail.
    #[test]
    fn a_directory_the_walk_cannot_read_is_an_error() {
        let file = std::env::temp_dir().join(format!("ledger-walk-{}", std::process::id()));
        std::fs::write(&file, "").expect("a scratch file");
        let mut found = Vec::new();
        let error = super::walk(&file, &mut found).expect_err("a file is not a directory");
        assert!(error.contains(&file.display().to_string()), "{error}");
        assert!(found.is_empty());
        std::fs::remove_file(&file).expect("the scratch file is gone");
    }
}
