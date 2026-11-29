//! `ledger structure`: the module tree of a crate root, as the files under it lay it out.

use std::path::{Path, PathBuf};

use ast::{Decl, Path as UsePath};

/// Why `structure` could not print a tree: a refusal about the tree, or a file it could not read.
pub enum Failure {
    Refused(Vec<modules::Error>),
    Unreadable(String),
}

/// The tree of modules, one line per module, with what it imports under it.
pub fn run(root: &Path) -> Result<String, Failure> {
    let directory = root.parent().unwrap_or(Path::new(""));
    let name = root
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| Failure::Unreadable(format!("{}: not a file name", root.display())))?;
    let mut sources = Vec::new();
    let mut files = Vec::new();
    walk(directory, &mut files);
    for file in files {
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
        sources.push(source(path, &declarations));
    }
    let layout = modules::Layout::build(name, sources).map_err(Failure::Refused)?;
    let mut text = String::new();
    for (module, file) in layout.modules() {
        text.push_str(&format!("{module} = {file}\n"));
        for (short, resolved) in layout.imports(file) {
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
        match declaration {
            Decl::Def(def) => provides.push(def.name.clone()),
            Decl::Lemma(lemma) => provides.push(lemma.name.clone()),
            Decl::Symbol(symbol) => provides.push(symbol.name.clone()),
            Decl::Predicate(predicate) => provides.push(predicate.name.clone()),
            Decl::Module(name) => declares.push(name.clone()),
            Decl::Use(path) => uses.push(named(path)),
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

fn walk(directory: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, found);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            found.push(path);
        }
    }
}
