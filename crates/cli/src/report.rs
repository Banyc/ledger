//! `ledger report`: how much of a tree is proved here and how much is attributed to a system.

use std::collections::BTreeMap;
use std::path::Path;

use ast::{Decl, LemmaBody};
use modules::Module;

use crate::output;
use crate::structure::{self, Failure};

/// What a file, or a module's subtree, proves and attributes. Attribution is counted per system,
/// because an import is worth exactly the system its `source:` names.
#[derive(Clone, Default)]
struct Totals {
    proved: usize,
    systems: BTreeMap<String, usize>,
}

impl Totals {
    fn attributed(&self) -> usize {
        self.systems.values().sum()
    }

    fn add(&mut self, other: &Totals) {
        self.proved += other.proved;
        for (system, count) in &other.systems {
            *self.systems.entry(system.clone()).or_default() += count;
        }
    }

    /// `0 proved, 0 attributed` is a line: the zero is the report's point, so it is never omitted.
    fn line(&self) -> String {
        let mut line = format!("{} proved, {} attributed", self.proved, self.attributed());
        if !self.systems.is_empty() {
            let groups: Vec<String> = self
                .systems
                .iter()
                .map(|(system, count)| format!("{system} {count}"))
                .collect();
            line.push_str(&format!(" ({})", groups.join(", ")));
        }
        line
    }
}

/// A file's totals from its declarations: the lemmas with a `proof:` block are proved here, and
/// `rests_on` names the imports it reaches, so the report and `check --audit` share one walk. `data`
/// counts as its expansion, the splice `check` reads, so one authority counts both views of it.
fn totals(declarations: &[Decl]) -> Totals {
    let expanded = kernel::schedule::build(declarations).declarations;
    let lemmas = output::lemmas(&expanded);
    let proved = lemmas
        .values()
        .filter(|lemma| matches!(lemma.body, LemmaBody::Proof(_) | LemmaBody::Both { .. }))
        .count();
    let mut systems: BTreeMap<String, std::collections::BTreeSet<String>> = BTreeMap::new();
    for lemma in lemmas.values() {
        for (system, names) in output::rests_on(lemma, &lemmas).systems {
            systems.entry(system).or_default().extend(names);
        }
    }
    Totals {
        proved,
        systems: systems
            .into_iter()
            .map(|(system, names)| (system, names.len()))
            .collect(),
    }
}

/// One line per file, then one per module over its subtree, then the tree total. A module's subtree
/// is its own totals added to each ancestor's, so a tree of thousands of modules costs one walk up
/// per module rather than one walk over every module per module.
pub fn run(root: &Path) -> Result<String, Failure> {
    let tree = structure::tree(root)?;
    let mut text = String::new();
    let mut by_module: BTreeMap<Module, Totals> = BTreeMap::new();
    let mut subtree: BTreeMap<Module, Totals> = BTreeMap::new();
    let mut whole = Totals::default();
    for (module, file) in tree.layout.modules() {
        let totals = totals(tree.declarations(module));
        text.push_str(&format!("{file}: {}\n", totals.line()));
        whole.add(&totals);
        subtree.insert(module.clone(), totals.clone());
        by_module.insert(module.clone(), totals);
    }
    for (module, totals) in &by_module {
        let mut parent = module.parent();
        while let Some(current) = parent {
            if let Some(above) = subtree.get_mut(&current) {
                above.add(totals);
            }
            parent = current.parent();
        }
    }
    for (module, totals) in &subtree {
        if module.is_root() {
            continue;
        }
        text.push_str(&format!("{module}: {}\n", totals.line()));
    }
    text.push_str(&format!("tree: {}\n", whole.line()));
    Ok(text)
}
