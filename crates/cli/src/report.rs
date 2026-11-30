//! `ledger report`: how much of a tree is proved here and how much is attributed to a system.

use std::collections::BTreeMap;
use std::path::Path;

use ast::{Decl, LemmaBody};
use modules::Module;

use crate::output;
use crate::structure::{self, Failure};

/// What a file, or a module's subtree, proves and attributes. Attribution is counted per system,
/// because an import is worth exactly the system its `source:` names.
#[derive(Default)]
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
/// `rests_on` names the imports the file reaches, so the report and `check --audit` share one walk.
fn totals(declarations: &[Decl]) -> Totals {
    let lemmas = output::lemmas(declarations);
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

/// One line per file, then one per module over its subtree, then the tree total.
pub fn run(root: &Path) -> Result<String, Failure> {
    let tree = structure::tree(root)?;
    let mut text = String::new();
    let mut by_module: BTreeMap<Module, Totals> = BTreeMap::new();
    for (module, file) in tree.layout.modules() {
        let totals = totals(tree.declarations(module));
        text.push_str(&format!("{file}: {}\n", totals.line()));
        by_module.insert(module.clone(), totals);
    }
    let mut whole = Totals::default();
    for module in by_module.keys() {
        if module.is_root() {
            continue;
        }
        let mut subtree = Totals::default();
        for (candidate, totals) in &by_module {
            if within(candidate, module) {
                subtree.add(totals);
            }
        }
        text.push_str(&format!("{module}: {}\n", subtree.line()));
    }
    for totals in by_module.values() {
        whole.add(totals);
    }
    text.push_str(&format!("tree: {}\n", whole.line()));
    Ok(text)
}

/// Whether `module` is `ancestor` or below it.
fn within(module: &Module, ancestor: &Module) -> bool {
    let mut candidate = Some(module.clone());
    while let Some(current) = candidate {
        if &current == ancestor {
            return true;
        }
        candidate = current.parent();
    }
    false
}
