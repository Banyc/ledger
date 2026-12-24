//! The trusted base: the three oracles a rule reads, the one fragment a step invokes, the one axiom the
//! rule list relies on, and every `axiom` a file declares, named once.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Display, Formatter};

use ast::{Decl, Justification, Lemma, LemmaBody, Name, PrimitiveId, Proof, Rule, SortName};

use crate::sort::Sort;

/// What a primitive is. A `decision` can be wrong by being incomplete, an `axiom` cannot be wrong
/// by being silent, and the two are trusted differently; a `symbol` denotes a function of its
/// signature, an `opaque` is a carrier, an `imported` is the statement the system it names makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Decision,
    Axiom,
    Symbol,
    Opaque,
    Imported,
}

impl Display for Kind {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Decision => f.pad("decision"),
            Kind::Axiom => f.pad("axiom"),
            Kind::Symbol => f.pad("symbol"),
            Kind::Opaque => f.pad("opaque"),
            Kind::Imported => f.pad("imported"),
        }
    }
}

/// The registry: `arith` decides a constraint on one integer, `rat_arith` one on a rational or an
/// equation on each `Complex` coordinate, `ring` a polynomial constraint over every number sort, and
/// `nlinarith` a nonlinear step over an ordered field; `well_ordering` is the one axiom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primitive {
    Arith,
    RatArith,
    Ring,
    Nlinarith,
    WellOrdering,
}

impl Primitive {
    /// Every primitive, in id order, which is the order the verb prints.
    pub const ALL: [Primitive; 5] = [
        Primitive::Arith,
        Primitive::RatArith,
        Primitive::Ring,
        Primitive::Nlinarith,
        Primitive::WellOrdering,
    ];

    /// The one rule that reads this primitive, and `None` for the one a step invokes in its own name:
    /// four of the five have a rule, and `nlinarith` is spelled by the step itself.
    pub fn rule(self) -> Option<Rule> {
        match self {
            Primitive::Arith => Some(Rule::Arith),
            Primitive::RatArith => Some(Rule::RatArith),
            Primitive::Ring => Some(Rule::Ring),
            Primitive::Nlinarith => None,
            Primitive::WellOrdering => Some(Rule::WellOrdering),
        }
    }

    /// The primitive's id: the rule's own spelling, so the two are never spelled twice, and the
    /// `nlinarith` a step writes for the one no rule carries.
    pub fn id(self) -> PrimitiveId {
        match self.rule() {
            Some(rule) => rule.primitive().expect("a primitive's rule reads it"),
            None => PrimitiveId::nlinarith(),
        }
    }

    pub fn kind(self) -> Kind {
        match self {
            Primitive::Arith | Primitive::RatArith | Primitive::Ring | Primitive::Nlinarith => {
                Kind::Decision
            }
            Primitive::WellOrdering => Kind::Axiom,
        }
    }

    /// The primitive a rule reads, and `None` when the rule is an inference: the registry, not a
    /// list of rules, decides which rules are gated by a declaration.
    pub fn reads(rule: Rule) -> Option<Primitive> {
        let id = rule.primitive()?;
        Primitive::ALL
            .into_iter()
            .find(|primitive| primitive.id() == id)
    }

    /// The primitive an id names, which is the reverse of `id`: a step's invocation is gated and
    /// decided by the same registry a rule is.
    pub fn of_id(id: &PrimitiveId) -> Option<Primitive> {
        Primitive::ALL
            .into_iter()
            .find(|primitive| primitive.id() == *id)
    }

    /// The sorts the primitive reads, which is what `well_sorted` must have settled first: `ring`
    /// every number sort, whose `Complex` reaches it as equalities only, and `nlinarith` the same
    /// four, whose `Complex` reaches it as zero products only. The read gate refuses by this list.
    pub fn sorts(self) -> Vec<Sort> {
        match self {
            Primitive::Arith => vec![Sort::Int],
            Primitive::RatArith => vec![Sort::Rat, Sort::Complex],
            Primitive::Ring => vec![Sort::Int, Sort::Rat, Sort::Real, Sort::Complex],
            Primitive::Nlinarith => vec![Sort::Int, Sort::Rat, Sort::Real, Sort::Complex],
            Primitive::WellOrdering => vec![Sort::Set(Box::new(Sort::Int))],
        }
    }
}

/// A name a file adds to the enum: a symbol, a predicate, an import or an `axiom`.
pub struct Declared {
    pub id: Name,
    pub kind: Kind,
    /// The sorts a use must match, the result last; empty for an import or an `axiom`.
    pub sorts: Vec<Sort>,
    /// The Lean definition a `from:` clause names, when the declaration is backed by one.
    pub from: Option<ast::Source>,
}

/// Where a declared name's meaning comes from, which `primitives --certify` counts apart: a symbol,
/// predicate or `axiom` nothing defines, one a `from:` clause backs with a Lean definition, and a
/// statement another system is trusted for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trust {
    Unbacked,
    Backed,
    Attributed,
}

impl Display for Trust {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Trust::Unbacked => f.pad("unbacked"),
            Trust::Backed => f.pad("backed"),
            Trust::Attributed => f.pad("attributed"),
        }
    }
}

impl Declared {
    /// What the name's meaning rests on. An import is attributed whatever it says; a symbol, a
    /// predicate or a carrier is backed when a `from:` clause names its definition, and unbacked
    /// otherwise; an `axiom` is unbacked, since no clause of its own backs it.
    pub fn trust(&self) -> Trust {
        trust(self.kind, self.from.as_ref())
    }
}

/// What a declared name's meaning rests on, by the kind it is and the `from:` clause it carries:
/// the one rule `Declared::trust`, the audit of a carrier and the audit of an `axiom` all read.
pub fn trust(kind: Kind, from: Option<&ast::Source>) -> Trust {
    match kind {
        Kind::Imported => Trust::Attributed,
        Kind::Symbol | Kind::Opaque if from.is_some() => Trust::Backed,
        Kind::Decision | Kind::Axiom | Kind::Symbol | Kind::Opaque => Trust::Unbacked,
    }
}

/// Every symbol, predicate, carrier, import and `axiom` the declarations declare, in name order.
pub fn declared(declarations: &[Decl]) -> Vec<Declared> {
    let mut found: Vec<Declared> = declarations
        .iter()
        .filter_map(|declaration| match declaration {
            Decl::Symbol(symbol) => Some(Declared {
                id: symbol.name.clone(),
                kind: Kind::Symbol,
                sorts: sorts_of(&symbol.sorts()),
                from: symbol.from.clone(),
            }),
            Decl::Predicate(predicate) => Some(Declared {
                id: predicate.name.clone(),
                kind: Kind::Symbol,
                sorts: sorts_of(&predicate.arguments),
                from: predicate.from.clone(),
            }),
            Decl::Opaque(opaque) => Some(Declared {
                id: opaque.name.clone(),
                kind: Kind::Opaque,
                sorts: vec![crate::env::set_constant(&opaque.name)],
                from: opaque.from.clone(),
            }),
            Decl::Lemma(lemma) => match &lemma.body {
                LemmaBody::Import(_) => Some(Declared {
                    id: lemma.name.clone(),
                    kind: Kind::Imported,
                    sorts: Vec::new(),
                    from: None,
                }),
                // An axiom is a statement the tree assumes, so it is a kind a file supplies.
                LemmaBody::Axiom => Some(Declared {
                    id: lemma.name.clone(),
                    kind: Kind::Axiom,
                    sorts: Vec::new(),
                    from: None,
                }),
                LemmaBody::Proof(_) | LemmaBody::Both { .. } => None,
            },
            Decl::Def(_)
            | Decl::Carrier(_)
            | Decl::Alias(_)
            | Decl::Data(_)
            | Decl::Function(_)
            | Decl::Relation(_)
            | Decl::Quotient(_)
            | Decl::Module(_)
            | Decl::Use(_) => None,
        })
        .collect();
    found.sort_by(|left, right| left.id.cmp(&right.id));
    found
}

fn sorts_of(names: &[SortName]) -> Vec<Sort> {
    names.iter().map(crate::env::sort_of_name).collect()
}
/// The primitives the proof's own steps read, in id order; what a citation carries is `stood_on`.
pub fn read_by(proof: &Proof) -> BTreeSet<PrimitiveId> {
    let mut read = BTreeSet::new();
    collect(proof, &mut read);
    read
}

/// The primitives a lemma stands on: what its own proof reads, and through a citation what the cited
/// lemma stands on, to the end of the chain. An import or an `axiom` stands on itself, and a premise
/// stops at the lemma that declares it, so only a lemma with no primitive here and no premise is empty.
pub fn stood_on(lemma: &Lemma, known: &BTreeMap<&str, &Lemma>) -> BTreeSet<PrimitiveId> {
    let mut read = BTreeSet::new();
    let mut seen = BTreeSet::new();
    stand(lemma, known, &mut seen, &mut read);
    read
}

fn stand(
    lemma: &Lemma,
    known: &BTreeMap<&str, &Lemma>,
    seen: &mut BTreeSet<Name>,
    read: &mut BTreeSet<PrimitiveId>,
) {
    if !seen.insert(lemma.name.clone()) {
        return;
    }
    let proof = match &lemma.body {
        LemmaBody::Proof(proof) => proof,
        LemmaBody::Import(_) => {
            read.insert(PrimitiveId::imported(&lemma.name));
            return;
        }
        LemmaBody::Axiom => {
            read.insert(PrimitiveId::axiom(&lemma.name));
            return;
        }
        // A refused declaration, still audited for the proof it wrote.
        LemmaBody::Both { proof, .. } => proof,
    };
    read.extend(read_by(proof));
    let mut cited = BTreeSet::new();
    cited_by(proof, &mut cited);
    for name in cited {
        if let Some(next) = known.get(name.as_str()) {
            stand(next, known, seen, read);
        }
    }
}

/// The lemmas a proof cites, at any depth of nesting, in name order.
fn cited_by(proof: &Proof, cited: &mut BTreeSet<Name>) {
    for step in &proof.steps {
        if let Justification::Cite { lemma, .. } = &step.justification {
            cited.insert(lemma.clone());
        }
        if let Justification::Block { blocks, .. } = &step.justification {
            for block in blocks {
                cited_by(block, cited);
            }
        }
    }
}

fn collect(proof: &Proof, read: &mut BTreeSet<PrimitiveId>) {
    for step in &proof.steps {
        match &step.justification {
            Justification::Rule { rule, .. } | Justification::Block { rule, .. } => {
                read.extend(rule.primitive());
            }
            Justification::Invoked { primitive, .. } => {
                read.insert(primitive.clone());
            }
            Justification::Cite { .. } => {}
        }
        if let Justification::Block { blocks, .. } = &step.justification {
            for block in blocks {
                collect(block, read);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};

    use ast::{PrimitiveId, Rule};

    use super::Primitive;

    /// The four sorts a file may not name by its own constructor, which is the token a decision
    /// procedure would write to settle a sort for itself.
    const SORTS: [&str; 4] = ["Sort::Int", "Sort::Rat", "Sort::Real", "Sort::Complex"];

    /// The kernel files that name one: the elaboration that gives a term its sort, the sort enum its
    /// row, and the gate that refuses a settled one. The registry is this file's own `sorts()`; none
    /// of the three decides which sorts a primitive reads.
    const NAMED: [&str; 4] = ["env.rs", "sort.rs", "check.rs", "function.rs"];

    /// The kernel file the registry is in, where a sort's decidedness is written.
    const REGISTRY: &str = "primitives/mod.rs";

    /// Every kernel source, relative to `src`, in path order.
    fn sources() -> Vec<String> {
        fn walk(directory: &Path, base: &Path, found: &mut Vec<String>) {
            for entry in std::fs::read_dir(directory).expect("the kernel source is readable") {
                let path: PathBuf = entry.expect("a directory entry").path();
                if path.is_dir() {
                    walk(&path, base, found);
                } else if path.extension().is_some_and(|extension| extension == "rs") {
                    let relative = path.strip_prefix(base).expect("a path below `src`");
                    found.push(relative.display().to_string());
                }
            }
        }
        let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = Vec::new();
        walk(&base, &base, &mut found);
        found.sort();
        found
    }

    fn source(relative: &str) -> String {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("src")
            .join(relative);
        std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    }

    /// A file's production code, which is what decides: a `#[cfg(test)]` item and its body are
    /// dropped, so a test may name a sort to try one and an item below it is still production.
    fn production(text: &str) -> String {
        let mut kept = String::new();
        let mut testing = false;
        for line in text.lines() {
            if testing {
                // rustfmt closes the item with a `}` in the first column.
                testing = line != "}";
            } else if line.starts_with("#[cfg(test)]") {
                testing = true;
            } else {
                kept.push_str(line);
                kept.push('\n');
            }
        }
        kept
    }

    /// The files whose production code names a sort by its constructor, which `NAMED` must list
    /// exactly, so a new numeric sort is a row and a `sorts()` entry and no procedure's body.
    #[test]
    fn a_sort_is_named_where_decidedness_is_written_and_nowhere_else() {
        let sources = sources();
        assert!(
            sources.contains(&REGISTRY.to_owned()),
            "the scan does not reach `{REGISTRY}`"
        );
        let registry = source(REGISTRY);
        // The control: a scan that finds none finds none because there are none.
        for sort in SORTS {
            assert!(
                production(&registry).contains(sort),
                "the scan does not see `{sort}` in `{REGISTRY}`"
            );
        }
        let found: BTreeSet<String> = sources
            .into_iter()
            .filter(|relative| {
                let text = source(relative);
                SORTS.iter().any(|sort| production(&text).contains(*sort))
            })
            .collect();
        let named: BTreeSet<String> = NAMED
            .iter()
            .map(|file| (*file).to_owned())
            .chain([REGISTRY.to_owned()])
            .collect();
        assert_eq!(
            found, named,
            "a file names a sort by its constructor and is not the registry: `Primitive::sorts` is \
             where a sort's decidedness is written, and adds a sort without touching a procedure"
        );
    }

    #[test]
    fn every_primitive_a_rule_reads_is_registered() {
        let registered: BTreeSet<_> = Primitive::ALL
            .iter()
            .map(|primitive| primitive.id())
            .collect();
        for rule in Rule::ALL {
            if let Some(id) = rule.primitive() {
                assert!(registered.contains(&id), "{id} is read and not registered");
            }
        }
    }

    /// The one id no rule reads is the one a step invokes, so the registry and the grammar name the
    /// same set.
    #[test]
    fn the_one_primitive_no_rule_reads_is_the_one_a_step_invokes() {
        let read: BTreeSet<_> = Rule::ALL
            .iter()
            .filter_map(|rule| rule.primitive())
            .collect();
        let unread: Vec<_> = Primitive::ALL
            .iter()
            .filter(|primitive| !read.contains(&primitive.id()))
            .collect();
        assert_eq!(unread, vec![&Primitive::Nlinarith]);
        assert_eq!(unread[0].id(), PrimitiveId::nlinarith());
    }

    #[test]
    fn no_primitive_is_read_by_two_rules() {
        let readers = Rule::ALL.iter().filter_map(|rule| rule.primitive()).count();
        let carriers = Primitive::ALL.iter().filter(|p| p.rule().is_some()).count();
        assert_eq!(readers, carriers);
    }
}
