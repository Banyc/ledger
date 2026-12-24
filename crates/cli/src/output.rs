use std::collections::{BTreeMap, BTreeSet};

use ast::{Decl, Lemma, LemmaBody, PrimitiveId};
use clap::ValueEnum;
use kernel::{Kind, Parameter, Report, Resolved, primitives};

/// How much of a lemma's audit is printed. `Summary` names a lemma's imports while they are few and
/// counts them per system after that; `Full` names every one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Audit {
    Summary,
    Full,
}

/// The most imports the summary names before it counts instead: a line of nine names is already over
/// 200 columns with its file and lemma prefix, and a wall of names is unreadable.
const NAMES_AT_MOST: usize = 8;

/// The backend a verb runs: `check` replays alone, `certify` replays and has Lean check the emitted
/// tree, so its audit names both where both accepted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    Check,
    Certify,
}

/// The known lemmas of a file, by name: the one map a citation resolves against and the audit and
/// the report both read.
pub fn lemmas(declarations: &[Decl]) -> BTreeMap<&str, &Lemma> {
    declarations
        .iter()
        .filter_map(|declaration| match declaration {
            Decl::Lemma(lemma) => Some((lemma.name.as_str(), lemma)),
            Decl::Def(_)
            | Decl::Symbol(_)
            | Decl::Predicate(_)
            | Decl::Opaque(_)
            | Decl::Carrier(_)
            | Decl::Alias(_)
            | Decl::Data(_)
            | Decl::Function(_)
            | Decl::Relation(_)
            | Decl::Quotient(_)
            | Decl::Module(_)
            | Decl::Use(_) => None,
        })
        .collect()
}

/// Print one line per declaration, an audit line per lemma and per accepted carrier; the return
/// value says whether anything was refused.
pub fn print(
    file: &str,
    reports: &[Report],
    declarations: &[Decl],
    quiet: bool,
    audit: Option<Audit>,
    backend: Backend,
) -> bool {
    let mut refused = false;
    let subjects: Vec<&Decl> = declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration,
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
                    | Decl::Quotient(_)
            )
        })
        .collect();
    let lemmas = lemmas(declarations);
    for (report, declaration) in reports.iter().zip(&subjects) {
        match &report.result {
            Ok(()) => {
                if !quiet {
                    println!("{file}: ok   {} {}", kind(report.kind), report.name);
                }
            }
            Err(refusal) => {
                refused = true;
                println!("{file}: FAIL {} {}", kind(report.kind), refusal);
            }
        }
        if let Some(level) = audit
            && let Decl::Lemma(lemma) = declaration
        {
            if matches!(lemma.body, LemmaBody::Axiom) {
                if report.result.is_ok() {
                    println!(
                        "{file}: audit axiom {}: {}",
                        lemma.name,
                        primitives::trust(primitives::Kind::Axiom, None)
                    );
                }
                continue;
            }
            // The backends that accepted the lemma; a replay refusal is not a certify refusal.
            let mut accepted: Vec<&str> = Vec::new();
            if report.result.is_ok() {
                accepted.push("check");
            }
            if backend == Backend::Certify {
                accepted.push("certify");
            }
            println!(
                "{file}: audit lemma {}: {}",
                lemma.name,
                stands_on(lemma, &lemmas, level, &accepted, &report.parameters)
            );
        }
        if audit.is_some()
            && report.result.is_ok()
            && let Decl::Opaque(opaque) = declaration
        {
            let from = opaque.from.as_ref();
            let trust = primitives::trust(primitives::Kind::Opaque, from);
            println!(
                "{file}: audit opaque {}: {}",
                opaque.name,
                provenance(trust, from)
            );
        }
    }
    if !quiet {
        let passed = reports
            .iter()
            .filter(|report| report.result.is_ok())
            .count();
        let failed = reports.len() - passed;
        println!("{file}: {passed} checked, {failed} refused");
    }
    refused
}

/// What a lemma stands on, split the way both verbs need it.
pub struct StandsOn {
    /// The rules' primitives the proof reads, the enum's own or none.
    pub primitives: BTreeSet<PrimitiveId>,
    /// The imports the citation chain reaches, grouped by the system their `source:` names.
    pub systems: BTreeMap<String, BTreeSet<String>>,
}

/// One parameter's resolved sort: a value's sort, a predicate's one parenthesized tuple per distinct
/// application, or the `?` of a predicate the lemma never applied, which has no sort of its own.
fn parameter(parameter: &Parameter) -> String {
    let resolved = match &parameter.resolved {
        Resolved::Value(sort) => sort.to_string(),
        Resolved::Predicate(applied) => applied
            .iter()
            .map(|arguments| {
                let sorts: Vec<String> = arguments.iter().map(ToString::to_string).collect();
                format!("({})", sorts.join(", "))
            })
            .collect::<Vec<String>>()
            .join("; "),
        Resolved::Unapplied => "?".to_owned(),
    };
    format!("{}: {resolved}", parameter.name)
}

/// What a lemma rests on: `stood_on`'s one walk, split into primitives and imports by system, since
/// an import is attributed to the system its `source:` names and a rule's primitive is not.
pub fn rests_on(lemma: &Lemma, known: &BTreeMap<&str, &Lemma>) -> StandsOn {
    let mut rests = StandsOn {
        primitives: BTreeSet::new(),
        systems: BTreeMap::new(),
    };
    for id in primitives::stood_on(lemma, known) {
        let name = id.to_string();
        match system(known, &name) {
            Some(system) => {
                rests
                    .systems
                    .entry(system.to_owned())
                    .or_default()
                    .insert(name);
            }
            None => {
                rests.primitives.insert(id);
            }
        }
    }
    rests
}

/// What a lemma stands on: the primitives its proof stands on, the backends that accepted it, the
/// sorts the elaboration resolved for its parameters, then its own `given` premises and the imports its
/// chain reaches. A cited lemma's premises stay on its line, so a line with no primitive names none.
fn stands_on(
    lemma: &Lemma,
    known: &BTreeMap<&str, &Lemma>,
    level: Audit,
    accepted: &[&str],
    parameters: &[Parameter],
) -> String {
    let rests = rests_on(lemma, known);
    let mut parts: Vec<String> = Vec::new();
    if !rests.primitives.is_empty() {
        let primitives: Vec<String> = rests.primitives.iter().map(ToString::to_string).collect();
        parts.push(primitives.join(", "));
    }
    parts.push(format!(
        "backend: {}",
        if accepted.is_empty() {
            "nothing".to_owned()
        } else {
            accepted.join(", ")
        }
    ));
    if !parameters.is_empty() {
        let sorts: Vec<String> = parameters.iter().map(parameter).collect();
        parts.push(format!("sorts: {}", sorts.join(", ")));
    }
    if !lemma.given.is_empty() {
        let givens: Vec<String> = lemma
            .given
            .iter()
            .map(|given| given.formula.to_string())
            .collect();
        parts.push(format!("given: {}", givens.join("; ")));
    }
    if !rests.systems.is_empty() {
        parts.push(imports(&rests.systems, level));
    }
    parts.join(", ")
}

/// The system an imported id names: the token before the `:` in the `source:` of the declaration it
/// was declared under. A rule id names no lemma, so it is `None` and stays a primitive.
fn system<'a>(known: &BTreeMap<&str, &'a Lemma>, id: &str) -> Option<&'a str> {
    known
        .get(id)?
        .body
        .source()
        .map(|source| source.system.as_str())
}

/// The imports a lemma reaches, one group per system: `imported: 412 (mathlib 391, lean 21)` when
/// counting, `imported: 3 (lean A, B; mathlib C)` when naming. `Full` names them however many there
/// are, and the count in front is the number of names that follow, so it never overstates them.
fn imports(systems: &BTreeMap<String, BTreeSet<String>>, level: Audit) -> String {
    let total: usize = systems.values().map(BTreeSet::len).sum();
    let named = level == Audit::Full || total <= NAMES_AT_MOST;
    let groups: Vec<String> = systems
        .iter()
        .map(|(system, names)| match named {
            true => format!(
                "{system} {}",
                names.iter().cloned().collect::<Vec<String>>().join(", ")
            ),
            false => format!("{system} {}", names.len()),
        })
        .collect();
    let separator = if named { "; " } else { ", " };
    format!("imported: {total} ({})", groups.join(separator))
}

/// What a declared name's meaning rests on, as `primitives --certify` prints it: the trust, and the
/// constant its `from:` clause names when it names one.
fn provenance(trust: primitives::Trust, from: Option<&ast::Source>) -> String {
    match from {
        Some(source) => format!("{trust}: {source}"),
        None => trust.to_string(),
    }
}

fn kind(kind: Kind) -> &'static str {
    match kind {
        Kind::Def => "def  ",
        Kind::Lemma => "lemma",
        Kind::Symbol => "symbol",
        Kind::Opaque => "opaque",
        Kind::Carrier => "carrier",
        Kind::Alias => "sort  ",
        Kind::Data => "data  ",
        Kind::Function => "fun   ",
        Kind::Relation => "rel   ",
        Kind::Quotient => "quot  ",
    }
}

/// One file's names a `primitives --certify` run counts: each symbol, predicate and import with what
/// its meaning rests on, a backed one naming the constant it abbreviates, then the three counts. A
/// file with none of the three prints `nothing` for its counts.
pub fn trust(file: &str, declared: &[primitives::Declared]) {
    println!("{file}");
    let mut counts = [0usize; 3];
    for entry in declared {
        let trust = entry.trust();
        counts[match trust {
            primitives::Trust::Unbacked => 0,
            primitives::Trust::Backed => 1,
            primitives::Trust::Attributed => 2,
        }] += 1;
        println!("  {}  {}", entry.id, provenance(trust, entry.from.as_ref()));
    }
    if counts == [0; 3] {
        println!("  nothing");
    } else {
        println!(
            "  unbacked: {}, backed: {}, attributed: {}",
            counts[0], counts[1], counts[2]
        );
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{Audit, NAMES_AT_MOST, imports};

    fn systems(count: usize) -> BTreeMap<String, BTreeSet<String>> {
        (0..count).map(|index| format!("Fact_{index}")).fold(
            BTreeMap::new(),
            |mut systems, name| {
                systems
                    .entry(generate::SYSTEM.to_owned())
                    .or_default()
                    .insert(name);
                systems
            },
        )
    }

    /// The boundary is the audit's one threshold: at `NAMES_AT_MOST` the summary names the imports,
    /// one more and it counts them per system, and `full` names them either way.
    #[test]
    fn the_summary_names_at_the_threshold_and_counts_past_it() {
        let names: Vec<String> = (0..NAMES_AT_MOST)
            .map(|index| format!("Fact_{index}"))
            .collect();
        assert_eq!(
            imports(&systems(NAMES_AT_MOST), Audit::Summary),
            format!(
                "imported: {NAMES_AT_MOST} ({} {})",
                generate::SYSTEM,
                names.join(", ")
            )
        );
        assert_eq!(
            imports(&systems(NAMES_AT_MOST + 1), Audit::Summary),
            format!(
                "imported: {} ({} {})",
                NAMES_AT_MOST + 1,
                generate::SYSTEM,
                NAMES_AT_MOST + 1
            )
        );
        assert_eq!(
            imports(&systems(NAMES_AT_MOST + 1), Audit::Full),
            format!(
                "imported: {} ({} {}, Fact_{NAMES_AT_MOST})",
                NAMES_AT_MOST + 1,
                generate::SYSTEM,
                names.join(", ")
            )
        );
    }
}
