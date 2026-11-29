use std::collections::{BTreeMap, BTreeSet};

use ast::{Decl, Lemma, PrimitiveId};
use kernel::{Kind, Report, primitives};

/// Print one line per declaration; the return value says whether anything was refused.
pub fn print(
    file: &str,
    reports: &[Report],
    declarations: &[Decl],
    quiet: bool,
    audit: bool,
) -> bool {
    let mut refused = false;
    let subjects: Vec<&Decl> = declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration,
                Decl::Def(_) | Decl::Lemma(_) | Decl::Symbol(_) | Decl::Predicate(_)
            )
        })
        .collect();
    let lemmas: BTreeMap<&str, &Lemma> = declarations
        .iter()
        .filter_map(|declaration| match declaration {
            Decl::Lemma(lemma) => Some((lemma.name.as_str(), lemma)),
            Decl::Def(_)
            | Decl::Symbol(_)
            | Decl::Predicate(_)
            | Decl::Module(_)
            | Decl::Use(_) => None,
        })
        .collect();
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
        if audit && let Decl::Lemma(lemma) = declaration {
            println!(
                "{file}: audit lemma {}: {}",
                lemma.name,
                stands_on(lemma, &lemmas)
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

/// What a lemma stands on: the primitives its proof stands on -- its own and those of every lemma it
/// cites -- then its own `given` premises by statement, in declaration order. A cited lemma's premises
/// stay on its line, discharged at the citation, so `nothing` means rules alone.
fn stands_on(lemma: &Lemma, known: &BTreeMap<&str, &Lemma>) -> String {
    let read: BTreeSet<PrimitiveId> = primitives::stood_on(lemma, known);
    let mut parts: Vec<String> = read.iter().map(ToString::to_string).collect();
    if !lemma.given.is_empty() {
        let givens: Vec<String> = lemma
            .given
            .iter()
            .map(|given| given.formula.to_string())
            .collect();
        parts.push(format!("given: {}", givens.join("; ")));
    }
    if parts.is_empty() {
        return "nothing".to_owned();
    }
    parts.join(", ")
}

fn kind(kind: Kind) -> &'static str {
    match kind {
        Kind::Def => "def  ",
        Kind::Lemma => "lemma",
        Kind::Symbol => "symbol",
    }
}
