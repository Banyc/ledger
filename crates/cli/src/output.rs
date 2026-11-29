use std::collections::BTreeSet;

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
        .filter(|declaration| matches!(declaration, Decl::Def(_) | Decl::Lemma(_)))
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
            println!("{file}: audit lemma {}: {}", lemma.name, read(lemma));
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

/// The primitives a lemma's own proof reads, or the word for a proof that reads none.
fn read(lemma: &Lemma) -> String {
    let read: BTreeSet<PrimitiveId> = primitives::read_by(&lemma.proof);
    if read.is_empty() {
        return "none".to_owned();
    }
    let ids: Vec<String> = read.iter().map(ToString::to_string).collect();
    ids.join(", ")
}

fn kind(kind: Kind) -> &'static str {
    match kind {
        Kind::Def => "def  ",
        Kind::Lemma => "lemma",
    }
}
