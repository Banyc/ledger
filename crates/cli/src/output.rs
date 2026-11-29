use kernel::{Kind, Report};

/// Print one line per declaration; the return value says whether anything was refused.
pub fn print(file: &str, reports: &[Report], quiet: bool) -> bool {
    let mut refused = false;
    for report in reports {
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

fn kind(kind: Kind) -> &'static str {
    match kind {
        Kind::Def => "def  ",
        Kind::Lemma => "lemma",
    }
}
