use std::path::Path;

fn round(source: &str) -> Result<(), String> {
    let first = parse::parse_file(source).map_err(|error| format!("{error:?}"))?;
    let printed: Vec<String> = first.iter().map(ToString::to_string).collect();
    let again = parse::parse_file(&printed.join("\n")).map_err(|error| format!("{error:?}"))?;
    if first != again {
        return Err("the printed form parses to a different tree".to_owned());
    }
    Ok(())
}

fn files() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    ["lib/order.ledger", "lib/induction.ledger"]
        .iter()
        .map(|name| root.join(name).display().to_string())
        .chain(
            [
                "file",
                "numbering",
                "recursive",
                "tampered",
                "unsupported",
                "entailment",
            ]
            .iter()
            .map(|name| {
                root.join(format!("tests/corpus/{name}.ledger"))
                    .display()
                    .to_string()
            }),
        )
        .collect()
}

#[test]
fn every_fixture_prints_a_form_that_parses_back() {
    for file in files() {
        let source = std::fs::read_to_string(&file).expect("the fixture is in the tree");
        if let Err(reason) = round(&source) {
            panic!("{file}: {reason}");
        }
    }
}
