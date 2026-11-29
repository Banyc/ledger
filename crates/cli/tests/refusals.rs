//! The fixtures about what the checker will not accept: one refusal per file, and the message it prints.

mod harness;

use harness::{fixtures, run};

#[test]
fn every_refusal_fixture_is_refused() {
    let files = fixtures("refusals");
    assert!(!files.is_empty(), "the refusal tree holds no fixture");
    for file in files {
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{file}: {text}");
        assert!(text.contains("FAIL"), "{file}: {text}");
    }
}

/// The message each refusal file must produce, so a refusal cannot pass for the wrong reason.
#[test]
fn each_refusal_names_its_reason() {
    let reasons = [
        ("tampered", "arith does not decide"),
        ("entailment", "arith does not decide"),
        ("numbering", "comes where step"),
        ("unsupported", "the block opens on"),
        ("header", "opens a block, and no block is here"),
        ("naming", "names the fact it eliminates"),
        ("recursive", "mentions itself"),
        ("cycle", "refers to itself through another declaration"),
        ("shadowing", "names a definition and cannot also be bound"),
        ("set_as_statement", "names a value, not a statement"),
        ("leak", "is not in scope"),
        (
            "shadowed_intro",
            "names a definition and cannot also be bound",
        ),
        ("overflow", "arith does not decide"),
        (
            "open_proposition",
            "must be a statement with no free variables",
        ),
    ];
    let files = fixtures("refusals");
    for (name, reason) in reasons {
        let file = files
            .iter()
            .find(|file| file.ends_with(&format!("{name}.ledger")))
            .unwrap_or_else(|| panic!("{name}.ledger is missing"));
        let (code, text) = run(&["check", file]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
    }
}

#[test]
fn a_rule_applies_to_a_whole_line_only() {
    let (code, text) = run(&["check", &harness::tree("refusals/subformula.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("the right side is `Q && P`"), "{text}");
}

#[test]
fn generalizing_a_constant_is_refused() {
    let (code, text) = run(&[
        "check",
        &harness::tree("refusals/constant_generalization.ledger"),
    ]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("what the block concludes is `P(0)`, and the step says `P(x)`"),
        "{text}"
    );
}
