//! The fixtures the note hints at: one file per subsection of the note, each an accepted proof.

mod harness;

use harness::{fixtures, run};

#[test]
fn every_note_fixture_checks() {
    let files = fixtures("notes");
    assert!(!files.is_empty(), "the note tree holds no fixture");
    for file in files {
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 0, "{text}");
        assert!(text.contains("0 refused"), "{text}");
    }
}

#[test]
fn divisibility_states_the_three_examples() {
    let file = fixtures("notes")
        .into_iter()
        .find(|file| file.ends_with("divisibility.ledger"))
        .expect("the note has a divisibility subsection");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Three_divides_eighteen",
        "Every_integer_divides_zero",
        "Zero_divides_only_zero",
    ] {
        assert!(text.contains(lemma), "{lemma} is missing from {text}");
    }
}

#[test]
fn well_ordering_gives_a_least_element() {
    let file = fixtures("notes")
        .into_iter()
        .find(|file| file.ends_with("well_ordering.ledger"))
        .expect("the note has a well-ordering subsection");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Nonneg_has_least"), "{text}");
}

#[test]
fn the_logic_notes_state_the_rules_of_inference() {
    let files = fixtures("notes");
    let cases = [
        ("implication.ledger", 4),
        ("replacement.ledger", 6),
        ("instantiation.ledger", 4),
        ("generalization.ledger", 3),
        ("negation.ledger", 2),
    ];
    for (name, expected) in cases {
        let file = files
            .iter()
            .find(|file| file.ends_with(name))
            .unwrap_or_else(|| panic!("{name} is missing"));
        let (code, text) = run(&["check", file]);
        assert_eq!(code, 0, "{text}");
        assert!(
            text.contains(&format!("{expected} checked")),
            "{name}: {text}"
        );
    }
}
