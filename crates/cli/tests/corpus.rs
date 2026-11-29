use std::process::Command;

fn run(arguments: &[&str]) -> (i32, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_ledger"))
        .args(arguments)
        .output()
        .expect("the binary runs");
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    (output.status.code().unwrap_or(-1), text)
}

fn fixture(name: &str) -> String {
    format!("{}/../../tests/corpus/{name}", env!("CARGO_MANIFEST_DIR"))
}

fn library() -> String {
    format!("{}/../../lib/order.ledger", env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn a_proved_file_is_accepted() {
    let (code, text) = run(&["check", &fixture("file.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("0 refused"), "{text}");
}

#[test]
fn the_library_checks() {
    let (code, text) = run(&["check", &library()]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_false_step_is_refused() {
    let (code, text) = run(&["check", &fixture("tampered.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("arith does not decide"), "{text}");
}

#[test]
fn a_step_out_of_order_is_refused() {
    let (code, text) = run(&["check", &fixture("numbering.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("step 2 comes where step 1 belongs"), "{text}");
}

#[test]
fn a_block_on_the_wrong_header_rule_is_refused() {
    let (code, text) = run(&["check", &fixture("unsupported.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("the block opens on `intro`, and this line says `suppose`"),
        "{text}"
    );
}

#[test]
fn a_missing_file_exits_through_the_platform() {
    let (code, text) = run(&["check", &fixture("absent.ledger")]);
    assert_eq!(code, 2, "{text}");
}

#[test]
fn a_macro_that_mentions_itself_is_refused() {
    let (code, text) = run(&["check", &fixture("recursive.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("mentions itself"), "{text}");
}

#[test]
fn a_derived_induction_checks() {
    let path = format!("{}/../../lib/induction.ledger", env!("CARGO_MANIFEST_DIR"));
    let (code, text) = run(&["check", &path]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Induction"), "{text}");
}

#[test]
fn arith_refuses_what_the_premises_do_not_entail() {
    let (code, text) = run(&["check", &fixture("entailment.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("arith does not decide `1 < l`"), "{text}");
}

#[test]
fn a_set_definition_is_a_macro() {
    let (code, text) = run(&["check", &fixture("sets.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("4 checked"), "{text}");
}

#[test]
fn a_name_a_definition_owns_may_not_be_bound() {
    let (code, text) = run(&["check", &fixture("shadowing.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert_eq!(text.matches("cannot also be bound").count(), 3, "{text}");
}

#[test]
fn a_header_rule_outside_a_block_is_refused() {
    let (code, text) = run(&["check", &fixture("header.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("opens a block, and no block is here"),
        "{text}"
    );
}

#[test]
fn a_block_names_its_fact_on_its_opening_line() {
    let (code, text) = run(&["check", &fixture("naming.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("`witness` names the fact it eliminates"),
        "{text}"
    );
    assert!(
        text.contains("`suppose` takes the assumption from the enclosing step"),
        "{text}"
    );
    assert!(
        text.contains("the step eliminates `some n in {n in Z: 0 < n || 0 = n}: P(n)`"),
        "{text}"
    );
}

#[test]
fn a_local_name_is_a_macro_for_its_proof_only() {
    let (code, text) = run(&["check", &fixture("lets.ledger")]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run(&["check", &fixture("leak.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("F is not in scope"), "{text}");
}

#[test]
fn a_definition_may_name_a_statement_or_an_integer() {
    let (code, text) = run(&["check", &fixture("aliases.ledger")]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_value_is_not_a_statement() {
    let (code, text) = run(&["check", &fixture("set_as_statement.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("A names a value, not a statement"), "{text}");
}

#[test]
fn a_use_site_may_come_first() {
    let (code, text) = run(&["check", &fixture("forward.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("5 checked"), "{text}");
}

#[test]
fn a_declaration_that_reaches_itself_is_refused() {
    let (code, text) = run(&["check", &fixture("cycle.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("P refers to itself"), "{text}");
    assert!(
        text.contains("C depends on a declaration that refers to itself"),
        "{text}"
    );
}

#[test]
fn every_rule_has_a_line_that_uses_it() {
    let (code, text) = run(&["check", &fixture("rules.ledger")]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("3 checked"), "{text}");
}
