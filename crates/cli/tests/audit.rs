//! What a proof trusts: `check --audit` prints the primitives each lemma reads, and `none` for one
//! that reads none.

mod harness;

use harness::{fixtures, library, run};

fn audit_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("audit.ledger"))
        .expect("tests/machinery holds the audit fixture")
}

#[test]
fn the_audit_prints_each_lemma_and_the_primitives_it_reads() {
    let file = audit_fixture();
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        format!(
            "{file}: ok   lemma Two_adds_up\n\
             {file}: audit lemma Two_adds_up: arith\n\
             {file}: ok   lemma Half_lt_one\n\
             {file}: audit lemma Half_lt_one: rat_arith\n\
             {file}: ok   lemma Equality_is_reflexive\n\
             {file}: audit lemma Equality_is_reflexive: none\n\
             {file}: ok   lemma Least_of_element\n\
             {file}: audit lemma Least_of_element: well_ordering\n\
             {file}: 4 checked, 0 refused\n"
        )
    );
}

#[test]
fn the_zeta_reduction_reads_no_primitive() {
    let file = library("zeta.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{file}: audit lemma No_zero_with_real_part_above_one: none\n"
        )),
        "{text}"
    );
}
