//! What a proof trusts: `check --audit` prints the primitives each lemma stands on -- its own and
//! those of every lemma it cites -- and the `given` premises it rests on, and `nothing` for a lemma
//! that has neither.

mod harness;

use harness::{fixtures, library, run};

fn audit_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("audit.ledger"))
        .expect("tests/machinery holds the audit fixture")
}

fn import_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("assumptions/import.ledger"))
        .expect("tests/machinery/assumptions holds the import fixture")
}

#[test]
fn the_audit_prints_each_lemma_and_what_it_stands_on() {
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
             {file}: audit lemma Equality_is_reflexive: nothing\n\
             {file}: ok   lemma Least_of_element\n\
             {file}: audit lemma Least_of_element: well_ordering, given: t in A; all v in A: 0 < v || 0 = v\n\
             {file}: ok   lemma Both_of_each\n\
             {file}: audit lemma Both_of_each: given: 0/1 < 1/2; 1/2 < 1/1\n\
             {file}: ok   lemma Half_of_positive\n\
             {file}: audit lemma Half_of_positive: rat_arith, given: 0/1 < x\n\
             {file}: ok   lemma Half_lt_one_cited\n\
             {file}: audit lemma Half_lt_one_cited: rat_arith\n\
             {file}: ok   lemma Half_lt_one_cited_twice\n\
             {file}: audit lemma Half_lt_one_cited_twice: rat_arith\n\
             {file}: 8 checked, 0 refused\n"
        )
    );
}

#[test]
fn an_import_is_named_in_every_lemma_that_reaches_it() {
    let file = import_fixture();
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        format!(
            "{file}: ok   lemma Euler_product\n\
             {file}: audit lemma Euler_product: Euler_product\n\
             {file}: ok   lemma The_import_is_cited\n\
             {file}: audit lemma The_import_is_cited: Euler_product\n\
             {file}: 2 checked, 0 refused\n"
        )
    );
}

#[test]
fn the_zeta_reduction_stands_on_its_five_givens() {
    let file = library("zeta.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{file}: audit lemma No_zero_with_real_part_above_one: given: Euler_product; \
             Absolute_convergence; Every_factor_nonzero; \
             Euler_product && Absolute_convergence && Every_factor_nonzero => \
             Product_value_nonzero; Product_value_nonzero => No_zero_above_one\n"
        )),
        "{text}"
    );
}
