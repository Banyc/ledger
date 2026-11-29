//! A source is one token, `<system>:<identifier>`: the citation is greppable and checkable, so free
//! prose and a second colon are not a source.

use ast::LemmaBody;

fn proof_of(source: &str) -> Result<Vec<ast::Decl>, String> {
    parse::parse_file(source).map_err(|error| format!("{error:?}"))
}

fn attributed(lemma: &str) -> String {
    format!("lemma Euler_product:\n  prove: 1 + 1 = 2\n  {lemma}\n")
}

#[test]
fn a_source_is_a_system_and_an_identifier() {
    let declarations = proof_of(&attributed("source: lean:Alpoege.rh.EulerProduct"))
        .expect("the source is one token");
    let ast::Decl::Lemma(lemma) = &declarations[0] else {
        panic!("the declaration is not a lemma");
    };
    let LemmaBody::Import(source) = &lemma.body else {
        panic!("the lemma is not an import: {:?}", lemma.body);
    };
    assert_eq!(source.system, "lean");
    assert_eq!(source.identifier, "Alpoege.rh.EulerProduct");
    assert_eq!(source.to_string(), "lean:Alpoege.rh.EulerProduct");
}

#[test]
fn a_source_is_not_free_prose() {
    for written in [
        "source: lean:the Euler product",
        "source: lean:",
        "source: :EulerProduct",
        "source: lean:A:B",
        "source: EulerProduct",
    ] {
        let printed = attributed(written);
        assert!(
            proof_of(&printed).is_err(),
            "{written:?} is one token: {printed:?}"
        );
    }
}

#[test]
fn a_lemma_with_neither_a_proof_nor_a_source_is_not_one() {
    assert!(proof_of("lemma Neither:\n  prove: 1 = 1\n").is_err());
}

#[test]
fn a_lemma_with_both_clauses_is_one_declaration_the_kernel_refuses() {
    let declarations = proof_of(&attributed(
        "source: lean:EulerProduct\n  proof:\n    1. 1 + 1 = 2 by eq_refl",
    ))
    .expect("both clauses parse, and the kernel is what refuses them");
    let ast::Decl::Lemma(lemma) = &declarations[0] else {
        panic!("the declaration is not a lemma");
    };
    assert!(
        matches!(lemma.body, LemmaBody::Both { .. }),
        "{:?}",
        lemma.body
    );
}
