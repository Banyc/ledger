//! `ledger structure`: the module tree the files under a crate root lay out.

mod harness;

use harness::run;

#[test]
fn a_tree_names_every_module_and_what_it_imports() {
    let root = harness::tree("machinery/tree/main.ledger");
    let (code, text) = run(&["structure", &root]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        concat!(
            "crate = main.ledger\n",
            "  Nonneg = crate::order::Nonneg\n",
            "  Ring = crate::ring::Ring\n",
            "crate::order = order.ledger\n",
            "  Root = crate::Root\n",
            "crate::ring = ring.ledger\n",
            "  Divides = crate::order::integer::Divides\n",
            "crate::order::integer = order/integer.ledger\n",
            "  Nonneg = crate::order::Nonneg\n",
        )
    );
}

#[test]
fn a_mod_with_no_file_is_refused() {
    let root = harness::tree("structure/dangling/main.ledger");
    let (code, text) = run(&["structure", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("finds neither absent.ledger"), "{text}");
}

#[test]
fn a_file_no_mod_reaches_is_refused() {
    let root = harness::tree("structure/orphan/main.ledger");
    let (code, text) = run(&["structure", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("no `mod` reaches this file"), "{text}");
}
