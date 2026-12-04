//! What a proof trusts: `check --audit` prints the primitives each lemma stands on -- its own and
//! those of every lemma it cites -- the `given` premises it rests on, its imports grouped by the system
//! their `source:` names, and the sorts the elaboration resolved for its parameters.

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
        .find(|file| file.ends_with("std/trusted/import.ledger"))
        .expect("tests/machinery/std/trusted holds the import fixture")
}

/// An axiom is a kind the audit names, and a citation of one is a primitive a lemma stands on.
#[test]
fn the_audit_names_an_axiom_as_one() {
    let file = fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("machinery/axiom.ledger"))
        .expect("tests/machinery holds the axiom fixture");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        format!(
            "{file}: ok   symbol Short\n\
             {file}: ok   lemma Short_holds\n\
             {file}: audit axiom Short_holds: unbacked\n\
             {file}: ok   lemma The_axiom_instantiates\n\
             {file}: audit lemma The_axiom_instantiates: Short_holds, backend: check, given: 1/1 i in Complex\n\
             {file}: 3 checked, 0 refused\n"
        )
    );
}

fn systems_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("std/trusted/systems.ledger"))
        .expect("tests/machinery/std/trusted holds the systems fixture")
}

/// The group toy tree: a carrier Lean names, two operations on it, and the three laws it imports.
fn structural_fixture() -> String {
    harness::tree("structure/std/mathlib/structural.ledger")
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
             {file}: audit lemma Two_adds_up: arith, backend: check\n\
             {file}: ok   lemma Half_lt_one\n\
             {file}: audit lemma Half_lt_one: rat_arith, backend: check\n\
             {file}: ok   lemma Equality_is_reflexive\n\
             {file}: audit lemma Equality_is_reflexive: backend: check\n\
             {file}: ok   lemma Least_of_element\n\
             {file}: audit lemma Least_of_element: well_ordering, backend: check, sorts: A: Set<Int>, t: Int, given: t in A; all v in A: 0 < v || 0 = v\n\
             {file}: ok   lemma Both_of_each\n\
             {file}: audit lemma Both_of_each: backend: check, given: 0/1 < 1/2; 1/2 < 1/1\n\
             {file}: ok   lemma Half_of_positive\n\
             {file}: audit lemma Half_of_positive: rat_arith, backend: check, sorts: x: Rat, given: 0/1 < x\n\
             {file}: ok   lemma Half_lt_one_cited\n\
             {file}: audit lemma Half_lt_one_cited: rat_arith, backend: check\n\
             {file}: ok   lemma Half_lt_one_cited_twice\n\
             {file}: audit lemma Half_lt_one_cited_twice: rat_arith, backend: check\n\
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
             {file}: audit lemma Euler_product: backend: check, imported: 1 (lean Euler_product)\n\
             {file}: ok   lemma The_import_is_cited\n\
             {file}: audit lemma The_import_is_cited: backend: check, imported: 1 (lean Euler_product)\n\
             {file}: 2 checked, 0 refused\n"
        )
    );
}

/// Few imports are named, one group per system, so the systems a proof leans on are told apart by the
/// line itself rather than by a second list. The single-system fixture above cannot show the grouping.
#[test]
fn the_audit_names_imports_grouped_by_their_system() {
    let file = systems_fixture();
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        format!(
            "{file}: ok   lemma Lean_one\n\
             {file}: audit lemma Lean_one: backend: check, imported: 1 (lean Lean_one)\n\
             {file}: ok   lemma Lean_two\n\
             {file}: audit lemma Lean_two: backend: check, imported: 1 (lean Lean_two)\n\
             {file}: ok   lemma Paper_one\n\
             {file}: audit lemma Paper_one: backend: check, imported: 1 (paper Paper_one)\n\
             {file}: ok   lemma All_three\n\
             {file}: audit lemma All_three: backend: check, imported: 3 (lean Lean_one, Lean_two; paper Paper_one)\n\
             {file}: 4 checked, 0 refused\n"
        )
    );
}

/// Past eight imports the summary counts them per system: ten attributed facts, five from Lean and
/// five from a paper, and the line says so without naming one.
#[test]
fn the_audit_counts_imports_past_the_naming_threshold() {
    let file = harness::tree("machinery/std/trusted/chain.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{file}: audit lemma All: backend: check, imported: 10 (lean 5, paper 5)\n"
        )),
        "{text}"
    );
}

#[test]
fn the_zeta_reduction_stands_on_its_five_givens() {
    let file = library("zeta/mod.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{file}: audit lemma No_zero_with_real_part_above_one: backend: check, \
             sorts: Euler_product: (), Absolute_convergence: (), Every_factor_nonzero: (), \
             Product_value_nonzero: (), No_zero_above_one: (), given: Euler_product; \
             Absolute_convergence; Every_factor_nonzero; \
             Euler_product && Absolute_convergence && Every_factor_nonzero => \
             Product_value_nonzero; Product_value_nonzero => No_zero_above_one\n"
        )),
        "{text}"
    );
}

/// The group toy tree's audit names the carrier and the constant it abbreviates, then every law the
/// tree imports and the lemmas those laws reach. A toy tree whose laws are all imported would
/// otherwise read as proved.
#[test]
fn the_audit_names_the_carrier_and_every_imported_law() {
    let file = structural_fixture();
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        format!(
            "{file}: ok   opaque Group\n\
             {file}: audit opaque Group: backed: lean:Mathlib.Tactic.Linarith.Sum\n\
             {file}: ok   symbol mul\n\
             {file}: ok   symbol one\n\
             {file}: ok   lemma Assoc\n\
             {file}: audit lemma Assoc: backend: check, imported: 1 (mathlib Assoc)\n\
             {file}: ok   lemma Mul_one\n\
             {file}: audit lemma Mul_one: backend: check, imported: 1 (mathlib Mul_one)\n\
             {file}: ok   lemma One_mul\n\
             {file}: audit lemma One_mul: backend: check, imported: 1 (mathlib One_mul)\n\
             {file}: ok   lemma Inverse_unique\n\
             {file}: audit lemma Inverse_unique: backend: check, sorts: a: Group, b: Group, c: Group, given: a in Group; b in Group; c in Group, imported: 3 (mathlib Assoc, Mul_one, One_mul)\n\
             {file}: ok   lemma The_product_is_a_member\n\
             {file}: audit lemma The_product_is_a_member: backend: check, sorts: a: Group, b: Group, given: a in Group; b in Group\n\
             {file}: 8 checked, 0 refused\n"
        )
    );
}

/// A carrier the replay refuses is not a declaration the file has, so no trust line names it: the
/// exit status is not enough, since the line would claim a provenance the file never gained.
#[test]
fn a_refused_carrier_is_not_audited() {
    let scratch = std::env::temp_dir().join(format!("ledger-audit-refused-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let file = scratch.join("refused.ledger");
    std::fs::write(
        &file,
        "symbol Group : Complex\nopaque Group : Type from: lean:Algebra.Group\n",
    )
    .expect("a carrier whose name a symbol already owns");
    let path = file.display().to_string();
    let (code, text) = run(&["check", "--audit", &path]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("FAIL opaque Group"),
        "the carrier is refused: {text}"
    );
    assert!(
        !text.contains("audit opaque"),
        "a refused carrier is not audited: {text}"
    );
}

/// An axiom the replay refuses is not a statement the file has, so no trust line names it: the line
/// would claim the tree assumes a statement it never admitted.
#[test]
fn a_refused_axiom_is_not_audited() {
    let scratch =
        std::env::temp_dir().join(format!("ledger-audit-refused-axiom-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let file = scratch.join("refused.ledger");
    std::fs::write(&file, "axiom Nothing_holds : all z in Nothing: Short(z)\n")
        .expect("an axiom whose statement names an undeclared sort");
    let path = file.display().to_string();
    let (code, text) = run(&["check", "--audit", &path]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("FAIL lemma Nothing_holds"),
        "the axiom is refused: {text}"
    );
    assert!(
        !text.contains("audit axiom"),
        "a refused axiom is not audited: {text}"
    );
}

/// Two declarations of one carrier leave one carrier: the duplicate is refused, so only the accepted
/// declaration is audited.
#[test]
fn a_duplicate_carrier_is_audited_once() {
    let scratch =
        std::env::temp_dir().join(format!("ledger-audit-duplicate-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    let file = scratch.join("std/trusted/duplicate.ledger");
    std::fs::create_dir_all(file.parent().expect("the trusted base directory"))
        .expect("a scratch directory");
    std::fs::write(
        &file,
        "opaque Group : Type from: lean:Algebra.Group\n\
         opaque Group : Type from: lean:Algebra.Group\n",
    )
    .expect("a file that declares the carrier twice");
    let path = file.display().to_string();
    let (code, text) = run(&["check", "--audit", &path]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    let audited: Vec<&str> = text
        .lines()
        .filter(|line| line.contains("audit opaque"))
        .collect();
    assert_eq!(
        audited,
        vec![format!(
            "{path}: audit opaque Group: backed: lean:Algebra.Group"
        )],
        "one carrier, one line: {text}"
    );
}

/// A carrier with no `from:` clause is `unbacked` in the audit, as `primitives --certify` counts
/// it: the audit never reads an unbacked carrier as a proved one.
#[test]
fn the_audit_names_an_unbacked_carrier() {
    let file = harness::tree("machinery/std/trusted/opaque_carrier_unbacked.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!("{file}: audit opaque G: unbacked\n")),
        "{text}"
    );
}

/// The two attributed statements the example composes are declared predicates, and the symbol is a
/// declaration too. `check` accepts an undeclared name in statement position, so `ledger primitives`
/// is the only thing that notices a deleted declaration line.
#[test]
fn the_example_declares_the_statements_it_attributes() {
    let file = harness::tree("machinery/std/trusted/pair.ledger");
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let declared: std::collections::BTreeSet<&str> = text
        .lines()
        .filter(|line| line.contains("kind: symbol"))
        .map(|line| line.split_whitespace().next().expect("an id"))
        .collect();
    let statements = ["Reduced", "Scalable", "scale"];
    assert_eq!(
        declared,
        statements.into_iter().collect(),
        "the example declares what it names: {text}"
    );
}

/// The example's trust: two imports, no built-in primitive and no premise of its own. The full line
/// names both, grouped by the system each `source:` names, and the summary counts the same two.
#[test]
fn the_example_names_its_two_attributions() {
    let file = harness::tree("machinery/std/trusted/pair.ledger");
    let (code, summary) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{summary}");
    assert!(summary.contains("0 refused"), "{summary}");
    let (code, full) = run(&["check", "--audit=full", &file]);
    assert_eq!(code, 0, "{full}");
    let line = full
        .lines()
        .find(|line| line.contains("audit lemma Conclusion: "))
        .unwrap_or_else(|| panic!("the example is audited: {full}"));
    assert!(!line.contains("given: "), "{full}");
    assert_eq!(
        line.rsplit_once("Conclusion: ")
            .expect("the audit names the lemma before its imports")
            .1,
        "backend: check, imported: 2 (lean Lean_step; paper Paper_step)",
        "the example attributes two facts and nothing else: {full}"
    );
    assert!(
        summary.contains("imported: 2 (lean Lean_step; paper Paper_step)"),
        "the summary groups the two the full line names: {summary}"
    );
}

/// A lemma the replay refuses is accepted by no backend: the field names what took the lemma, and a
/// refusal is not a check.
#[test]
fn a_refused_lemma_names_no_backend() {
    let scratch = std::env::temp_dir().join(format!("ledger-audit-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let file = scratch.join("refused.ledger");
    std::fs::write(
        &file,
        "lemma One:\n  prove: 0 = 1\n  proof:\n    1. 0 = 1 by eq_refl\n",
    )
    .expect("a file the replay refuses");
    let (code, text) = run(&["check", "--audit", &file.display().to_string()]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("audit lemma One: backend: nothing\n"),
        "a refused lemma names no backend: {text}"
    );
}

/// The audit line of one lemma, which is the whole of what a run printed for it.
fn audited<'a>(text: &'a str, lemma: &str) -> &'a str {
    let needle = format!("audit lemma {lemma}: ");
    text.lines()
        .find(|line| line.contains(&needle))
        .unwrap_or_else(|| panic!("{lemma} is audited: {text}"))
}

/// A lemma's parameters have no sort in the surface, so the audit names the one the elaboration
/// resolved: `Cancel`'s three are `Int`.
#[test]
fn the_audit_names_the_elaborated_sort_of_a_value_parameter() {
    let tree = library("main.ledger");
    let (code, text) = run(&["check", "--audit", &tree]);
    assert_eq!(code, 0, "{text}");
    let order = library("int/order.ledger");
    assert_eq!(
        audited(&text, "Cancel"),
        format!(
            "{order}: audit lemma Cancel: arith, ring, backend: check, \
             sorts: a: Int, b: Int, c: Int, given: !(a = 0); a * b = a * c"
        )
    );
}

/// A predicate parameter has no sort of its own: the audit names the sorts it was applied at, one
/// tuple per distinct application, `?` for one the body never applied, and the `?n` a value parameter
/// nothing pinned kept; a sort inside a `Set` is the one a later use pinned it to.
#[test]
fn the_audit_names_the_sorts_the_surface_does_not_write() {
    let scratch = std::env::temp_dir().join(format!("ledger-audit-sorts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let file = scratch.join("sorts.ledger");
    std::fs::write(
        &file,
        "lemma Schema(P/1):\n  given 1: P(0)\n  prove: P(0)\n  proof:\n    2. P(0) by hypothesis(1)\n\n\
         lemma Two_sorts(P/1):\n  given 1: P(0)\n  given 2: P(1/2)\n  prove: P(1/2)\n  proof:\n    3. P(1/2) by hypothesis(2)\n\n\
         lemma Nullary(P/0):\n  given 1: P\n  prove: P\n  proof:\n    2. P by hypothesis(1)\n\n\
         lemma Unapplied(P/1):\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n\n\
         lemma Generic(a):\n  prove: a = a\n  proof:\n    1. a = a by eq_refl\n\n\
         lemma Nested(A, a):\n  given 1: a in A\n  given 2: 0 < a\n  prove: a in A\n  proof:\n    3. a in A by hypothesis(1)\n",
    )
    .expect("a file of one lemma per spelling");
    let path = file.display().to_string();
    let (code, text) = run(&["check", "--audit", &path]);
    std::fs::remove_dir_all(&scratch).expect("the scratch directory is gone");
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text,
        format!(
            "{path}: ok   lemma Schema\n\
             {path}: audit lemma Schema: backend: check, sorts: P: (Int), given: P(0)\n\
             {path}: ok   lemma Two_sorts\n\
             {path}: audit lemma Two_sorts: backend: check, sorts: P: (Int); (Rat), given: P(0); P(1/2)\n\
             {path}: ok   lemma Nullary\n\
             {path}: audit lemma Nullary: backend: check, sorts: P: (), given: P\n\
             {path}: ok   lemma Unapplied\n\
             {path}: audit lemma Unapplied: backend: check, sorts: P: ?\n\
             {path}: ok   lemma Generic\n\
             {path}: audit lemma Generic: backend: check, sorts: a: ?0\n\
             {path}: ok   lemma Nested\n\
             {path}: audit lemma Nested: backend: check, sorts: A: Set<Int>, a: Int, given: a in A; 0 < a\n\
             {path}: 6 checked, 0 refused\n"
        )
    );
}

/// `Cancel`'s signature with a body that pins every parameter at `Rat`: the printed sort is the
/// body's, so the assertion above fails if a body edit retargets the theorem and the audit does not
/// say so.
const RETARGETED: &str = "\nlemma Cancel_at_rat(a, b, c):\n  given 1: 0/1 < a\n  given 2: 0/1 < b\n  given 3: 0/1 < c\n  prove: 0/1 < a\n  proof:\n    4. 0/1 < a by hypothesis(1)\n";

/// The pin is the elaboration's: retargeting the same signature at `Rat` in a scratch copy of the
/// library makes the audit print `Rat`, which the `Int` line above would not.
#[test]
fn retargeting_a_lemma_retargets_the_sort_the_audit_prints() {
    let tree = library("main.ledger");
    let root = std::path::Path::new(&tree)
        .parent()
        .expect("the library directory");
    let scratch =
        std::env::temp_dir().join(format!("ledger-audit-retarget-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    copy_library(root, &scratch);
    let order = scratch.join("int/order.ledger");
    let mut source = std::fs::read_to_string(&order).expect("a copied module");
    source.push_str(RETARGETED);
    std::fs::write(&order, source).expect("a retargeted copy");
    let mutated = scratch.join("main.ledger").display().to_string();
    let order = scratch.join("int/order.ledger").display().to_string();
    let (code, text) = run(&["check", "--audit", &mutated]);
    std::fs::remove_dir_all(&scratch).expect("the scratch tree is gone");
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        audited(&text, "Cancel_at_rat"),
        format!(
            "{order}: audit lemma Cancel_at_rat: backend: check, \
             sorts: a: Rat, b: Rat, c: Rat, given: 0/1 < a; 0/1 < b; 0/1 < c"
        )
    );
}

/// Every `.ledger` under `from` into `to`, so the copy checks as the tree it copied.
fn copy_library(from: &std::path::Path, to: &std::path::Path) {
    std::fs::create_dir_all(to).expect("a scratch directory");
    for entry in std::fs::read_dir(from)
        .expect("a readable directory")
        .flatten()
    {
        let path = entry.path();
        let target = to.join(entry.file_name());
        if path.is_dir() {
            copy_library(&path, &target);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            std::fs::copy(&path, &target).expect("a copied module");
        }
    }
}
