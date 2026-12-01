//! What a proof trusts: `check --audit` prints the primitives each lemma stands on -- its own and
//! those of every lemma it cites -- the `given` premises it rests on, and its imports grouped by the
//! system their `source:` names, and `nothing` for a lemma that has none of the three.

mod harness;

use harness::{assumption, fixtures, library, run};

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

fn systems_fixture() -> String {
    fixtures("machinery")
        .into_iter()
        .find(|file| file.ends_with("assumptions/systems.ledger"))
        .expect("tests/machinery/assumptions holds the systems fixture")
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
             {file}: audit lemma Least_of_element: well_ordering, backend: check, given: t in A; all v in A: 0 < v || 0 = v\n\
             {file}: ok   lemma Both_of_each\n\
             {file}: audit lemma Both_of_each: backend: check, given: 0/1 < 1/2; 1/2 < 1/1\n\
             {file}: ok   lemma Half_of_positive\n\
             {file}: audit lemma Half_of_positive: rat_arith, backend: check, given: 0/1 < x\n\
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

/// Past eight imports the summary counts them per system: the closed derivation attributes ten facts,
/// five Lean theorems and five results of the paper, and the line says so without naming one.
#[test]
fn the_audit_counts_imports_past_the_naming_threshold() {
    let file = assumption("riemann.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{file}: audit lemma Riemann_hypothesis: backend: check, imported: 10 (lean 5, paper 5)\n"
        )),
        "{text}"
    );
}

#[test]
fn the_zeta_reduction_stands_on_its_five_givens() {
    let file = library("zeta.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!(
            "{file}: audit lemma No_zero_with_real_part_above_one: backend: check, given: Euler_product; \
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
             {file}: audit lemma Assoc: backend: check, imported: 1 (lean Assoc)\n\
             {file}: ok   lemma Mul_one\n\
             {file}: audit lemma Mul_one: backend: check, imported: 1 (lean Mul_one)\n\
             {file}: ok   lemma One_mul\n\
             {file}: audit lemma One_mul: backend: check, imported: 1 (lean One_mul)\n\
             {file}: ok   lemma Inverse_unique\n\
             {file}: audit lemma Inverse_unique: backend: check, given: a in Group; b in Group; c in Group, imported: 3 (lean Assoc, Mul_one, One_mul)\n\
             {file}: ok   lemma The_product_is_a_member\n\
             {file}: audit lemma The_product_is_a_member: backend: check, given: a in Group; b in Group\n\
             {file}: 8 checked, 0 refused\n"
        )
    );
}

/// A carrier the replay refuses is not a declaration the file has, so no trust line names it: the
/// exit status is not enough, since the line would claim a provenance the file never gained.
#[test]
fn a_refused_carrier_is_not_audited() {
    let file = harness::tree("refusals/opaque_outside.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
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

/// Two declarations of one carrier leave one carrier: the duplicate is refused, so only the accepted
/// declaration is audited.
#[test]
fn a_duplicate_carrier_is_audited_once() {
    let scratch =
        std::env::temp_dir().join(format!("ledger-audit-duplicate-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    let file = scratch.join("assumptions/duplicate.ledger");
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
    let file = harness::tree("machinery/assumptions/opaque_carrier_unbacked.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains(&format!("{file}: audit opaque G: unbacked\n")),
        "{text}"
    );
}

/// The ten statements the composition names are ten declared predicates. `check` accepts an
/// undeclared name in statement position, so deleting a `predicate` line leaves the audit green and
/// `ledger primitives` is the only thing that notices.
#[test]
fn the_closed_derivation_declares_the_ten_statements_it_attributes() {
    let file = assumption("riemann.ledger");
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let declared: std::collections::BTreeSet<&str> = text
        .lines()
        .filter(|line| line.contains("kind: symbol"))
        .map(|line| line.split_whitespace().next().expect("an id"))
        .collect();
    let statements = [
        "Bound",
        "Criterion_met",
        "Deduction",
        "Enough",
        "Long",
        "One_sided",
        "Rh",
        "Short",
        "Twist_free",
        "Zero_density",
    ];
    assert_eq!(
        declared,
        statements.into_iter().collect(),
        "the closed derivation declares the ten statements it names: {text}"
    );
}

/// The statements file declares the three symbols its four defs read and the three predicates that
/// stand in for the character quantifier. `check` accepts an undeclared name in statement position,
/// so only `primitives` notices a deleted declaration line.
#[test]
fn the_statements_declare_the_symbols_and_predicates_they_read() {
    let file = assumption("lean/Statements.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.ends_with("10 checked, 0 refused\n"),
        "four defs and six declared symbols: {text}"
    );
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let declared: std::collections::BTreeSet<&str> = text
        .lines()
        .filter(|line| line.contains("kind: symbol"))
        .map(|line| line.split_whitespace().next().expect("an id"))
        .collect();
    let statements = [
        "DirichletL",
        "PrimitiveCharacter",
        "PrincipalCharacter",
        "Re",
        "TrivialZero",
        "riemannZeta",
    ];
    assert_eq!(
        declared,
        statements.into_iter().collect(),
        "the statements declare what they read: {text}"
    );
}

/// The five entry theorems are five imports and nothing else: no proof, no premise, and an audit
/// line that names each one under the system it comes from. A sixth lemma relating them would need a
/// formula linking the five predicates, and no such formula is in this language.
#[test]
fn the_five_entry_theorems_are_five_imports() {
    let file = assumption("lean/Main.ledger");
    let (code, text) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.ends_with("10 checked, 0 refused\n"), "{text}");
    let names = [
        "riemannHypothesis",
        "riemannZeta_eq_zero_re",
        "LFunction_ne_zero_of_half_lt_re",
        "LFunction_eq_zero_re",
        "LFunction_eq_zero_re_of_isPrimitive",
    ];
    for name in names {
        let line = format!("audit lemma {name}: backend: check, imported: 1 (lean {name})\n");
        assert!(text.contains(&line), "{name} is audited as itself: {text}");
    }
    let (code, text) = run(&["primitives", &file]);
    assert_eq!(code, 0, "{text}");
    let imported: std::collections::BTreeSet<&str> = text
        .lines()
        .filter(|line| line.contains("kind: imported"))
        .map(|line| line.split_whitespace().next().expect("an id"))
        .collect();
    assert_eq!(
        imported,
        names.into_iter().collect(),
        "five imports and no sixth: {text}"
    );
}

/// The closed derivation's trust: the ten imports it attributes, and no built-in primitive and no
/// premise of its own. `--audit=full` names all ten, grouped by the system each `source:` names, and
/// the summary counts the same ten, so the counts never stand for fewer names than the full line has.
#[test]
fn the_closed_derivation_names_its_ten_attributions() {
    let file = assumption("riemann.ledger");
    let (code, summary) = run(&["check", "--audit", &file]);
    assert_eq!(code, 0, "{summary}");
    assert!(summary.contains("0 refused"), "{summary}");
    let (code, full) = run(&["check", "--audit=full", &file]);
    assert_eq!(code, 0, "{full}");
    let line = full
        .lines()
        .find(|line| line.contains("audit lemma Riemann_hypothesis: "))
        .unwrap_or_else(|| panic!("the closed derivation is audited: {full}"));
    assert!(!line.contains("given: "), "{full}");
    assert_eq!(
        line.rsplit_once("Riemann_hypothesis: ")
            .expect("the audit names the lemma before its imports")
            .1,
        "backend: check, imported: 10 (lean Landau_criterion, Theorem_A, Theorem_B, Theorem_C, \
         Zero_density_estimate; paper Criterion_hypotheses_from_twist_and_bound, \
         Hypothesis_from_one_sided, Main_inequality_from_ABC, One_sided_bound_from_M, \
         Twist_from_zero_density)",
        "the closed derivation attributes ten facts and nothing else: {full}"
    );
    let named: std::collections::BTreeSet<&str> = line
        .rsplit_once(", imported: 10 (")
        .expect("the full line counts then names")
        .1
        .trim_end_matches(')')
        .split("; ")
        .flat_map(|group| {
            group
                .split_once(' ')
                .expect("a system then its names")
                .1
                .split(", ")
        })
        .collect();
    let attributed = [
        "Criterion_hypotheses_from_twist_and_bound",
        "Hypothesis_from_one_sided",
        "Landau_criterion",
        "Main_inequality_from_ABC",
        "One_sided_bound_from_M",
        "Theorem_A",
        "Theorem_B",
        "Theorem_C",
        "Twist_from_zero_density",
        "Zero_density_estimate",
    ];
    assert_eq!(
        named,
        attributed.into_iter().collect(),
        "the full line names the ten imports it counts: {full}"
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
