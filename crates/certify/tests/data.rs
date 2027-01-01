//! A datatype's Lean side: the `inductive` a declaration writes, its four laws, and the `from:` clause
//! that names a Lean inductive this emission does not write itself.

use std::path::{Path, PathBuf};

use certify::{Failure, Request, run};

/// A scratch directory that removes itself, so a failed test leaves nothing behind.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path = std::env::temp_dir().join(format!("ledger-data-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("a scratch directory");
        }
        std::fs::write(&path, text).expect("a scratch file");
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn emit(roots: &[PathBuf], out: &Path) -> Result<certify::Report, Failure> {
    run(&Request {
        roots,
        out: Some(out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
}

/// The library, so a fixture installed as `std/tree.ledger` is one module of the tree it cites.
fn library() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std")
        .display()
        .to_string()
}

/// Every `.ledger` file below a directory, so a copy of the library is one call.
fn copy_tree(source: &Path, target: &Path) {
    std::fs::create_dir_all(target).expect("a scratch directory");
    for entry in std::fs::read_dir(source).expect("the library is read") {
        let entry = entry.expect("a readable entry").path();
        let destination = target.join(entry.file_name().expect("a file name"));
        if entry.is_dir() {
            copy_tree(&entry, &destination);
        } else {
            std::fs::copy(&entry, &destination).expect("a library file copies");
        }
    }
}

/// The acceptance file, installed as `std/<stem>.ledger` beside a copy of the library: its own
/// declarations are the `use` lines and the one `data` line.
fn installed_as(scratch: &Scratch, fixture: &str, stem: &str) -> PathBuf {
    let acceptance = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data")
        .join(fixture);
    installed_path(scratch, &acceptance, stem)
}

/// A fixture under `tests/` installed as `std/<stem>.ledger` beside a copy of the library.
fn installed_fixture(scratch: &Scratch, fixture: &str, stem: &str) -> PathBuf {
    let acceptance = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests")
        .join(fixture);
    installed_path(scratch, &acceptance, stem)
}

fn installed_path(scratch: &Scratch, acceptance: &Path, stem: &str) -> PathBuf {
    let root = scratch.join("std");
    copy_tree(Path::new(&library()), &root);
    std::fs::copy(acceptance, root.join(format!("{stem}.ledger")))
        .expect("the acceptance file is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str(&format!("\nmod {stem};\n"));
    std::fs::write(&main, text).expect("the root is written");
    main
}

/// The acceptance file, installed as `std/tree.ledger`.
fn installed(scratch: &Scratch) -> PathBuf {
    installed_as(scratch, "generated_tree.ledger", "tree")
}

/// The emitted tree with Lean behind it, so a test asserts what Lean accepted and not what the
/// emitter wrote.
fn certified(scratch: &Scratch, fixture: &str, stem: &str) -> (certify::Report, String) {
    let main = installed_as(scratch, fixture, stem);
    certified_main(scratch, main, stem)
}

/// The same with a fixture from anywhere under `tests/`.
fn certified_fixture(scratch: &Scratch, fixture: &str, stem: &str) -> (certify::Report, String) {
    let main = installed_fixture(scratch, fixture, stem);
    certified_main(scratch, main, stem)
}

/// A fixture built directly from `tests/data` with Lean behind it: the fixture's own module and
/// the prelude, without copying the library it does not use.
fn certified_direct(scratch: &Scratch, fixture: &str, stem: &str) -> (certify::Report, String) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data")
        .join(fixture);
    let out = scratch.join("lean");
    let report = run(&Request {
        roots: &[root],
        out: Some(&out),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module =
        std::fs::read_to_string(out.join(format!("{stem}.lean"))).expect("the module is written");
    (report, module)
}

fn certified_main(scratch: &Scratch, main: PathBuf, stem: &str) -> (certify::Report, String) {
    let report = run(&Request {
        roots: &[main],
        out: Some(&scratch.join("lean")),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module = std::fs::read_to_string(scratch.join("lean").join(format!("{stem}.lean")))
        .expect("the module is written");
    (report, module)
}

/// A declaration emits Lean's own `inductive`, so the sort is a type and not a coding of one: a
/// parameter is a type parameter, and a recursive field and a payload are the type and the
/// parameter. Lean accepts the module, which is what builds and checks the recursor.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_emitted_inductive_builds_for_a_two_constructor_datatype_with_a_parameter() {
    let scratch = Scratch::new("inductive-unary");
    let (_, module) = certified(&scratch, "generated_list.ledger", "chain");
    for line in [
        "inductive Chain (A : Type) where\n",
        "  | stop : Chain A\n",
        "  | step : Chain A → A → Chain A\n",
        "theorem Chain_step_injective",
        "theorem Chain_stop_step_apart",
        "theorem Chain_cases {A : Type} (u : Chain A) : u = Chain.stop ∨ ",
        "(∃ (f0 : Chain A) (f1 : A), u = Chain.step f0 f1)",
        "theorem Chain_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The same at three fields: every field is typed by the sort the clause names, so the three-field
/// node is the type twice and the parameter once, and Lean accepts the declaration.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_emitted_inductive_builds_for_a_three_field_datatype() {
    let scratch = Scratch::new("inductive-binary");
    let (_, module) = certified(&scratch, "generated_tree.ledger", "tree");
    for line in [
        "inductive Tree (A : Type) where\n",
        "  | leaf : Tree A\n",
        "  | node : Tree A → A → Tree A → Tree A\n",
        "theorem Tree_node_injective (f0 : Tree A) (f1 : A) (f2 : Tree A) (g0 : Tree A) (g1 : A) \
         (g2 : Tree A)",
        "theorem Tree_leaf_node_apart",
        "theorem Tree_cases {A : Type} (u : Tree A) : u = Tree.leaf ∨ ",
        "(∃ (f0 : Tree A) (f1 : A) (f2 : Tree A), u = Tree.node f0 f1 f2)",
        "theorem Tree_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}

/// The principle the declaration emits states what Lean's recursor states: one given per clause, at
/// the recursive fields' own `P`, and the conclusion `all u, P u`, which the recursor's application
/// checks.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_emitted_principle_states_the_recursor() {
    let scratch = Scratch::new("inductive-principle");
    let (_, module) = certified(&scratch, "generated_tree.ledger", "tree");
    let statement = "theorem Tree_principle {A : Type} {P : Tree A → Prop} (h_leaf : P (Tree.leaf)) \
                     (h_node : ∀ (x0 : Tree A) (x1 : A) (x2 : Tree A), P x0 → P x2 → \
                     P (Tree.node x0 x1 x2)) : ∀ u, P u := by\n  \
                     exact Tree.rec h_leaf (fun x0 x1 x2 ih0 ih2 => h_node x0 x1 x2 ih0 ih2)\n";
    assert!(
        module.contains(statement),
        "the principle is not the recursor at the declaration's givens: {module}"
    );
}

/// The same at four fields, three of them recursive: arity is the declaration's and not an
/// encoding's, so the `inductive` is written at every field and Lean accepts the recursor.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_emitted_inductive_builds_for_a_four_field_datatype() {
    let scratch = Scratch::new("inductive-tern");
    let (_, module) = certified(&scratch, "generated_tern.ledger", "tern");
    for line in [
        "inductive Tern (A : Type) where\n",
        "  | tip : Tern A\n",
        "  | fork : Tern A → A → Tern A → Tern A → Tern A\n",
        "theorem Tern_fork_injective (f0 : Tern A) (f1 : A) (f2 : Tern A) (f3 : Tern A) (g0 : Tern \
         A) (g1 : A) (g2 : Tern A) (g3 : Tern A)",
        "theorem Tern_tip_fork_apart",
        "theorem Tern_cases {A : Type} (u : Tern A)",
        "theorem Tern_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}

/// The declaration emits: one `inductive` and its four laws, and no lemma the file did not write, so
/// what Lean checks is the declaration's own reading.
#[test]
fn a_declaration_emits_its_inductive_and_its_four_laws() {
    let scratch = Scratch::new("declaration");
    let main = installed(&scratch);
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the acceptance file emits");
    let module = std::fs::read_to_string(out.join("tree.lean")).expect("the module is written");
    assert_eq!(
        module.matches("\ntheorem ").count(),
        4,
        "one injectivity, one apartness, one case split and one principle: {module}"
    );
    for law in [
        "theorem Tree_node_injective",
        "theorem Tree_leaf_node_apart",
        "theorem Tree_cases",
        "theorem Tree_principle",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// Arity is the declaration's, so the four-field shape emits its one `inductive` and one step per law:
/// no block is written per shape, and no width is read.
#[test]
fn a_declaration_of_four_fields_emits_its_inductive_and_its_four_laws() {
    let scratch = Scratch::new("declaration-tern");
    let main = installed_as(&scratch, "generated_tern.ledger", "tern");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the four-field declaration emits");
    let module = std::fs::read_to_string(out.join("tern.lean")).expect("the module is written");
    assert!(
        module.contains(
            "inductive Tern (A : Type) where\n  | tip : Tern A\n  | fork : Tern A → A → Tern A → \
             Tern A → Tern A\n"
        ),
        "{module}"
    );
    assert_eq!(
        module.matches("\ntheorem ").count(),
        4,
        "one injectivity, one apartness, one case split and one principle: {module}"
    );
    for law in [
        "theorem Tern_fork_injective",
        "theorem Tern_tip_fork_apart",
        "theorem Tern_cases",
        "theorem Tern_principle",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// A `from:` clause naming another system is no inductive this emission can write, and it refuses
/// before the block does: the clause is read first, so the reason names the clause and not a citation.
#[test]
fn a_from_clause_of_another_system_is_refused_before_the_block() {
    let scratch = Scratch::new("from");
    let file = scratch.write(
        "tree.ledger",
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A)) from: coq:Tree\n",
    );
    let failure = emit(&[file], &scratch.join("lean")).expect_err("only `lean` is written");
    let reason = failure.message();
    assert!(reason.starts_with("Tree: "), "{reason}");
    assert!(reason.contains("`from: coq:Tree`"), "{reason}");
    assert!(reason.contains("only `lean` is written"), "{reason}");
}

/// The declaration the plan names, in a file by itself: Lean's own `inductive` is written inside the
/// `Datatype` namespace, so `nil` and `cons` are `List`'s constructors there and the module builds.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_named_list_declaration_builds_in_lean() {
    let scratch = Scratch::new("named-list");
    let file = scratch.write("list.ledger", "data List(A) = nil | cons(A, List(A))\n");
    let out = scratch.join("lean");
    run(&Request {
        roots: &[file],
        out: Some(&out),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module = std::fs::read_to_string(out.join("list.lean")).expect("the module is written");
    for line in [
        "inductive List (A : Type) where\n",
        "  | nil : List A\n",
        "  | cons : A → List A → List A\n",
        "theorem List_cons_injective",
        "theorem List_nil_cons_apart",
        "theorem List_cases {A : Type} (u : List A) : u = List.nil ∨ ",
        "(∃ (f0 : A) (f1 : List A), u = List.cons f0 f1)",
        "theorem List_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// A relation whose one clause carries no recursive premise: Lean promotes the columns to
/// parameters of the inductive, so the emission pins the promotion off and the recursor keeps the
/// tuple's arity — the statement `relation_induction` writes.
#[test]
fn a_relation_with_one_clause_emits_its_columns_as_indices() {
    let scratch = Scratch::new("relation-single");
    let main = installed_as(&scratch, "relation_single_clause.ledger", "single");
    emit(&[main], &scratch.join("lean")).expect("the fixture emits");
    let module = std::fs::read_to_string(scratch.join("lean").join("single.lean"))
        .expect("the module is written");
    for line in [
        "set_option inductive.autoPromoteIndices false in\ninductive Single ",
        "| mk : ∀ (xs : data.list.Datatype.List ",
        "(motive := fun x y _ => R x y)",
        "(fun xs ys h0 => h2 xs (by simp) ys (by simp) h0)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}

/// The same emission with Lean behind it: the recursor at the relation's full tuple arity checks.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_relation_principle_of_a_one_clause_relation_builds_in_lean() {
    let scratch = Scratch::new("relation-single-lean");
    let (_, module) = certified(&scratch, "relation_single_clause.ledger", "single");
    assert!(
        module.contains("theorem Single_holds"),
        "the principle's proof is not emitted: {module}"
    );
}

/// A relation over the declared `Seq`'s columns: `all xs in Seq T` writes a typed binder, so the
/// principle's case takes the column alone and its arguments carry no membership proof.
#[test]
fn a_relation_over_sequences_emits_its_cases_at_the_typed_binder() {
    let scratch = Scratch::new("relation-seq");
    let main = installed_as(&scratch, "relation_sequence_column.ledger", "seqrel");
    emit(&[main], &scratch.join("lean")).expect("the fixture emits");
    let module = std::fs::read_to_string(scratch.join("lean").join("seqrel.lean"))
        .expect("the module is written");
    for line in [
        "(motive := fun a b _ => Datatype.Near R a b)",
        "(fun x xs ys h0 h1 ih0 => h2 x (by simp) xs ys h0 ih0)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}

/// The same with Lean behind it: the principle at a `Seq`-column relation checks.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_relation_principle_over_sequences_builds_in_lean() {
    let scratch = Scratch::new("relation-seq-lean");
    let (_, module) = certified(&scratch, "relation_sequence_column.ledger", "seqrel");
    assert!(module.contains("theorem Near_refl"), "{module}");
}

/// A quotient declaration emits Lean's own `Quot`, a `Setoid` whose three fields are the checked
/// obligation theorems, the class map as `Quot.mk`, the representative as `Quot.out`, and the two law
/// theorems. The lift rule emits a proof that uses `Quot.lift`.
#[test]
fn a_quotient_emits_quot_and_the_checked_setoid() {
    let scratch = Scratch::new("quotient-emit");
    let main = installed_as(&scratch, "quotient_sort.ledger", "quotient_sort");
    emit(&[main], &scratch.join("lean")).expect("the quotient fixture emits");
    let module = std::fs::read_to_string(scratch.join("lean").join("quotient_sort.lean"))
        .expect("the module is written");
    for line in [
        "def BitMod_setoid : Setoid Datatype.Bit where",
        "r := fun a b => Datatype.Same a b",
        "refl := fun a => Same_refl_law a (by simp)",
        "abbrev BitMod : Type := Quot BitMod_setoid.r",
        "def Bit_q (a : Datatype.Bit) : BitMod := Quot.mk BitMod_setoid.r a",
        "theorem BitMod_q_eq (a b : Datatype.Bit)",
        "Quotient.exact h",
        "Quot.sound h",
        "noncomputable def BitMod_rep (c : BitMod) : Datatype.Bit := Quot.out c",
        "theorem BitMod_rep_eq (c : BitMod) : Bit_q (BitMod_rep c) = c := Quot.out_eq c",
        "Quot.lift f (fun x y hxy =>",
        "theorem Lifted_identity",
        "theorem Bit_rep_member",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The same with Lean behind it: the quotient declaration and its lift rule build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_declaration_and_its_lift_rule_build_in_lean() {
    let scratch = Scratch::new("quotient-lean");
    let (_, module) = certified(&scratch, "quotient_sort.ledger", "quotient_sort");
    for line in [
        "abbrev BitMod : Type := Quot BitMod_setoid.r",
        "theorem BitMod_q_eq",
        "noncomputable def BitMod_rep",
        "theorem BitMod_rep_eq",
        "Quot.lift f",
        "theorem Lifted_identity",
        "theorem Bit_rep_member",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}

/// A quotient declaration that states a canonical form emits the predicate, the canonical
/// representative, and the two generated laws `Q_rep_canon` and `Q_canon_rep`.
#[test]
fn a_quotient_with_a_canonical_form_emits_the_canonical_representative() {
    let scratch = Scratch::new("quotient-canon-emit");
    let main = installed_as(&scratch, "quotient_canon.ledger", "quotient_canon");
    emit(&[main], &scratch.join("lean")).expect("the canonical-form quotient fixture emits");
    let module = std::fs::read_to_string(scratch.join("lean").join("quotient_canon.lean"))
        .expect("the module is written");
    for line in [
        "def BitQuot_canon (x : Datatype.Bit) : Prop := x = Datatype.Bit.zero",
        "theorem BitQuot_rep_class_canon (c : BitQuot) : ∃ b, BitQuot_canon b ∧ BitQuot_q b = c := by",
        "obtain ⟨b, _, hb, hR⟩ := CanonBit_exists (Quot.out c) (by simp)",
        "(Quot.sound (r := BitQuot_setoid.r) hR).symm.trans (Quot.out_eq c)",
        "noncomputable def BitQuot_rep (c : BitQuot) : Datatype.Bit := Classical.choose (BitQuot_rep_class_canon c)",
        "theorem BitQuot_rep_canon (c : BitQuot) : BitQuot_canon (BitQuot_rep c) :=",
        "theorem BitQuot_canon_rep (a : Datatype.Bit) (h : BitQuot_canon a) : BitQuot_rep (BitQuot_q a) = a :=",
        "CanonBit_unique (BitQuot_rep (BitQuot_q a)) (by simp) a (by simp)",
        "Quotient.exact (BitQuot_rep_eq (BitQuot_q a))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("opaque "), "{module}");
}

/// The same with Lean behind it: the canonical-form quotient and its two generated laws build under
/// the pin, so the canonical representative is Lean's own `Quot.out`/`Quot.sound`/`Quotient.exact`
/// and the two checked obligations, with no axiom, `sorry` or `opaque` written.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_with_a_canonical_form_builds_in_lean() {
    let scratch = Scratch::new("quotient-canon-lean");
    let (_, module) = certified(&scratch, "quotient_canon.ledger", "quotient_canon");
    for line in [
        "def BitQuot_canon (x : Datatype.Bit) : Prop",
        "noncomputable def BitQuot_rep",
        "theorem BitQuot_rep_canon",
        "theorem BitQuot_canon_rep",
        "theorem BitQuot_rep_canon_fact",
        "theorem BitQuot_canon_rep_fact",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}

/// A mutual declaration emits one Lean `mutual inductive` block, each sort's laws, the joint
/// principle carrying both motives, and mutual definitions in Lean's `mutual … end`.
#[test]
fn a_mutual_declaration_emits_its_joint_principle_and_mutual_definitions() {
    let scratch = Scratch::new("mutual-emit");
    let main = installed_as(&scratch, "mutual_even_odd.ledger", "mutual_even_odd");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the mutual fixture emits");
    let module =
        std::fs::read_to_string(out.join("mutual_even_odd.lean")).expect("the module is written");
    for line in [
        "mutual\ninductive Even where\n",
        "  | succ : Odd → Even\ninductive Odd where\n",
        "theorem Even_principle",
        "theorem Odd_principle",
        "theorem Even_Odd_principle",
        "{P0 : Even → Prop} {P1 : Odd → Prop}",
        "(∀ u, P0 u) ∧ (∀ u, P1 u)",
        "Even.rec (motive_1 := P0) (motive_2 := P1)",
        "Odd.rec (motive_1 := P0) (motive_2 := P1)",
        "mutual\ndef CountEven",
        "def CountOdd",
        "| Datatype.Even.succ o => ((1 : ℤ) + CountOdd o)",
        "| Datatype.Odd.succ e => ((1 : ℤ) + CountEven e)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The mutual declaration and its definitions with Lean behind it: the mutual inductives, both
/// motives of the recursor and the structural mutual recursion all build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_mutual_declaration_and_definitions_build_in_lean() {
    let scratch = Scratch::new("mutual-lean");
    let (_, module) = certified(&scratch, "mutual_even_odd.ledger", "mutual_even_odd");
    for line in [
        "mutual\ninductive Even where",
        "inductive Odd where",
        "theorem Even_Odd_principle",
        "mutual\ndef CountEven",
        "def CountOdd",
        "theorem CountEven_succ",
        "theorem CountOdd_succ",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A mutual block of indexed families emits Lean's mutual indexed inductives, each sort's laws and
/// indexed principle, the joint principle carrying both indexed motives, and the structural mutual
/// definitions over the pair.
#[test]
fn a_mutual_indexed_block_emits_its_indexed_inductives_laws_and_joint_principle() {
    let scratch = Scratch::new("mutual-indexed-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/mutual_indexed.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the mutual indexed fixture emits");
    let module =
        std::fs::read_to_string(out.join("mutual_indexed.lean")).expect("the module is written");
    for line in [
        "mutual\ninductive Even (A : Type) : Nat → Type where\n",
        "  | ezero : Even A Nat.zero\n",
        "  | esucc : {k : Nat} → Odd A k → Even A (Nat.succ k)\n",
        "inductive Odd (A : Type) : Nat → Type where\n",
        "  | osucc : {k : Nat} → Even A k → Odd A (Nat.succ k)\n",
        "theorem Even_esucc_injective {A : Type} {k : Nat}",
        "theorem Even_ezero_esucc_apart {A : Type} {k : Nat}",
        "theorem Odd_osucc_injective {A : Type} {k : Nat}",
        "theorem Even_principle {A : Type} {P : («idx0» : Nat) → Even A «idx0» → Prop}",
        "theorem Odd_principle {A : Type} {P : («idx0» : Nat) → Odd A «idx0» → Prop}",
        "theorem Even_Odd_principle {A : Type} {P0 : («idx0» : Nat) → Even A «idx0» → Prop} {P1 : («idx0» : Nat) → Odd A «idx0» → Prop}",
        "(h_Even_esucc : ∀ {k : Nat} (x0 : Odd A k), P1 k x0 → P0 (Nat.succ k) (Even.esucc x0 : Even A (Nat.succ k)))",
        "(h_Odd_osucc : ∀ {k : Nat} (x0 : Even A k), P0 k x0 → P1 (Nat.succ k) (Odd.osucc x0 : Odd A (Nat.succ k)))",
        "mutual\ndef CountEven",
        "def CountOdd",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(module.contains("theorem Even_count"), "{module}");
    assert!(module.contains("theorem Odd_count"), "{module}");
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The mutual indexed block builds under the pin: Lean's mutual indexed inductives, the joint
/// indexed recursor and both structural definitions typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_mutual_indexed_families_build_in_lean() {
    let scratch = Scratch::new("mutual-indexed-lean");
    let (_, module) = certified_direct(&scratch, "mutual_indexed.ledger", "mutual_indexed");
    for line in [
        "mutual\ninductive Even (A : Type) : Nat → Type where",
        "inductive Odd (A : Type) : Nat → Type where",
        "theorem Even_Odd_principle",
        "mutual\ndef CountEven",
        "def CountOdd",
        "theorem Even_count",
        "theorem Odd_count",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A mutual block whose definitions state one shared measure emits Lean's `mutual … end` with each
/// definition's `termination_by` and `decreasing_by`, the scalar and the lexicographic tuple forms.
#[test]
fn a_mutual_measure_block_emits_its_shared_termination() {
    let scratch = Scratch::new("mutual-measure-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/mutual_measure.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the mutual measure fixture emits");
    let module =
        std::fs::read_to_string(out.join("mutual_measure.lean")).expect("the module is written");
    for line in [
        "mutual\ndef A",
        "def B",
        "termination_by (k).toNat",
        "all_goals (first | omega | (rw [Int.toNat_lt_toNat (by omega)]; omega))",
        "mutual\ndef C",
        "def D",
        "termination_by ((k).toNat, (j).toNat)",
        "all_goals (first | (simp_wf; omega) | (simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The same mutual measure block with Lean behind it: `mutual … end` with per-definition termination
/// is accepted, and both equation lemmas build.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_mutual_measure_fixture_builds_in_lean() {
    let scratch = Scratch::new("mutual-measure-lean");
    let (_, module) = certified(&scratch, "mutual_measure.ledger", "mutual_measure");
    for line in [
        "mutual\ndef A",
        "def B",
        "termination_by (k).toNat",
        "mutual\ndef C",
        "def D",
        "termination_by ((k).toNat, (j).toNat)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A nested declaration emits Lean's own nested `inductive`, and the principle is its recursor at one
/// auxiliary motive per container level — "every entry satisfies `P`", the filtered container being
/// the container — beside the four laws.
#[test]
fn a_nested_declaration_emits_its_inductive_and_its_four_laws_at_the_container() {
    let scratch = Scratch::new("nested-rose");
    let main = installed_as(&scratch, "nested_rose.ledger", "nested_rose");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the nested fixture emits");
    let module =
        std::fs::read_to_string(out.join("nested_rose.lean")).expect("the module is written");
    for line in [
        "inductive Rose (A : Type) where\n  | leaf : A → Rose A\n  | rose : A → _root_.List (Rose A) \
         → Rose A\n",
        "inductive Deep (A : Type) where\n  | deep : A → _root_.List (_root_.List (Deep A)) → Deep A\n",
        "theorem Rose_leaf_injective",
        "theorem Rose_leaf_rose_apart",
        "theorem Rose_cases {A : Type} (u : Rose A) : (∃ (f0 : A), u = Rose.leaf f0)",
        "(f1 : _root_.List (Rose A)), u = Rose.rose f0 f1",
        "(h_rose : ∀ (x0 : A) (x1 : _root_.List (Rose A)), Ledger.filter x1 (fun e0 => P e0) = x1 →",
        "P (Rose.rose x0 x1)) : ∀ u, P u := by\n  intro u\n",
        "refine Rose.rec (motive_2 := fun v0 => Ledger.filter v0 (fun e1 => P e1) = v0)",
        "refine Deep.rec (motive_2 := fun v0 => Ledger.filter v0 (fun e1 => Ledger.filter e1",
        "(motive_3 := fun v1 => Ledger.filter v1 (fun e2 => P e2) = v1)",
        "def Count {α",
        "def Crown {α",
        "| Datatype.Rose.rose a s => a",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// A nested declaration through a declared container emits Lean's nested `inductive` whose
/// recursor takes one auxiliary motive per container level, driven by the container's own induction
/// at the field — the least set its constructors generate under the motive.
#[test]
fn a_nested_declaration_through_a_declared_container_emits_the_auxiliary_motive() {
    let scratch = Scratch::new("nested-bag");
    let main = installed_as(&scratch, "nested_bag.ledger", "nested_bag");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the nested bag fixture emits");
    let module =
        std::fs::read_to_string(out.join("nested_bag.lean")).expect("the module is written");
    for line in [
        "inductive Bag (A : Type) where\n  | empty : Bag A\n  | add : A → Bag A → Bag A\n",
        "inductive Nest (A : Type) where\n  | nest : A → Bag (Nest A) → Nest A\n",
        "inductive Wrap (A : Type) where\n  | wrap : A → Wrap A\n",
        "inductive Stick (A : Type) where\n  | stick : A → Wrap (Stick A) → Stick A\n",
        "theorem Nest_principle",
        "refine Nest.rec (motive_2 := fun v0 => ∀ S, S ∈",
        "(Set.univ : Set (Bag (Nest A)))",
        "refine Stick.rec (motive_2 := fun v0 => ∀ S, S ∈",
        "(Set.univ : Set (Wrap (Stick A)))",
        "theorem Nest_nest_exists",
        "theorem Stick_stick_exists",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// A nested declaration through a declared container with more than one parameter emits Lean's
/// nested `inductive`, its auxiliary motive at the instantiated container, the field's own
/// container induction, and the nested pattern of the structural definition.
#[test]
fn a_nested_declaration_through_a_multi_parameter_container_emits_the_auxiliary_motive() {
    let scratch = Scratch::new("nested-multi-container");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/nested_multi_container.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the nested multi-container fixture emits");
    let module = std::fs::read_to_string(out.join("nested_multi_container.lean"))
        .expect("the module is written");
    for line in [
        "inductive Two (A : Type) (B : Type) where\n  | two : A → B → Two A B\n",
        "inductive Tree (A : Type) where\n  | leaf : Tree A\n  | node : Two (Tree A) A → Tree A\n",
        "theorem Tree_principle",
        "(Set.univ : Set (Two (Tree A) A))",
        "(∀ b0, b0 ∈ (Set.univ : Set (Tree A)) → (∀ b1, b1 ∈ (Set.univ : Set (A)) → ((P b0) → (Two.two b0 b1 ∈ S))))",
        "refine Tree.rec (motive_2 := fun v0 => ∀ S, S ∈ 𝒫 (Set.univ : Set (Two (Tree A) A))",
        "(fun b0 b1 i0 => by intro S hS hclosed; exact hclosed b0 (by simp) b1 (by simp) i0)",
        "def Count {α",
        "| Datatype.Tree.node (Datatype.Two.two ts a) => ((1 : ℤ) + Count ts)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The same with Lean behind it: the multi-parameter container's nested inductive, its auxiliary
/// motive, the laws and the structural definition build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_nested_declaration_through_a_multi_parameter_container_builds_in_lean() {
    let scratch = Scratch::new("nested-multi-container-lean");
    let (_, module) = certified_direct(
        &scratch,
        "nested_multi_container.ledger",
        "nested_multi_container",
    );
    for line in [
        "theorem Tree_principle",
        "theorem Tree_leaf_or_node",
        "def Count",
        "theorem Count_node",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A fold term emits a sequence's `List.foldr` and a declared container's recursive helper (or a
/// local recursive let in a definition arm), and its equation theorem is the reduced fold.
#[test]
fn a_fold_term_emits_a_fold_over_the_container() {
    let scratch = Scratch::new("nested-size-emit");
    let main = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/nested_size.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the fold fixture emits");
    let module =
        std::fs::read_to_string(out.join("nested_size.lean")).expect("the module is written");
    for line in [
        "def Bag_fold {A : Type} {R : Type} (e : R) (f : A → R → R)",
        "def Size {α",
        "List.foldr (fun «fold.0» «fold.1» => (Size «fold.0» + «fold.1»)) (0 : ℤ) s",
        "let rec «fold.",
        "theorem Size_rose",
        "theorem NestSize_nest",
        "Datatype.Bag_fold",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The fold fixture with Lean behind it: the sequence's `List.foldr`, the declared container's
/// recursive helper and a local recursive fold in a definition arm all build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_fold_term_builds_in_lean() {
    let scratch = Scratch::new("nested-size-lean");
    let main = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/nested_size.ledger");
    let report = run(&Request {
        roots: &[main],
        out: Some(&scratch.join("lean")),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let _ = report;
    let module = std::fs::read_to_string(scratch.join("lean").join("nested_size.lean"))
        .expect("the module is written");
    for line in [
        "def Bag_fold",
        "def Size",
        "def NestSize",
        "theorem Size_rose",
        "theorem NestSize_nest",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The same with Lean behind it: the nested container inductive, its auxiliary motive and the two
/// laws build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_nested_declaration_through_a_declared_container_builds_in_lean() {
    let scratch = Scratch::new("nested-bag-lean");
    let (_, module) = certified(&scratch, "nested_bag.ledger", "nested_bag");
    for line in [
        "theorem Nest_principle",
        "theorem Stick_principle",
        "theorem Nest_nest_exists",
        "theorem Stick_stick_exists",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The two-sort relation elimination: `filter_two_sorts.ledger` cites `Filter` and the relation's
/// elimination at `Seq (Set Int)` and at `Seq (Set (Set Int))`, and the emitted Lean is checked by
/// the pin rather than inspected alone.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_two_sort_filter_elimination_builds_in_lean() {
    let scratch = Scratch::new("filter-two-sorts-lean");
    let (_, module) = certified_fixture(
        &scratch,
        "generic/filter_two_sorts.ledger",
        "filter_two_sorts",
    );
    for line in [
        "theorem Filtered_int",
        "theorem Filtered_set",
        "theorem Filter_nil_at_int",
        "theorem Filter_nil_at_set",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The library's length law at two element sorts: `length_two_sorts.ledger` cites `Length_append`
/// at `Seq (Set Int)` and at `Seq (Set (Set Int))`, and the pin checks the emitted Lean rather than
/// one reading the module alone.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_two_sort_length_law_builds_in_lean() {
    let scratch = Scratch::new("length-two-sorts-lean");
    let (_, module) = certified_fixture(
        &scratch,
        "generic/length_two_sorts.ledger",
        "length_two_sorts",
    );
    for line in [
        "theorem Length_append_int (xs : List (Set ℤ))",
        "theorem Length_append_set (xs : List (Set (Set ℤ)))",
        "theorem Length_append_twice",
        "exact data.seq.Length_append (l := xs) (m := ys)",
        "exact data.seq.Length_append (l := us) (m := vs)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Two carriers in one development: the free carriers, the two-parameter sort and the relation
/// over both are polymorphic in both sorts, and the emitted Lean builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_two_carrier_fixture_builds_in_lean() {
    let scratch = Scratch::new("two-carriers-lean");
    let (_, module) = certified_fixture(&scratch, "generic/two_carriers.ledger", "two_carriers");
    for line in [
        "inductive Pair2 (A : Type) (B : Type)",
        "inductive Tag {",
        "theorem Same {",
        "theorem Same_set_int (x : Set ℤ) (y : ℤ)",
        "theorem Same_int_set (x : ℤ) (y : Set ℤ)",
        "def Pair_id {",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The same with Lean behind it: the nested inductive, the recursor at the auxiliary motives and the
/// two definitions build under the pin, so the principle's statement is one Lean checks.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_nested_declaration_builds_in_lean() {
    let scratch = Scratch::new("nested-rose-lean");
    let (_, module) = certified(&scratch, "nested_rose.ledger", "nested_rose");
    for line in [
        "theorem Rose_principle",
        "theorem Deep_principle",
        "theorem Rose_leaf_or_rose",
        "theorem Deep_deep_exists",
        "def Count",
        "def Crown",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A measure that names a definition of a declared sort: the nonnegativity stands beside the
/// definition.s equations, and `termination_by` reads the value as Lean.s `Nat` measure.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_declared_sort_measure_builds_in_lean() {
    let scratch = Scratch::new("size-measure-lean");
    let (_, module) = certified(&scratch, "size_measure.ledger", "size_measure");
    for line in [
        "termination_by (data.tree.Size t).toNat",
        "decreasing_by all_goals (first | omega | (dsimp only [data.tree.Size];",
        "termination_by (data.tree.Depth t).toNat",
        "termination_by ((data.tree.Size t).toNat, (n).toNat)",
        "def Count {α",
        "def Count_set (t : data.tree.Datatype.Tree (Set (Set ℤ))) : ℤ",
        "def Deep {α",
        "def Cut {α",
        "theorem Count_node",
        "theorem Deep_node",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The same, off Lean: the theorem the measure's emission states stands beside the definition's
/// equations, and the definition the measure descends on states its own `termination_by`.
#[test]
fn a_declared_sort_measure_emits_its_nonnegativity_beside_its_definition() {
    let scratch = Scratch::new("size-measure-emit");
    let main = installed_as(&scratch, "size_measure.ledger", "size_measure");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the tree emits");
    let tree = std::fs::read_to_string(out.join("data").join("tree.lean")).expect("the module");
    assert!(
        tree.contains(
            "theorem Size_nonneg {α122 : Type} (t : Datatype.Tree α122) : 0 ≤ Size t := by\n  \
             induction t with\n  | leaf => simp only [Size]; omega\n  \
             | node l ih_l x r ih_r => simp only [Size]; omega"
        ),
        "the measure's nonnegativity is not proved from its equations: {tree}"
    );
    assert!(
        tree.contains("def Leaves {α")
            && tree.contains(
                "termination_by (Size t).toNat\ndecreasing_by all_goals (first | omega | \
             (dsimp only [Size]; ledger_sizes Size_nonneg))"
            ),
        "the recursion on the measure is not Lean's termination: {tree}"
    );
    assert!(
        tree.contains("termination_by (data.Tree t).toNat")
            || tree.contains("termination_by (Size t).toNat"),
        "{tree}"
    );
    let module =
        std::fs::read_to_string(out.join("size_measure.lean")).expect("the module is written");
    for line in [
        "termination_by (data.tree.Size t).toNat",
        "decreasing_by all_goals (first | omega | (dsimp only [data.tree.Size]; ledger_sizes data.tree.Size_nonneg))",
        "termination_by (data.tree.Depth t).toNat",
        "decreasing_by all_goals (first | omega | (dsimp only [data.tree.Depth]; ledger_sizes data.tree.Depth_nonneg))",
        "termination_by ((data.tree.Size t).toNat, (n).toNat)",
        "((try split_ifs) <;> (first | ledger_sizes data.tree.Size_nonneg | omega))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(
        tree.contains("theorem Depth_nonneg ")
            && tree.contains("| node l ih_l x r ih_r => simp only [Depth]; split_ifs <;> omega"),
        "the Max-valued measure's nonnegativity is not proved from its equations: {tree}"
    );
}

/// A value-indexed family emits Lean's indexed `inductive Vec (A : Type) : ℤ → Type`, its
/// constructors with the `at` index equations, the injectivity/apartness/cases laws, the fibre
/// recursor principle, and the structural definition over the indexed sort.
#[test]
fn an_indexed_family_emits_its_indexed_inductive_and_laws() {
    let scratch = Scratch::new("indexed-vec-emit");
    let main = installed_as(&scratch, "indexed_vec.ledger", "indexed_vec");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the indexed fixture emits");
    let module =
        std::fs::read_to_string(out.join("indexed_vec.lean")).expect("the module is written");
    for line in [
        "inductive Vec (A : Type) : ℤ → Type where\n",
        "  | vnil : Vec A 0\n",
        "  | vcons : {k : ℤ} → A → Vec A k → Vec A (k + 1)\n",
        "theorem Vec_vcons_injective",
        "theorem Vec_vnil_vcons_apart",
        "theorem Vec_cases",
        "theorem Vec_principle",
        "def Length {α",
        "| Datatype.Vec.vnil => (0 : ℤ)",
        "| Datatype.Vec.vcons x xs => ((1 : ℤ) + Length xs)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The same with Lean behind it: the indexed inductive, its recursor principle, its laws and the
/// structural definition over the indexed sort build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_family_builds_in_lean() {
    let scratch = Scratch::new("indexed-vec-lean");
    let (_, module) = certified_direct(&scratch, "indexed_vec.ledger", "indexed_vec");
    for line in [
        "inductive Vec (A : Type) : ℤ → Type where",
        "theorem Vec_vcons_injective",
        "theorem Vec_vnil_vcons_apart",
        "theorem Vec_cases",
        "theorem Vec_principle",
        "def Length",
        "theorem Length_vcons",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Elimination at the fibre emits the index motive through the recursor, the refined `match`, the
/// indexed fold helper, and the fibre description's fallback.
#[test]
fn an_indexed_family_emits_its_fibre_elimination() {
    let scratch = Scratch::new("indexed-fibre-emit");
    let main = installed_as(&scratch, "indexed_fibre.ledger", "indexed_fibre");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the fibre fixture emits");
    let module =
        std::fs::read_to_string(out.join("indexed_fibre.lean")).expect("the module is written");
    for line in [
        "Datatype.Vec_principle (P := fun (\u{ab}fibre.index\u{bb} : \u{2124}) (v : Datatype.Vec α",
        "def Reindex {α",
        "def Vec_fold {A : Type} {R : Type} (e : R) (f : A → R → R) : {n : \u{2124}} → Vec A n → R",
        "Datatype.Vec_fold (0 : \u{2124})",
        "else (Datatype.Vec.vnil : Datatype.Vec",
        "theorem Vec_length",
        "theorem Desc_at_fibre",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The fibre elimination with Lean behind it: fibre induction, the refined match, the indexed fold
/// helper and the description at the fibre all build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_fibre_builds_in_lean() {
    let scratch = Scratch::new("indexed-fibre-lean");
    let (_, module) = certified_direct(&scratch, "indexed_fibre.ledger", "indexed_fibre");
    for line in [
        "inductive Vec (A : Type) : \u{2124} → Type where",
        "theorem Vec_principle",
        "def Vec_fold",
        "def Length",
        "def Reindex",
        "theorem Vec_length",
        "theorem Reindex_vnil",
        "theorem SumCount_self",
        "theorem Desc_at_fibre",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A value-indexed family at a declared sort emits Lean's indexed `inductive` over that sort's own
/// Lean type, its constructor-based laws, the recursor principle, and the structural definitions.
#[test]
fn an_indexed_nat_vec_emits_its_indexed_inductive_and_laws() {
    let scratch = Scratch::new("indexed-nat-vec-emit");
    let main = installed_as(&scratch, "indexed_nat_vec.ledger", "indexed_nat_vec");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the declared-sort indexed fixture emits");
    let module =
        std::fs::read_to_string(out.join("indexed_nat_vec.lean")).expect("the module is written");
    for line in [
        "inductive Vec (A : Type) : Nat → Type where\n",
        "  | vnil : Vec A Nat.zero\n",
        "  | vcons : {k : Nat} → A → Vec A k → Vec A (Nat.succ k)\n",
        "theorem Vec_vcons_injective",
        "theorem Vec_vnil_vcons_apart",
        "exact Nat_zero_succ_apart k hn",
        "theorem Vec_cases",
        "theorem Vec_principle",
        "def Length {α",
        "def Code {α",
        "theorem Code_vcons",
        "theorem Vec_code",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// A constructor whose result index introduces a fresh index variable emits Lean's indexed
/// `inductive` with the `{k : Nat}` implicit binder at `fzero`, its laws, the fibre recursor
/// principle, the structural definition, the impossible-arm `nomatch`, and the fibre lemma.
#[test]
fn a_fin_fresh_index_emits_its_indexed_inductive_and_laws() {
    let scratch = Scratch::new("fin-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/fin.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the fin fixture emits");
    let module = std::fs::read_to_string(out.join("fin.lean")).expect("the module is written");
    for line in [
        "inductive Fin (A : Type) : Nat → Type where\n",
        "  | fzero : {k : Nat} → Fin A (Nat.succ k)\n",
        "  | fsucc : {k : Nat} → Fin A k → Fin A (Nat.succ k)\n",
        "theorem Fin_fzero_injective",
        "theorem Fin_fsucc_injective",
        "theorem Fin_fzero_fsucc_apart",
        "theorem Fin_cases",
        "theorem Fin_principle",
        "(h_fzero : ∀ {k : Nat}, P (Nat.succ k) (Fin.fzero : Fin A (Nat.succ k)))",
        "def Fin_to_nat",
        "def Fin_empty",
        "nomatch v",
        "theorem Fin_fibre",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The positive-index projection omits the unreachable arm, its indexed apartness uses the index
/// sort's own disjointness and injectivity, and the nested-match forms emit Lean's own `match`.
#[test]
fn a_head_positive_index_emits_the_indexed_projection() {
    let scratch = Scratch::new("head-positive-index-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/head_positive_index.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the head fixture emits");
    let module = std::fs::read_to_string(out.join("head_positive_index.lean"))
        .expect("the module is written");
    for line in [
        "exact Nat_zero_succ_apart k (Nat_succ_injective Nat.zero (Nat.succ k) (hn))",
        "def Head {α",
        "def Take {α",
        "| Datatype.Vec.vcons x xs => x",
        "| Datatype.Nest.none x => x",
        "| Datatype.Choice.right f => (match v with | Datatype.Vec.vcons",
        "theorem Head_vcons",
        "theorem Pick_right",
        "theorem Head_match",
        "theorem Take_none",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("absurd"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The positive-index projection builds under the pin: the omitted impossible arms, the nested
/// matches and the projection equations all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_head_positive_index_builds_in_lean() {
    let scratch = Scratch::new("head-positive-index-lean");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/head_positive_index.ledger");
    let out = scratch.join("lean");
    run(&Request {
        roots: &[fixture],
        out: Some(&out),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module = std::fs::read_to_string(out.join("head_positive_index.lean"))
        .expect("the module is written");
    for line in [
        "exact Nat_zero_succ_apart k (Nat_succ_injective Nat.zero (Nat.succ k) (hn))",
        "def Head",
        "def Take",
        "def Pick",
        "theorem Head_vcons",
        "theorem Pick_right",
        "theorem Head_match",
        "theorem Take_none",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The declared-sort indexed family builds under the pin: the indexed inductive over the declared
/// sort, its laws and recursor, its structural definitions and the fibre lemma all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_nat_vec_builds_in_lean() {
    let scratch = Scratch::new("indexed-nat-vec-lean");
    let (_, module) = certified_direct(&scratch, "indexed_nat_vec.ledger", "indexed_nat_vec");
    for line in [
        "inductive Vec (A : Type) : Nat → Type where",
        "theorem Vec_vcons_injective",
        "theorem Vec_vnil_vcons_apart",
        "theorem Vec_cases",
        "theorem Vec_principle",
        "def Length",
        "def Code",
        "theorem Vec_code",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A numeral at a declared-sort index emits the index sort's constructor chain in the field sort,
/// constraint, statement, definition signature and indexed-family term application.
#[test]
fn an_index_numeral_emits_its_declared_sort_chain() {
    let scratch = Scratch::new("index-numeral-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/index_numeral.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the index numeral fixture emits");
    let module =
        std::fs::read_to_string(out.join("index_numeral.lean")).expect("the module is written");
    for line in [
        "inductive Three (A : Type) : Nat → Type where\n",
        "  | three : Three A (Nat.succ (Nat.succ (Nat.succ Nat.zero)))\n",
        "inductive Box (A : Type) where\n",
        "  | box : Vec A (Nat.succ (Nat.succ (Nat.succ Nat.zero))) → Box A\n",
        "theorem Vec_three_self",
        "Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero))",
        "theorem Box_box_self",
        "def Unbox",
        "theorem Three_self",
        "theorem Vec_three_some",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The numeral-at-index fixture builds under the pin: the constructor chain is accepted at the
/// declared sort in the inductive field, the statement binder and the definition signature.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_index_numeral_builds_in_lean() {
    let scratch = Scratch::new("index-numeral-lean");
    let (_, module) = certified_direct(&scratch, "index_numeral.ledger", "index_numeral");
    for line in [
        "inductive Three (A : Type) : Nat → Type where",
        "| three : Three A (Nat.succ (Nat.succ (Nat.succ Nat.zero)))",
        "inductive Box (A : Type) where",
        "| box : Vec A (Nat.succ (Nat.succ (Nat.succ Nat.zero))) → Box A",
        "theorem Vec_three_self",
        "theorem Box_box_self",
        "def Unbox",
        "theorem Three_self",
        "theorem Vec_three_some",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A sort alias emits its expansion in every position it is used: the field of `Bump` at
/// `Vec A Nat.zero`, the statement at the numeral alias with its constructor chain, the relation
/// column at the expansion, and no separate definition for the alias itself.
#[test]
fn a_sort_alias_emits_its_expansion() {
    let scratch = Scratch::new("sort-alias-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/sort_alias.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the sort alias fixture emits");
    let module =
        std::fs::read_to_string(out.join("sort_alias.lean")).expect("the module is written");
    for line in [
        "inductive Bump (A : Type) where\n",
        "  | bump : Vec A Nat.zero → Bump A\n",
        "theorem V0_self {α0 : Type} (v : Datatype.Vec α0 (Datatype.Nat.zero)) : v = v",
        "theorem V0_is_expansion {α1 : Type} (v : Datatype.Vec α1 (Datatype.Nat.zero))",
        "theorem Pair3_self",
        "Datatype.Vec α3 (Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero)))",
        "theorem Vec3_self",
        "inductive Holds",
        "Datatype.Vec α6 (Datatype.Nat.zero) → Prop where",
        "theorem Bump_field",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("abbrev V0"), "{module}");
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The sort alias fixture with Lean behind it: the inlined expansion in the field sort, first
/// theorem, definition signature, numeral-alias theorem and relation column builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_sort_alias_builds_in_lean() {
    let scratch = Scratch::new("sort-alias-lean");
    let (_, module) = certified_direct(&scratch, "sort_alias.ledger", "sort_alias");
    for line in [
        "inductive Bump (A : Type) where",
        "  | bump : Vec A Nat.zero → Bump A",
        "theorem V0_self",
        "theorem V0_is_expansion",
        "theorem Pair3_self",
        "theorem Vec3_self",
        "inductive Holds",
        "theorem Bump_field",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A constructor-introduced fresh `Int` index variable emits `inductive Step : ℤ → Type` and
/// `inductive Window : ℤ → Type` with fresh implicit index arguments, their laws and principles,
/// explicit solved arguments at concrete indices, match refinement and fibre induction.
#[test]
fn an_int_fresh_index_emits_its_indexed_inductives_and_laws() {
    let scratch = Scratch::new("int-fresh-index-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/int_fresh_index.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the int fresh index fixture emits");
    let module =
        std::fs::read_to_string(out.join("int_fresh_index.lean")).expect("the module is written");
    for line in [
        "inductive Step : ℤ → Type where\n",
        "  | here : {k : ℤ} → Step (k * 2)\n",
        "  | next : {k : ℤ} → Step k → Step (k + 1)\n",
        "inductive Window : ℤ → Type where\n",
        "  | win : {k : ℤ} → Window (k + k)\n",
        "theorem Step_here_injective",
        "theorem Step_next_injective",
        "theorem Step_here_next_apart",
        "theorem Step_cases",
        "theorem Step_principle",
        "(h_here : ∀ {k : ℤ}, P (k * 2) (Step.here : Step (k * 2)))",
        "theorem Window_win_injective",
        "theorem Window_cases",
        "theorem Window_principle",
        "(h_win : ∀ {k : ℤ}, P (k + k) (Window.win : Window (k + k)))",
        "Datatype.Step.here (k := 3)",
        "Datatype.Step.here (k := k)",
        "Datatype.Window.win (k := 3)",
        "def Step_keep",
        "def Window_keep",
        "def Step_code",
        "theorem Step_fibre",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The fresh-`Int`-index fixture builds under the pin: indexed inductives with fresh implicit
/// index arguments, their laws and principles, solved implicit arguments, match refinement and
/// fibre induction.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_int_fresh_index_builds_in_lean() {
    let scratch = Scratch::new("int-fresh-index-lean");
    let (_, module) = certified_direct(&scratch, "int_fresh_index.ledger", "int_fresh_index");
    for line in [
        "inductive Step : ℤ → Type where",
        "| here : {k : ℤ} → Step (k * 2)",
        "| next : {k : ℤ} → Step k → Step (k + 1)",
        "inductive Window : ℤ → Type where",
        "| win : {k : ℤ} → Window (k + k)",
        "theorem Step_here_injective",
        "theorem Step_next_injective",
        "theorem Step_here_next_apart",
        "theorem Step_cases",
        "theorem Step_principle",
        "theorem Window_cases",
        "theorem Window_principle",
        "Datatype.Step.here (k := 3)",
        "Datatype.Step.here (k := k)",
        "def Step_keep",
        "def Window_keep",
        "def Step_code",
        "theorem Step_fibre",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Fresh index variables in every component of a tuple-indexed family emit each inductive with its
/// per-component implicit index arguments, their laws and principles, the affine `Int` constructor
/// solved at concrete and symbolic indices, and the structural definitions and fibre lemma.
#[test]
fn a_multi_index_fresh_family_emits_its_indexed_inductives_and_laws() {
    let scratch = Scratch::new("multi-index-fresh-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/multi_index_fresh.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the multi-index fresh fixture emits");
    let module =
        std::fs::read_to_string(out.join("multi_index_fresh.lean")).expect("the module is written");
    for line in [
        "inductive PairIdx (A : Type) : Nat → Nat → Type where\n",
        "  | mk : {k : Nat} → {j : Nat} → PairIdx A (Nat.succ k) (Nat.succ j)\n",
        "inductive PairShared (A : Type) : Nat → Nat → Type where\n",
        "  | both : {k : Nat} → PairShared A (Nat.succ k) (Nat.succ k)\n",
        "inductive IPair : ℤ → ℤ → Type where\n",
        "  | ip : {k : ℤ} → IPair (k * 2) (k + 1)\n",
        "inductive PairRec (A : Type) : Nat → Nat → Type where\n",
        "  | rzero : {k : Nat} → PairRec A (Nat.succ k) Nat.zero\n",
        "  | rsucc : {j : Nat} → {k : Nat} → A → PairRec A j k → PairRec A (Nat.succ j) (Nat.succ k)\n",
        "theorem PairIdx_mk_injective",
        "theorem PairIdx_cases",
        "theorem PairIdx_principle",
        "theorem PairShared_both_injective",
        "theorem PairShared_cases",
        "theorem IPair_ip_injective",
        "theorem IPair_cases",
        "theorem IPair_principle",
        "theorem PairRec_rsucc_injective",
        "theorem PairRec_rzero_rsucc_apart",
        "theorem PairRec_cases",
        "theorem PairRec_principle",
        "def PairRec_keep",
        "def PairRec_empty",
        "nomatch v",
        "def PairRec_count",
        "theorem PairRec_fibre",
        "Datatype.IPair.ip (k := k)",
        "Datatype.IPair.ip (k := 3)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// The multi-index fresh fixture builds under the pin: each indexed inductive with its per-component
/// fresh implicit index arguments, its laws and principle, the affine `Int` constructor application
/// at a concrete index, the structural definitions, the impossible arm and the fibre lemma typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_multi_index_fresh_family_builds_in_lean() {
    let scratch = Scratch::new("multi-index-fresh-lean");
    let (_, module) = certified_direct(&scratch, "multi_index_fresh.ledger", "multi_index_fresh");
    for line in [
        "inductive PairIdx (A : Type) : Nat → Nat → Type where",
        "| mk : {k : Nat} → {j : Nat} → PairIdx A (Nat.succ k) (Nat.succ j)",
        "inductive PairShared (A : Type) : Nat → Nat → Type where",
        "| both : {k : Nat} → PairShared A (Nat.succ k) (Nat.succ k)",
        "inductive IPair : ℤ → ℤ → Type where",
        "| ip : {k : ℤ} → IPair (k * 2) (k + 1)",
        "inductive PairRec (A : Type) : Nat → Nat → Type where",
        "| rzero : {k : Nat} → PairRec A (Nat.succ k) Nat.zero",
        "| rsucc : {j : Nat} → {k : Nat} → A → PairRec A j k → PairRec A (Nat.succ j) (Nat.succ k)",
        "theorem PairIdx_cases",
        "theorem PairIdx_principle",
        "theorem PairShared_cases",
        "theorem PairShared_principle",
        "theorem IPair_cases",
        "theorem IPair_principle",
        "theorem PairRec_rsucc_injective",
        "theorem PairRec_rzero_rsucc_apart",
        "theorem PairRec_cases",
        "theorem PairRec_principle",
        "def PairRec_keep",
        "def PairRec_empty",
        "nomatch v",
        "def PairRec_count",
        "theorem PairRec_fibre",
        "Datatype.IPair.ip (k := k)",
        "Datatype.IPair.ip (k := 3)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The fresh-index-variable `Fin` family builds under the pin: its indexed inductive with the
/// implicit `{k : Nat}` constructor binder, its laws, recursor principle, structural definition,
/// impossible-arm `nomatch` and fibre induction all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_fin_fresh_index_builds_in_lean() {
    let scratch = Scratch::new("fin-lean");
    let (_, module) = certified_direct(&scratch, "fin.ledger", "fin");
    for line in [
        "inductive Fin (A : Type) : Nat → Type where",
        "| fzero : {k : Nat} → Fin A (Nat.succ k)",
        "| fsucc : {k : Nat} → Fin A k → Fin A (Nat.succ k)",
        "theorem Fin_fzero_injective",
        "theorem Fin_fsucc_injective",
        "theorem Fin_fzero_fsucc_apart",
        "theorem Fin_cases",
        "theorem Fin_principle",
        "def Fin_to_nat",
        "def Fin_empty",
        "theorem Fin_fibre",
        "theorem Fin_one",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A dependent match emits Lean's dependent `match` with the motive written from the arm's
/// refined result sort: `Fin_of_nat`'s `zero` arm at `Fin A (Nat.succ Nat.zero)` and `succ(k)` arm
/// at `Fin A (Nat.succ k)`, and a match term in a statement ascribes its result family.
#[test]
fn a_dependent_match_emits_lean_match_and_laws() {
    let scratch = Scratch::new("dependent-match-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/dependent_match.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the dependent match fixture emits");
    let module =
        std::fs::read_to_string(out.join("dependent_match.lean")).expect("the module is written");
    for line in [
        "def Fin_of_nat {α3 : Type} (n : Datatype.Nat) : Datatype.Fin α3 (Datatype.Nat.succ n) :=",
        "| Datatype.Nat.zero => (Datatype.Fin.fzero : Datatype.Fin α3 (Datatype.Nat.succ Datatype.Nat.zero))",
        "| Datatype.Nat.succ k => Datatype.Fin.fsucc",
        "theorem Fin_of_nat_zero",
        "theorem Fin_of_nat_succ",
        "theorem Fin_of_nat_to_nat",
        "theorem Match_statement",
        "(match n with",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The dependent match fixture builds under the pin: `Fin_of_nat` checks as Lean's dependent
/// match at the motive `Fin A (Nat.succ n)`, its laws and the statement's match term typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_dependent_match_builds_in_lean() {
    let scratch = Scratch::new("dependent-match-lean");
    let (_, module) = certified_direct(&scratch, "dependent_match.ledger", "dependent_match");
    for line in [
        "def Fin_of_nat",
        "theorem Fin_of_nat_zero",
        "theorem Fin_of_nat_succ",
        "theorem Fin_of_nat_to_nat",
        "theorem Match_statement",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A product sort's `pair` elimination emits Lean's `Prod` pattern, its projections as `match`
/// definitions, `Prod.mk.inj` for `data_inj`, and `Prod.eta` for the one-constructor principle.
#[test]
fn a_product_sort_emits_lean_prod_elimination() {
    let scratch = Scratch::new("product-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/product_elimination.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the product fixture emits");
    let module = std::fs::read_to_string(out.join("product_elimination.lean"))
        .expect("the module is written");
    for line in [
        "def First {α4 : Type} {α5 : Type} (p : α4 × α5) : α4 :=",
        "  | (a, b) => a",
        "def Second",
        "def Swap",
        "def FirstInner",
        "| (inner, c) => (match inner with",
        "theorem Pair_inj",
        "exact Prod.mk.inj h1",
        "theorem Pair_eta",
        "rw [← Prod.eta «prod.p»]",
        "exact h1 «prod.p».1 (Set.mem_univ _) «prod.p».2 (Set.mem_univ _)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The product elimination fixture builds under the pin: the `Prod` match definitions, `Pair_inj`,
/// `Pair_eta` and the nested match all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_product_elimination_builds_in_lean() {
    let scratch = Scratch::new("product-lean");
    let (_, module) = certified_direct(
        &scratch,
        "product_elimination.ledger",
        "product_elimination",
    );
    for line in [
        "def First",
        "def Second",
        "def Swap",
        "theorem Pair_inj",
        "theorem Pair_eta",
        "theorem Swap_statement",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Nested constructor patterns emit Lean's own nested patterns for definitions and match terms.
#[test]
fn nested_constructor_patterns_emit_lean_nested_patterns() {
    let scratch = Scratch::new("nested-pattern-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/nested_pattern.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the nested pattern fixture emits");
    let module =
        std::fs::read_to_string(out.join("nested_pattern.lean")).expect("the module is written");
    for line in [
        "def Alt (n : Datatype.Nat)",
        "  | Datatype.Nat.succ (Datatype.Nat.succ k) => Datatype.Nat.succ (Alt k)",
        "def Is_zero (n : Datatype.Nat)",
        "  | Datatype.Nat.succ _ => Datatype.Nat.zero",
        "def Pair_merge (p : Datatype.Pair)",
        "  | Datatype.Pair.pair2 (Datatype.Nat.succ j) (Datatype.Nat.succ k) => Datatype.Pair.pair2 j k",
        "def Fin_of_nat_nested",
        "  | Datatype.Nat.succ (Datatype.Nat.succ k) => Datatype.Fin.fsucc (Datatype.Fin.fsucc",
        "theorem Match_nested_statement",
        "| Datatype.Nat.succ Datatype.Nat.zero => f | Datatype.Nat.succ (Datatype.Nat.succ «match.0») => f",
        "theorem Match_nested_case",
        "theorem Pair_merge_eq",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The nested pattern fixture builds under the pin: Lean's own nested patterns elaborate and
/// reduce, and the dependent match at the nested pattern typechecks.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_nested_pattern_builds_in_lean() {
    let scratch = Scratch::new("nested-pattern-lean");
    let (_, module) = certified_direct(&scratch, "nested_pattern.ledger", "nested_pattern");
    for line in [
        "def Alt",
        "def Is_zero",
        "def Pair_merge",
        "def Fin_of_nat_nested",
        "theorem Alt_two",
        "theorem Match_nested_statement",
        "theorem Match_nested_case",
        "theorem Fin_of_nat_nested_succ",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A value-indexed family at a declared parameterised sort applied to the family's parameter emits
/// Lean's indexed `inductive` over that sort applied to the parameter, its constructor laws, the
/// recursor principle, and the structural definitions and fibre lemma.
#[test]
fn an_indexed_bag_family_emits_its_indexed_inductive_and_laws() {
    let scratch = Scratch::new("indexed-bag-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/indexed_bag.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the applied-sort indexed fixture emits");
    let module =
        std::fs::read_to_string(out.join("indexed_bag.lean")).expect("the module is written");
    for line in [
        "inductive Bag (A : Type) where\n",
        "inductive Vec (A : Type) : Bag A → Type where\n",
        "  | vnil : Vec A Bag.bempty\n",
        "  | vcons : {k : Bag A} → (x : A) → Vec A k → Vec A (Bag.badd x k)\n",
        "theorem Vec_vcons_injective {A : Type} {k : Bag A} (f0 : A) (f1 : Vec A k) (g1 : Vec A k) (h : Vec.vcons f0 f1 = Vec.vcons f0 g1) : f0 = f0 ∧ f1 = g1 := by\n  have h' := (Vec.vcons.injEq f0 f1 g1).mp h\n  exact And.intro (rfl) (h')\n",
        "theorem Vec_vnil_vcons_apart",
        "exact Bag_bempty_badd_apart g0 k hn",
        "theorem Vec_cases",
        "theorem Vec_principle",
        "def Length {α",
        "def Elements {α",
        "theorem Elements_vcons",
        "theorem Vec_elements",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The applied-sort indexed family builds under the pin: the indexed inductive over `Bag A`, its
/// laws and recursor, its structural definitions and fibre lemma all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_bag_family_builds_in_lean() {
    let scratch = Scratch::new("indexed-bag-lean");
    let (_, module) = certified_direct(&scratch, "indexed_bag.ledger", "indexed_bag");
    for line in [
        "inductive Vec (A : Type) : Bag A → Type where",
        "theorem Vec_vcons_injective",
        "theorem Vec_vnil_vcons_apart",
        "theorem Vec_cases",
        "theorem Vec_principle",
        "def Length",
        "def Elements",
        "theorem Vec_elements",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A declared data sort applied to first-order sort arguments emits indexed inductives over
/// `Bag ℤ`, `Bag (List Nat)` and `Bag (Box ℤ)`, their constructor laws and principles, the structural
/// definitions and fibre lemma, and pattern clauses reading `Bag(Int)`'s payload at `Int`.
#[test]
fn an_applied_index_sort_family_emits_its_indexed_inductives_and_laws() {
    let scratch = Scratch::new("index-applied-sort-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/index_applied_sort.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the applied-index-sort fixture emits");
    let module = std::fs::read_to_string(out.join("index_applied_sort.lean"))
        .expect("the module is written");
    for line in [
        "inductive Bag (A : Type) where\n",
        "inductive Bad (A : Type) : Bag ℤ → Type where\n",
        "  | bad : Bad A Bag.bempty\n",
        "theorem Bad_principle {A : Type} {P : («idx0» : Bag ℤ) → Bad A «idx0» → Prop}",
        "inductive BagVec (A : Type) : Bag ℤ → Type where\n",
        "  | bvnil : BagVec A Bag.bempty\n",
        "  | bvcons : {k : Bag ℤ} → (x : ℤ) → BagVec A k → BagVec A (Bag.badd x k)\n",
        "theorem BagVec_bvcons_injective {A : Type} {k : Bag ℤ}",
        "exact Bag_bempty_badd_apart g0 k hn",
        "theorem BagVec_cases",
        "theorem BagVec_principle {A : Type} {P : («idx0» : Bag ℤ) → BagVec A «idx0» → Prop}",
        "def BagIntSum (u : Datatype.Bag ℤ) : ℤ :=",
        "  | Datatype.Bag.badd x xs => (x + BagIntSum xs)",
        "def BagVec_code {α",
        "theorem BagVec_code_bvcons",
        "theorem BagVec_code_fibre",
        "inductive SeqBag : Bag (_root_.List Nat) → Type where\n",
        "  | sq_cons : {k : Bag (_root_.List Nat)} → (xs : _root_.List Nat) → SeqBag k → SeqBag (Bag.badd xs k)\n",
        "inductive BoxBag : Bag (Box ℤ) → Type where\n",
        "  | bx_cons : {k : Bag (Box ℤ)} → (b : Box ℤ) → BoxBag k → BoxBag (Bag.badd b k)\n",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The applied-index-sort family builds under the pin: its indexed inductives over `Bag ℤ`,
/// `Bag (List Nat)` and `Bag (Box ℤ)`, their laws and principles, definitions and fibre lemma
/// all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_applied_index_sort_family_builds_in_lean() {
    let scratch = Scratch::new("index-applied-sort-lean");
    let (_, module) = certified_direct(&scratch, "index_applied_sort.ledger", "index_applied_sort");
    for line in [
        "inductive Bad (A : Type) : Bag ℤ → Type where",
        "inductive BagVec (A : Type) : Bag ℤ → Type where",
        "theorem BagVec_bvcons_injective",
        "theorem BagVec_bvnil_bvcons_apart",
        "theorem BagVec_cases",
        "theorem BagVec_principle",
        "def BagIntSum",
        "def BagVec_code",
        "theorem BagVec_code_fibre",
        "inductive SeqBag : Bag (_root_.List Nat) → Type where",
        "inductive BoxBag : Bag (Box ℤ) → Type where",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A `match` on a constructor-headed compound scrutinee emits Lean's `match` over the normalized
/// scrutinee, and its field unification lets the dependent arm and nested pattern build.
#[test]
fn a_compound_scrutinee_match_emits_lean_match_over_the_normalized_scrutinee() {
    let scratch = Scratch::new("compound-scrutinee-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/compound_scrutinee_match.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the compound scrutinee fixture emits");
    let module = std::fs::read_to_string(out.join("compound_scrutinee_match.lean"))
        .expect("the module is written");
    for line in [
        "inductive Vec (A : Type) : Nat → Type where",
        "inductive Box (n : Nat) where",
        "theorem Vec_vnil_vcons_apart",
        "theorem Vec_principle",
        "def BoxOf (n : Datatype.Nat)",
        "def IdVec {α2 : Type} (n : Datatype.Nat)",
        "theorem Shift_arm",
        "theorem PairKeep_arm",
        "theorem Compound_nil",
        "theorem Zero_scrutinee",
        "theorem Seq_head",
        "theorem Vec_scrutinee",
        "theorem Box_scrutinee",
        "def Pick (c : Datatype.Choice) (k : Datatype.Nat) : ℤ",
        "(match Datatype.Nat.succ k with | Datatype.Nat.zero => (1 : ℤ) | Datatype.Nat.succ \
         Datatype.Nat.zero => (2 : ℤ) | Datatype.Nat.succ (Datatype.Nat.succ «match.0») => (3 : \
         ℤ) : ℤ)",
        "theorem Nested_compound",
        "theorem Pick_right",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// The compound-scrutinee fixture builds under the pin, including the emitted `match` over the
/// normalized constructor-headed scrutinee.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_compound_scrutinee_match_builds_in_lean() {
    let scratch = Scratch::new("compound-scrutinee-lean");
    let (_, module) = certified_direct(
        &scratch,
        "compound_scrutinee_match.ledger",
        "compound_scrutinee_match",
    );
    for line in [
        "inductive Vec (A : Type) : Nat → Type where",
        "def BoxOf",
        "def IdVec",
        "theorem Shift_arm",
        "theorem PairKeep_arm",
        "theorem Compound_nil",
        "theorem Zero_scrutinee",
        "theorem Seq_head",
        "theorem Vec_scrutinee",
        "theorem Box_scrutinee",
        "def Pick",
        "(match Datatype.Nat.succ k with",
        "theorem Nested_compound",
        "theorem Pick_right",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A definition call as an index term emits the normalized constructor term in the indexed
/// inductive's constraints and fields, with its laws, match refinement and fibre principle.
#[test]
fn a_definition_index_term_emits_the_normalized_constraints_and_fields() {
    let scratch = Scratch::new("definition-index-term-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/definition_index_term.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the definition-index-term fixture emits");
    let module = std::fs::read_to_string(out.join("definition_index_term.lean"))
        .expect("the module is written");
    for line in [
        "inductive Even : Nat → Type where\n",
        "  | ezero : {k : Nat} → Even (Nat.succ k)\n",
        "  | esucc : {k : Nat} → Even k → Even (Nat.succ k)\n",
        "theorem Even_esucc_injective",
        "theorem Even_ezero_esucc_apart",
        "theorem Even_principle",
        "def Even_count {n : Datatype.Nat}",
        "def Even_keep {n : Datatype.Nat}",
        "def Even_empty (v : Datatype.Even (Datatype.Nat.zero)) : Datatype.Nat :=",
        "  nomatch v",
        "theorem Even_count_esucc",
        "theorem Even_fibre",
        "def Double (n : Datatype.Nat) : Datatype.Nat :=",
        "inductive Wrap (A : Type) where\n",
        "  | wrap : Box A Nat.zero → Wrap A\n",
        "inductive WrapFlip (A : Type) where\n",
        "  | wrapflip : Box A (Nat.succ Nat.zero) → WrapFlip A\n",
        "inductive WrapDouble (A : Type) where\n",
        "  | wrapdouble : Box A (Nat.succ (Nat.succ Nat.zero)) → WrapDouble A\n",
        "def Unwrap {α0 : Type} (w : Datatype.Wrap α0) : Datatype.Box α0 (Datatype.Nat.zero)",
        "theorem Unwrap_wrap",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The definition-index-term fixture builds under the pin: the normalized constraints, computed
/// field indices, laws, match refinement and fibre principle all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_definition_index_term_fixture_builds_in_lean() {
    let scratch = Scratch::new("definition-index-term-lean");
    let (_, module) = certified_direct(
        &scratch,
        "definition_index_term.ledger",
        "definition_index_term",
    );
    for line in [
        "inductive Even : Nat → Type where",
        "| ezero : {k : Nat} → Even (Nat.succ k)",
        "theorem Even_esucc_injective",
        "theorem Even_ezero_esucc_apart",
        "theorem Even_principle",
        "def Even_count",
        "def Even_keep",
        "def Even_empty",
        "theorem Even_fibre",
        "def Double",
        "inductive Wrap (A : Type) where",
        "| wrap : Box A Nat.zero → Wrap A",
        "inductive WrapFlip (A : Type) where",
        "| wrapflip : Box A (Nat.succ Nat.zero) → WrapFlip A",
        "inductive WrapDouble (A : Type) where",
        "| wrapdouble : Box A (Nat.succ (Nat.succ Nat.zero)) → WrapDouble A",
        "def Unwrap",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A tuple-indexed family and the equality family emit Lean's multi-index inductives, their laws
/// and recursors, and the structural definitions and fibre lemmas over them.
#[test]
fn an_indexed_multi_family_emits_its_multi_index_inductives_and_laws() {
    let scratch = Scratch::new("indexed-multi-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/indexed_multi.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the tuple-indexed fixture emits");
    let module =
        std::fs::read_to_string(out.join("indexed_multi.lean")).expect("the module is written");
    for line in [
        "inductive Pair (A : Type) : Nat → Nat → Type where\n",
        "| pair_nil : Pair A Nat.zero Nat.zero\n",
        "| pair : {k : Nat} → {j : Nat} → A → Pair A k j → Pair A (Nat.succ k) (Nat.succ j)\n",
        "theorem Pair_pair_injective",
        "theorem Pair_pair_nil_pair_apart",
        "exact Nat_zero_succ_apart k hn0",
        "theorem Pair_cases",
        "theorem Pair_principle",
        "inductive Id (A : Type) : Nat → Nat → Type where\n",
        "| refl : (x : Nat) → Id A x x\n",
        "theorem Id_refl_injective",
        "theorem Id_cases",
        "theorem Id_principle",
        "def Count {α",
        "def Id_left {α",
        "def Id_diag {α",
        "theorem Pair_count",
        "theorem Id_left_fibre",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The tuple-indexed family and the equality family build under the pin: their multi-index
/// inductives, recursors, structural definitions, matches and fibre lemmas all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_multi_family_builds_in_lean() {
    let scratch = Scratch::new("indexed-multi-lean");
    let (_, module) = certified_direct(&scratch, "indexed_multi.ledger", "indexed_multi");
    for line in [
        "inductive Pair (A : Type) : Nat → Nat → Type where",
        "inductive Id (A : Type) : Nat → Nat → Type where",
        "theorem Pair_principle",
        "theorem Id_principle",
        "theorem Pair_count",
        "theorem Id_left_fibre",
        "def Id_diag",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The carrier-parameterised equality family and the indexed `Vec`/`Fin` families emit the set of
/// the sort itself as `Set.univ` at the parameterised indexed type, the same set for the bare sort
/// and for `Set(sort)`, with the `Id` laws at `Id(A, x, y)`.
#[test]
fn the_id_parameterised_family_emits_its_membership_sets() {
    let scratch = Scratch::new("id-parameterised-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/id_parameterised.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the parameterised equality fixture emits");
    let module =
        std::fs::read_to_string(out.join("id_parameterised.lean")).expect("the module is written");
    for line in [
        "inductive Vec (A : Type) : Nat → Type where",
        "inductive Fin (A : Type) : Nat → Type where",
        "inductive Id (A : Type) : Nat → Nat → Type where",
        "| refl : (x : Nat) → Id A x x",
        "theorem Id_principle",
        "theorem Id_refl_member {α",
        "theorem Id_refl_member_set {α",
        "theorem Id_some {α",
        "theorem Id_comprehend {α",
        "theorem Vec_member {α",
        "theorem Vec_vnil_member {α",
        "theorem Fin_member {α",
        "theorem Fin_some {α",
        "(Set.univ : Set (Datatype.Id α",
        "(Set.univ : Set (Datatype.Vec α",
        "(Set.univ : Set (Datatype.Fin α",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The carrier-parameterised equality family, its laws and the bare-sort memberships over `Id`,
/// `Vec` and `Fin` typecheck under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_id_parameterised_family_builds_in_lean() {
    let scratch = Scratch::new("id-parameterised-lean");
    let (_, module) = certified_direct(&scratch, "id_parameterised.ledger", "id_parameterised");
    for line in [
        "inductive Id (A : Type) : Nat → Nat → Type where",
        "theorem Id_principle",
        "theorem Id_refl_member",
        "theorem Id_refl_member_set",
        "theorem Vec_vnil_member",
        "(Set.univ : Set (Datatype.Id α",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A value parameter emits Lean's parameterised `inductive Box (x : ℤ)` / `Tag (A : Type) (x : ℤ)`,
/// its laws are parametric in the term binder, and `Vec2` fixes `x` while keeping index `n` on the arrow.
#[test]
fn a_value_parameter_emits_its_parameterised_inductive_and_laws() {
    let scratch = Scratch::new("value-parameter-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/value_parameter.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the value-parameter fixture emits");
    let module =
        std::fs::read_to_string(out.join("value_parameter.lean")).expect("the module is written");
    for line in [
        "inductive Box (x : ℤ) where\n",
        "| box : Box x\n",
        "theorem Box_cases {x : ℤ} (u : Box x) : u = Box.box",
        "theorem Box_principle {x : ℤ} {P : Box x → Prop} (h_box : P (Box.box))",
        "inductive Tag (A : Type) (x : ℤ) where\n",
        "| tag : Tag A x\n",
        "theorem Tag_cases {A : Type} {x : ℤ} (u : Tag A x)",
        "theorem Tag_principle {A : Type} {x : ℤ}",
        "inductive Vec2 (A : Type) (x : ℤ) : Nat → Type where\n",
        "| vnil : Vec2 A x Nat.zero\n",
        "| vcons : {k : Nat} → A → Vec2 A x k → Vec2 A x (Nat.succ k)\n",
        "theorem Vec2_vcons_injective {A : Type} {x : ℤ} {k : Nat}",
        "theorem Vec2_vnil_vcons_apart {A : Type} {x : ℤ} {k : Nat}",
        "theorem Vec2_cases {A : Type} {x : ℤ}",
        "theorem Vec2_principle {A : Type} {x : ℤ}",
        "def Box_read (x : ℤ) (u : Datatype.Box (x))",
        "def Tag_read {α0 : Type} (x : ℤ) (u : Datatype.Tag α0 (x))",
        "def Code {α5 : Type} {n : Datatype.Nat} {x : ℤ}",
        "theorem Vec2_code",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The value-parameter fixture builds under the pin: Lean's parameterised `inductive Box (x : ℤ)`,
/// `Tag` and indexable `Vec2`, their recursors, definitions, matches and fibre lemma typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_value_parameter_family_builds_in_lean() {
    let scratch = Scratch::new("value-parameter-lean");
    let (_, module) = certified_direct(&scratch, "value_parameter.ledger", "value_parameter");
    for line in [
        "inductive Box (x : ℤ) where",
        "inductive Tag (A : Type) (x : ℤ) where",
        "inductive Vec2 (A : Type) (x : ℤ) : Nat → Type where",
        "theorem Box_principle",
        "theorem Tag_principle",
        "theorem Vec2_principle",
        "theorem Vec2_code",
        "def Box_read",
        "def Code",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

#[test]
fn a_value_parameter_at_any_first_order_sort_emits_its_inductives_and_laws() {
    let scratch = Scratch::new("value-parameter-sorts-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/value_parameter_sorts.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the value-parameter-sorts fixture emits");
    let module = std::fs::read_to_string(out.join("value_parameter_sorts.lean"))
        .expect("the module is written");
    for line in [
        "inductive Box (x : ℚ) where\n",
        "  | box : Box x\n",
        "theorem Box_cases {x : ℚ} (u : Box x)",
        "theorem Box_principle {x : ℚ} {P : Box x → Prop}",
        "inductive BoxSet (x : _root_.Set ℤ) where\n",
        "inductive BoxSeq (x : _root_.List ℤ) where\n",
        "inductive BoxProd (x : ℤ × ℚ) where\n",
        "inductive Tag (A : Type) (x : B) where\n",
        "  | tag : Tag A x\n",
        "theorem Tag_cases {A : Type} {x : B} (u : Tag A x)",
        "theorem Tag_principle {A : Type} {x : B}",
        "inductive BoxPair (x : Pair2 ℤ ℚ) where\n",
        "inductive BoxOwn (A : Type) (x : Pair2 A A) where\n",
        "def Box_read (x : ℚ) (u : Datatype.Box (x)) : ℚ",
        "def BoxSet_read (x : Set ℤ) (u : Datatype.BoxSet (x)) : Set ℤ",
        "def BoxSeq_read (x : List ℤ) (u : Datatype.BoxSeq (x)) : List ℤ",
        "def BoxProd_read (x : ℤ × ℚ) (u : Datatype.BoxProd (x)) : ℤ × ℚ",
        "def Tag_read {α0 : Type} {α1 : Type} (x : α0) (u : Datatype.Tag α1 (x)) : α0",
        "def BoxPair_read (x : Datatype.Pair2 ℤ ℚ) (u : Datatype.BoxPair (x))",
        "def BoxOwn_read {α2 : Type} (x : Datatype.Pair2 α2 α2) (u : Datatype.BoxOwn α2 (x))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// The value-parameter-sorts fixture builds under the pin: `Box` at `Rat`, `Set`, `Seq`, product,
/// the second carrier `B` and declared sort arguments, their laws, readers and principles typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_value_parameter_sorts_family_builds_in_lean() {
    let scratch = Scratch::new("value-parameter-sorts-lean");
    let (_, module) = certified_direct(
        &scratch,
        "value_parameter_sorts.ledger",
        "value_parameter_sorts",
    );
    for line in [
        "inductive Box (x : ℚ) where",
        "inductive BoxSet (x : _root_.Set ℤ) where",
        "inductive BoxSeq (x : _root_.List ℤ) where",
        "inductive BoxProd (x : ℤ × ℚ) where",
        "inductive Tag (A : Type) (x : B) where",
        "inductive BoxPair (x : Pair2 ℤ ℚ) where",
        "inductive BoxOwn (A : Type) (x : Pair2 A A) where",
        "theorem Tag_principle",
        "def Box_read",
        "def Tag_read",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A carrier-sorted value parameter and index emit Lean's polymorphic `Tagged (A : Type) (x : A)`
/// and `Eq (A : Type) : A → A → Type`, `Fresh (A : Type) : A → Type` with its implicit index
/// variable `{k : A}`, and each declaration's four laws.
#[test]
fn a_carrier_parameter_value_and_index_emit_their_inductives_and_laws() {
    let scratch = Scratch::new("carrier-parameter-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/carrier_parameter.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the carrier-parameter fixture emits");
    let module =
        std::fs::read_to_string(out.join("carrier_parameter.lean")).expect("the module is written");
    for line in [
        "inductive Tagged (A : Type) (x : A) where\n",
        "  | tagged : Tagged A x\n",
        "theorem Tagged_cases {A : Type} {x : A} (u : Tagged A x) : u = Tagged.tagged",
        "theorem Tagged_principle {A : Type} {x : A} {P : Tagged A x → Prop}",
        "inductive Eq (A : Type) : A → A → Type where\n",
        "  | refl : (x : A) → Eq A x x\n",
        "theorem Eq_refl_injective {A : Type} (f0 : A)",
        "theorem Eq_cases {A : Type} {«idx0» : A} {«idx1» : A}",
        "theorem Eq_principle {A : Type} {P : («idx0» : A) → («idx1» : A) → Eq A «idx0» «idx1» → Prop}",
        "inductive Fresh (A : Type) : A → Type where\n",
        "  | fresh : {k : A} → Fresh A k\n",
        "theorem Fresh_principle",
        "def Tagged_read {α0 : Type} (x : α0) (u : Datatype.Tagged α0 (x)) : α0",
        "def Symm {α6 : Type} {x : α6} {y : α6}",
        "def Trans {α7 : Type} {x : α7} {y : α7} {z : α7}",
        "def Eq_diag {α12 : Type} {x : α12} {y : α12}",
        "theorem Eq_symm",
        "theorem Eq_trans",
        "theorem Eq_subst",
        "theorem Eq_refl_member",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// The carrier-parameter fixture builds under the pin: `Tagged`, `Eq`, `Fresh`, their laws and the
/// definitions and dependent matches at the carrier index typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_carrier_parameter_family_builds_in_lean() {
    let scratch = Scratch::new("carrier-parameter-lean");
    let (_, module) = certified_direct(&scratch, "carrier_parameter.ledger", "carrier_parameter");
    for line in [
        "inductive Tagged (A : Type) (x : A) where",
        "inductive Eq (A : Type) : A → A → Type where",
        "inductive Fresh (A : Type) : A → Type where",
        "theorem Tagged_principle",
        "theorem Eq_principle",
        "theorem Fresh_principle",
        "def Tagged_read",
        "def Symm",
        "def Trans",
        "def Eq_diag",
        "theorem Eq_subst",
        "theorem Eq_symm",
        "theorem Eq_trans",
        "theorem Eq_refl_member",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A telescope emits its indexed `inductive` whose constructor takes an implicit index argument and
/// a dependent field at it, its laws, recursor, structural definition and fibre lemma.
#[test]
fn a_telescope_emits_its_dependent_field_inductive_and_laws() {
    let scratch = Scratch::new("telescope-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/telescope.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the telescope fixture emits");
    let module =
        std::fs::read_to_string(out.join("telescope.lean")).expect("the module is written");
    for line in [
        "inductive Tele (A : Type) : Nat → Type where\n",
        "  | tnil : Tele A Nat.zero\n",
        "  | tcons : {k : Nat} → (x : Vec A k) → Tele A k → Tele A (Nat.succ k)\n",
        "theorem Tele_tcons_injective {A : Type} {k : Nat}",
        "theorem Tele_tnil_tcons_apart {A : Type} {k : Nat}",
        "exact Nat_zero_succ_apart k hn",
        "theorem Tele_cases",
        "theorem Tele_principle",
        "def Count {α",
        "theorem Count_tcons",
        "theorem Tele_count",
        "theorem Tele_one",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The telescope fixture builds under the pin: the dependent-field constructor, its recursor and
/// laws, the structural definition, fibre induction and the concrete construction typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_telescope_family_builds_in_lean() {
    let scratch = Scratch::new("telescope-lean");
    let (_, module) = certified_direct(&scratch, "telescope.ledger", "telescope");
    for line in [
        "inductive Tele (A : Type) : Nat → Type where",
        "| tcons : {k : Nat} → (x : Vec A k) → Tele A k → Tele A (Nat.succ k)",
        "theorem Tele_tcons_injective",
        "theorem Tele_principle",
        "def Count",
        "theorem Tele_count",
        "theorem Tele_one",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A telescope field at a computed index expression emits the constructor at that expression:
/// `Vec A (Nat.succ k)`, `VecI A (k + 1)` and `Vec A (Nat.succ (Nat.succ k))`, with their laws,
/// recursors, structural definitions and fibre lemmas.
#[test]
fn a_computed_telescope_emits_its_index_expression_inductive_and_laws() {
    let scratch = Scratch::new("telescope-computed-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/telescope_computed.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the computed telescope fixture emits");
    let module = std::fs::read_to_string(out.join("telescope_computed.lean"))
        .expect("the module is written");
    for line in [
        "inductive Tele (A : Type) : Nat → Type where\n",
        "  | tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)\n",
        "theorem Tele_tcons_injective {A : Type} {k : Nat}",
        "theorem Tele_tnil_tcons_apart {A : Type} {k : Nat}",
        "theorem Tele_principle",
        "def Count {α",
        "theorem Tele_count",
        "theorem Tele_one",
        "inductive TeleI (A : Type) : ℤ → Type where\n",
        "  | ticons : {k : ℤ} → (x : VecI A (k + 1)) → TeleI A k → TeleI A (k + 1)\n",
        "theorem TeleI_ticons_injective {A : Type} {k : ℤ}",
        "theorem TeleI_tinil_ticons_apart {A : Type} {k : ℤ}",
        "theorem TeleI_principle",
        "def CountI",
        "theorem TeleI_count",
        "theorem TeleI_one",
        "inductive Tele2 (A : Type) : Nat → Type where\n",
        "  | t2cons : {k : Nat} → (x : Vec A (Nat.succ (Nat.succ k))) → Tele2 A k → Tele2 A (Nat.succ (Nat.succ k))\n",
        "theorem Tele2_t2cons_injective {A : Type} {k : Nat}",
        "theorem Tele2_principle",
        "def Count2",
        "theorem Tele2_count",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The computed telescope fixture builds under the pin: the constructors at their index
/// expressions, recursors, laws, structural definitions and fibre lemmas typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_computed_telescope_family_builds_in_lean() {
    let scratch = Scratch::new("telescope-computed-lean");
    let (_, module) = certified_direct(&scratch, "telescope_computed.ledger", "telescope_computed");
    for line in [
        "inductive Tele (A : Type) : Nat → Type where",
        "| tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)",
        "inductive TeleI (A : Type) : ℤ → Type where",
        "| ticons : {k : ℤ} → (x : VecI A (k + 1)) → TeleI A k → TeleI A (k + 1)",
        "inductive Tele2 (A : Type) : Nat → Type where",
        "| t2cons : {k : Nat} → (x : Vec A (Nat.succ (Nat.succ k))) → Tele2 A k → Tele2 A (Nat.succ (Nat.succ k))",
        "theorem Tele_principle",
        "theorem TeleI_principle",
        "theorem Tele2_principle",
        "theorem Tele_count",
        "theorem TeleI_count",
        "theorem Tele2_count",
        "theorem Tele_one",
        "theorem TeleI_one",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A recursive container field of an indexed family emits the indexed `Tree` beside its `Seq`
/// container inductive, its auxiliary filter and fold, its laws, its fibre principle carrying the
/// container's induction hypothesis, and the structural and fibre definitions.
#[test]
fn an_indexed_container_family_emits_its_indexed_container_inductive_and_laws() {
    let scratch = Scratch::new("indexed-container-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/indexed_container.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the indexed container fixture emits");
    let module =
        std::fs::read_to_string(out.join("indexed_container.lean")).expect("the module is written");
    for line in [
        "mutual\ninductive Tree (A : Type) : Nat → Type where\n",
        "  | leaf : Tree A Nat.zero\n",
        "  | node : {k : Nat} → Tree_Seq A k → A → Tree A (Nat.succ k)\n",
        "inductive Tree_Seq (A : Type) : Nat → Type where\n",
        "def Tree_Seq_fold",
        "noncomputable def Tree_Seq_filter",
        "theorem Tree_node_injective {A : Type} {k : Nat}",
        "theorem Tree_leaf_node_apart {A : Type} {k : Nat}",
        "theorem Tree_cases",
        "theorem Tree_principle",
        "(h_node : ∀ {k : Nat} (x0 : Tree_Seq A k) (x1 : A), (Tree_Seq_filter (fun e0 => P k e0) x0 = x0) →",
        "exact Tree.rec",
        "def Count",
        "theorem Count_node",
        "def Zero",
        "theorem Tree_zero",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The indexed container fixture builds under the pin: the mutual indexed inductive, its
/// recursor principle, the container filter and fold, the structural count and the fibre lemma.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_container_family_builds_in_lean() {
    let scratch = Scratch::new("indexed-container-lean");
    let (_, module) = certified_direct(&scratch, "indexed_container.ledger", "indexed_container");
    for line in [
        "inductive Tree (A : Type) : Nat → Type where",
        "| node : {k : Nat} → Tree_Seq A k → A → Tree A (Nat.succ k)",
        "inductive Tree_Seq (A : Type) : Nat → Type where",
        "theorem Tree_principle",
        "def Count",
        "def Zero",
        "theorem Tree_zero",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A container field at a computed index emits the indexed `Tree` beside its `Seq` helper at the
/// computed index (`Tree_Seq A (Nat.succ k)`, `TreeI_Seq A (k + 1)` and the composition), its laws,
/// its fibre principle at the computed index, and the structural and fibre definitions.
#[test]
fn a_container_field_at_a_computed_index_emits_its_indexed_container_inductive_and_laws() {
    let scratch = Scratch::new("container-computed-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/container_computed.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the container computed fixture emits");
    let module = std::fs::read_to_string(out.join("container_computed.lean"))
        .expect("the module is written");
    for line in [
        "mutual\ninductive Tree (A : Type) : Nat → Type where\n",
        "  | node : {k : Nat} → Tree_Seq A (Nat.succ k) → A → Tree A (Nat.succ k)\n",
        "inductive Tree_Seq (A : Type) : Nat → Type where\n",
        "def Tree_Seq_fold",
        "noncomputable def Tree_Seq_filter",
        "theorem Tree_node_injective {A : Type} {k : Nat} (f0 : Tree_Seq A (Nat.succ k)) (f1 : A)",
        "theorem Tree_leaf_node_apart {A : Type} {k : Nat} (g0 : Tree_Seq A (Nat.succ k))",
        "theorem Tree_cases",
        "theorem Tree_principle",
        "(h_node : ∀ {k : Nat} (x0 : Tree_Seq A (Nat.succ k)) (x1 : A), (Tree_Seq_filter (fun e0 => P (Nat.succ k) e0) x0 = x0) →",
        "exact Tree.rec",
        "def Count",
        "theorem Count_node",
        "def Zero",
        "theorem Tree_zero",
        "inductive TreeI (A : Type) : ℤ → Type where\n",
        "  | nodeI : {k : ℤ} → TreeI_Seq A (k + 1) → A → TreeI A (k + 1)\n",
        "theorem TreeI_nodeI_injective",
        "theorem TreeI_principle",
        "(h_nodeI : ∀ {k : ℤ} (x0 : TreeI_Seq A (k + 1)) (x1 : A), (TreeI_Seq_filter (fun e0 => P (k + 1) e0) x0 = x0) →",
        "def CountI",
        "theorem TreeI_zeroI",
        "inductive Tree2 (A : Type) : Nat → Type where\n",
        "  | node2 : {k : Nat} → Tree2_Seq A (Nat.succ (Nat.succ k)) → A → Tree2 A (Nat.succ (Nat.succ k))\n",
        "theorem Tree2_principle",
        "(h_node2 : ∀ {k : Nat} (x0 : Tree2_Seq A (Nat.succ (Nat.succ k))) (x1 : A), (Tree2_Seq_filter (fun e0 => P (Nat.succ (Nat.succ k)) e0) x0 = x0) →",
        "def Count2",
        "def Zero2",
        "theorem Tree2_zero2",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The container computed-index fixture builds under the pin: the mutual indexed inductives at the
/// computed indices, the recursor principles at computed-index container hypotheses, the container
/// filter and fold, the structural counts and the fibre lemmas.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_container_field_at_a_computed_index_builds_in_lean() {
    let scratch = Scratch::new("container-computed-lean");
    let (_, module) = certified_direct(&scratch, "container_computed.ledger", "container_computed");
    for line in [
        "inductive Tree (A : Type) : Nat → Type where",
        "| node : {k : Nat} → Tree_Seq A (Nat.succ k) → A → Tree A (Nat.succ k)",
        "inductive Tree_Seq (A : Type) : Nat → Type where",
        "theorem Tree_principle",
        "def Count",
        "def Zero",
        "theorem Tree_zero",
        "inductive TreeI (A : Type) : ℤ → Type where",
        "| nodeI : {k : ℤ} → TreeI_Seq A (k + 1) → A → TreeI A (k + 1)",
        "theorem TreeI_principle",
        "def CountI",
        "theorem TreeI_zeroI",
        "inductive Tree2 (A : Type) : Nat → Type where",
        "| node2 : {k : Nat} → Tree2_Seq A (Nat.succ (Nat.succ k)) → A → Tree2 A (Nat.succ (Nat.succ k))",
        "theorem Tree2_principle",
        "def Count2",
        "def Zero2",
        "theorem Tree2_zero2",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A mutual indexed block whose constructors carry the sibling sort under `Seq` emits Lean's mutual
/// indexed inductives, one `Seq` helper inductive and its filter and fold per sort, the laws, the
/// per-sort and joint principles carrying the container hypotheses, and the mutual definitions.
#[test]
fn a_mutual_indexed_container_block_emits_its_helpers_laws_and_joint_principle() {
    let scratch = Scratch::new("mutual-indexed-container-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/mutual_indexed_container.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the mutual indexed container fixture emits");
    let module = std::fs::read_to_string(out.join("mutual_indexed_container.lean"))
        .expect("the module is written");
    for line in [
        "mutual\ninductive Even (A : Type) : Nat → Type where\n",
        "  | ezero : Even A Nat.zero\n",
        "  | esucc : {k : Nat} → Odd_Seq A k → Even A (Nat.succ k)\n",
        "inductive Odd (A : Type) : Nat → Type where\n",
        "  | osucc : {k : Nat} → Even_Seq A k → Odd A (Nat.succ k)\n",
        "inductive Even_Seq (A : Type) : Nat → Type where\n",
        "  | cons : {«c0» : Nat} → Even A «c0» → Even_Seq A «c0» → Even_Seq A «c0»\n",
        "inductive Odd_Seq (A : Type) : Nat → Type where\n",
        "  | cons : {«c0» : Nat} → Odd A «c0» → Odd_Seq A «c0» → Odd_Seq A «c0»\n",
        "def Even_Seq_fold",
        "def Odd_Seq_fold",
        "noncomputable def Even_Seq_filter",
        "noncomputable def Odd_Seq_filter",
        "theorem Even_esucc_injective {A : Type} {k : Nat} (f0 : Odd_Seq A k)",
        "theorem Even_ezero_esucc_apart {A : Type} {k : Nat} (g0 : Odd_Seq A k)",
        "theorem Odd_osucc_injective {A : Type} {k : Nat} (f0 : Even_Seq A k)",
        "theorem Even_principle",
        "theorem Odd_principle",
        "theorem Even_Odd_principle",
        "(h_Even_esucc : ∀ {k : Nat} (x0 : Odd_Seq A k), (Odd_Seq_filter (fun e0 => P1 k e0) x0 = x0) → P0 (Nat.succ k) (Even.esucc x0 : Even A (Nat.succ k)))",
        "(h_Odd_osucc : ∀ {k : Nat} (x0 : Even_Seq A k), (Even_Seq_filter (fun e0 => P0 k e0) x0 = x0) → P1 (Nat.succ k) (Odd.osucc x0 : Odd A (Nat.succ k)))",
        "(motive_3 := fun («idx0» : Nat) (v : Even_Seq A «idx0») => Even_Seq_filter (fun e => P0 «idx0» e) v = v)",
        "(motive_4 := fun («idx0» : Nat) (v : Odd_Seq A «idx0») => Odd_Seq_filter (fun e => P1 «idx0» e) v = v)",
        "mutual\ndef CountEven",
        "def CountOdd",
        "theorem CountEven_esucc",
        "theorem CountOdd_osucc",
        "theorem Even_zero",
        "theorem Odd_zero",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The mutual indexed container fixture builds under the pin: the mutual indexed inductives and
/// their `Seq` helpers, the container helper recursor motives, the joint principle and the mutual
/// structural definitions.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_mutual_indexed_container_families_build_in_lean() {
    let scratch = Scratch::new("mutual-indexed-container-lean");
    let (_, module) = certified_direct(
        &scratch,
        "mutual_indexed_container.ledger",
        "mutual_indexed_container",
    );
    for line in [
        "mutual\ninductive Even (A : Type) : Nat → Type where",
        "inductive Odd (A : Type) : Nat → Type where",
        "inductive Even_Seq (A : Type) : Nat → Type where",
        "inductive Odd_Seq (A : Type) : Nat → Type where",
        "theorem Even_Odd_principle",
        "mutual\ndef CountEven",
        "def CountOdd",
        "theorem Even_zero",
        "theorem Odd_zero",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A relation with an indexed column emits a `Prop`-valued inductive whose codomain binds the
/// index column dependently, its constructor telescopes, and its clause facts.
#[test]
fn the_relation_indexed_fixture_emits_its_indexed_inductive_and_clauses() {
    let scratch = Scratch::new("relation-indexed-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/relation_indexed.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the indexed-relation fixture emits");
    let module =
        std::fs::read_to_string(out.join("relation_indexed.lean")).expect("the module is written");
    for line in [
        "inductive All {α2 : Type} : (n : Datatype.Nat) → Datatype.Vec α2 (n) → Prop where\n",
        "| all_nil : Datatype.All Datatype.Nat.zero (Datatype.Vec.vnil : Datatype.Vec α2 (Datatype.Nat.zero))\n",
        "| all_cons : ∀ (a : α2) (n : Datatype.Nat) (v : Datatype.Vec α2 (n)), Datatype.All n v → Datatype.All (Datatype.Nat.succ n) (Datatype.Vec.vcons a v)\n",
        "theorem All_all_nil ",
        "theorem All_all_cons ",
        "Datatype.All.rec (motive := fun n v _ => Datatype.All n v)",
        "inductive Same {α5 : Type} : (x : Datatype.Nat) → (y : Datatype.Nat) → Datatype.Id α5 (x) (y) → Prop where\n",
        "| refl_case : ∀ (k : Datatype.Nat), Datatype.Same k k ((Datatype.Id.refl k : Datatype.Id α5 (k) (k)))\n",
        "Datatype.Same.rec (motive := fun x y v _ => Datatype.Same x y v)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The indexed-column relation builds under the pin: the dependent `Prop` inductive, its recursor,
/// the data-induction lemma and both relation-induction lemmas typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_relation_indexed_fixture_builds_in_lean() {
    let scratch = Scratch::new("relation-indexed-lean");
    let (_, module) = certified_direct(&scratch, "relation_indexed.ledger", "relation_indexed");
    for line in [
        "inductive All {α2 : Type} : (n : Datatype.Nat) → Datatype.Vec α2 (n) → Prop where",
        "inductive Same {α5 : Type} : (x : Datatype.Nat) → (y : Datatype.Nat) → Datatype.Id α5 (x) (y) → Prop where",
        "theorem All_intro",
        "theorem All_refl",
        "theorem Same_refl",
        "Datatype.All.rec",
        "Datatype.Same.rec",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A dependent pair's nested matches emit Lean's indexed `match`: the outer arm's refinement
/// reaches the inner match, so the contradictory arms are omitted and the matching ones stay.
#[test]
fn a_dependent_pair_emits_its_conjoined_nested_matches() {
    let scratch = Scratch::new("dependent-pair-emit");
    let main = installed_as(&scratch, "dependent_pair.ledger", "dependent_pair");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the dependent-pair fixture emits");
    let module =
        std::fs::read_to_string(out.join("dependent_pair.lean")).expect("the module is written");
    for line in [
        "def Swap {α2 : Type} {n : Datatype.Nat}",
        "| Datatype.Vec.vnil => (match w with | Datatype.Vec.vnil",
        "| Datatype.Vec.vcons x xs => (match w with | Datatype.Vec.vcons",
        "theorem Swap_nil",
        "theorem Swap_vcons",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("absurd"), "{module}");
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The dependent pair builds under the pin: the nested indexed matches and both equations typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_dependent_pair_builds_in_lean() {
    let scratch = Scratch::new("dependent-pair-lean");
    let (_, module) = certified(&scratch, "dependent_pair.ledger", "dependent_pair");
    for line in [
        "inductive Vec (A : Type) : Nat → Type where",
        "def Swap",
        "theorem Swap_nil",
        "theorem Swap_vcons",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A `match` term emits Lean's own `match`, with each arm's constructor pattern naming the declared
/// sort's constructor and its binders, so the nested match in a definition arm is Lean's.
#[test]
fn a_match_term_emits_lean_match() {
    let scratch = Scratch::new("match-term-emit");
    let main = installed_as(&scratch, "match_term.ledger", "match_term");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the fixture emits");
    let module =
        std::fs::read_to_string(out.join("match_term.lean")).expect("the module is written");
    for line in [
        "def Flip (t : Datatype.Toggle) : Datatype.Toggle",
        "(match x with | Datatype.Toggle.off => Datatype.Toggle.on Datatype.Toggle.off",
        "def Height (t : Datatype.Toggle) : ℤ",
        "theorem Match_on_is_field",
        "theorem Flip_off",
        "theorem Height_on",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\\naxiom "), "{module}");
}

/// A `let` term emits its substituted form: no Lean `let` or `fun`, and every arm and statement
/// carries the bound term written in place of the binder.
#[test]
fn a_let_term_emits_the_substituted_form() {
    let scratch = Scratch::new("let-term-emit");
    let main = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/let_term.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the let fixture emits");
    let module = std::fs::read_to_string(out.join("let_term.lean")).expect("the module is written");
    for line in [
        "def Bump (n : Datatype.Nat) : Datatype.Nat :=",
        "| Datatype.Nat.succ m => Datatype.Nat.succ (Datatype.Nat.succ m)",
        "theorem Let_statement: ((1 : ℤ) + (1 : ℤ)) = (2 : ℤ)",
        "theorem Let_step: (2 : ℤ) = (2 : ℤ)",
        "theorem Let_nested: ((1 : ℤ) + (1 : ℤ)) = (2 : ℤ)",
        "theorem Let_formula_body: (2 : ℤ) = (2 : ℤ)",
        "theorem Twice_two: (((2 : ℤ) + (2 : ℤ)) + ((2 : ℤ) + (2 : ℤ))) = (8 : ℤ)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("let y"), "{module}");
    assert!(!module.contains("let z"), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// The let fixture with Lean behind it: the boundary arm, the nested definition, the statements
/// and the proof steps all build under the pin after the abbreviation is substituted away.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_let_term_builds_in_lean() {
    let scratch = Scratch::new("let-term-lean");
    let main = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/let_term.ledger");
    let report = run(&Request {
        roots: &[main],
        out: Some(&scratch.join("lean")),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let _ = report;
    let module = std::fs::read_to_string(scratch.join("lean").join("let_term.lean"))
        .expect("the module is written");
    for line in [
        "def Bump",
        "theorem Let_statement",
        "theorem Let_step",
        "theorem Let_nested",
        "theorem Let_formula_body",
        "theorem Twice_two",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The same with Lean behind it: the emitted `match` terms, the nested match in `Flip` and the
/// structural recursion through a match in `Height` build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_match_term_builds_in_lean() {
    let scratch = Scratch::new("match-term-lean");
    let (_, module) = certified(&scratch, "match_term.ledger", "match_term");
    for line in [
        "def Flip",
        "def Height",
        "theorem Match_on_is_field",
        "theorem Height_on",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Concrete sort arguments are emitted at `Datatype.List2 ℤ`, `Datatype.Pair2 ℤ ℚ`, `Datatype.Tree ℤ`,
/// `Datatype.Vec ℤ (Datatype.Nat.succ n)` and the concrete Wrap fields, with their matches.
#[test]
fn a_concrete_sort_argument_emits_its_instantiated_types_and_matches() {
    let scratch = Scratch::new("concrete-sort-argument-emit");
    let main = installed_as(
        &scratch,
        "concrete_sort_argument.ledger",
        "concrete_sort_argument",
    );
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the concrete-sort fixture emits");
    let module = std::fs::read_to_string(out.join("concrete_sort_argument.lean"))
        .expect("the module is written");
    for line in [
        "inductive List2 (A : Type) where\n",
        "inductive Pair2 (A : Type) (B : Type) where\n",
        "inductive Tree (A : Type) where\n",
        "inductive Vec (A : Type) : Nat → Type where\n",
        "inductive Wrap where\n",
        "theorem Wrap_wrap_injective (f0 : List2 ℤ) (g0 : List2 ℤ)",
        "inductive Wrap2 where\n",
        "theorem Wrap2_w_injective (f0 : Pair2 ℤ ℚ) (g0 : Pair2 ℤ ℚ)",
        "def Head (xs : Datatype.List2 ℤ) : ℤ :=",
        "def Length (xs : Datatype.List2 ℤ) : ℤ :=",
        "def Fst (p : Datatype.Pair2 ℤ ℚ) : ℤ :=",
        "def Pay (t : Datatype.Tree ℤ) : ℤ :=",
        "def HeadV {n : Datatype.Nat} (v : Datatype.Vec ℤ (Datatype.Nat.succ n)) : ℤ :=",
        "def Nested (xs : Datatype.List2 ℤ) : ℤ :=",
        "theorem List2_head_self",
        "def Unwrap (w : Datatype.Wrap) : ℤ :=",
        "def Unwrap2 (w : Datatype.Wrap2) : ℤ :=",
        "theorem Wrap_cons",
        "theorem Wrap2_mk",
        "| Datatype.List2.cons a (Datatype.List2.cons b rest) => b",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The concrete-sort fixture builds under the pin: the instantiated definitions, nested patterns,
/// induction and the ordinary applied-sort fields all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_concrete_sort_argument_fixture_builds_in_lean() {
    let scratch = Scratch::new("concrete-sort-argument-lean");
    let (_, module) = certified_direct(
        &scratch,
        "concrete_sort_argument.ledger",
        "concrete_sort_argument",
    );
    for line in [
        "inductive List2 (A : Type) where",
        "def Head (xs : Datatype.List2 ℤ) : ℤ",
        "def Length",
        "def Fst (p : Datatype.Pair2 ℤ ℚ)",
        "def Pay (t : Datatype.Tree ℤ)",
        "def HeadV",
        "def Nested",
        "theorem List2_head_self",
        "inductive Wrap where",
        "inductive Wrap2 where",
        "def Unwrap",
        "def Unwrap2",
        "theorem Wrap_cons",
        "theorem Wrap2_mk",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A nested declaration through a declared container with several recursive positions and a fixed
/// declared-sort position: the nested inductives emit both occurrences, and the auxiliary motive
/// assumes the motive at each recursive position with no assumption at the fixed `List2(A)` field.
#[test]
fn a_multi_occurrence_container_emits_its_nested_inductives_and_auxiliary_motives() {
    let scratch = Scratch::new("container-multi-occurrence-emit");
    let main = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/container_multi_occurrence.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the multi-occurrence fixture emits");
    let module = std::fs::read_to_string(out.join("container_multi_occurrence.lean"))
        .expect("the module is written");
    for line in [
        "inductive Tree (A : Type) where\n  | leaf : Tree A\n  | node : Two (Tree A) (Tree A) → Tree A\n",
        "inductive Tree2 (A : Type) where\n  | leaf : Tree2 A\n  | node : Two (Tree2 A) (List2 A) → Tree2 A\n",
        "theorem Tree_principle",
        "(∀ b0, b0 ∈ (Set.univ : Set (Tree A)) → (∀ b1, b1 ∈ (Set.univ : Set (Tree A)) → ((P b0) → ((P b1) → (Two.two b0 b1 ∈ S)))))",
        "(fun b0 b1 i0 i1 => by intro S hS hclosed; exact hclosed b0 (by simp) b1 (by simp) i0 i1)",
        "theorem Tree2_principle",
        "(∀ b0, b0 ∈ (Set.univ : Set (Tree2 A)) → (∀ b1, b1 ∈ (Set.univ : Set (List2 A)) → ((P b0) → (Two.two b0 b1 ∈ S))))",
        "(fun b0 b1 i0 => by intro S hS hclosed; exact hclosed b0 (by simp) b1 (by simp) i0)",
        "| Datatype.Tree.node (Datatype.Two.two l r) => (((1 : ℤ) + Count l) + Count r)",
        "| Datatype.Tree2.node (Datatype.Two.two l xs) => (((1 : ℤ) + Count2 l) + Len xs)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The multi-occurrence fixture with Lean behind it: both nested inductives, their principles,
/// the laws and the structural definitions build under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_multi_occurrence_container_fixture_builds_in_lean() {
    let scratch = Scratch::new("container-multi-occurrence-lean");
    let (_, module) = certified_direct(
        &scratch,
        "container_multi_occurrence.ledger",
        "container_multi_occurrence",
    );
    for line in [
        "inductive Tree (A : Type) where",
        "inductive Tree2 (A : Type) where",
        "theorem Tree_principle",
        "theorem Tree2_principle",
        "def Count",
        "def Count2",
        "theorem Count_node",
        "theorem Count2_node",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A value-parameterized declared sort at concrete sort and value arguments emits the concrete
/// `BoxV ℤ (3)` type in constructor terms, set constants, fields, matches and memberships.
#[test]
fn concrete_value_parameters_emit_their_concrete_sort_and_value_arguments() {
    let scratch = Scratch::new("concrete-valueparam-emit");
    let main =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/concrete_valueparam.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the concrete value-parameter fixture emits");
    let module = std::fs::read_to_string(out.join("concrete_valueparam.lean"))
        .expect("the module is written");
    for line in [
        "inductive BoxV (A : Type) (x : ℤ) where",
        "inductive BoxF (A : Type) (x : ℤ) where",
        "| boxf : ℤ → BoxF A x",
        "inductive Box2 (A : Type) (B : Type) (x : ℤ) where",
        "inductive Wrap (A : Type) where",
        "| wrap : BoxV A 3 → Wrap A",
        "def BoxV_value (u : Datatype.BoxV ℤ (3)) : ℤ :=",
        "theorem BoxV_member: (Datatype.BoxV.boxv : Datatype.BoxV ℤ (3))",
        "theorem BoxF_member: (Datatype.BoxF.boxf (0 : ℤ) : Datatype.BoxF ℤ (3))",
        "theorem Vec_member: (Datatype.Vec.vnil : Datatype.Vec ℤ (Datatype.Nat.zero))",
        "theorem Id_member_Z (k : Datatype.Nat) : (Datatype.Id.refl k : Datatype.Id ℤ (k) (k))",
        "theorem BoxV_given (u : Datatype.BoxV ℤ (3)) (h1 : u = (Datatype.BoxV.boxv : Datatype.BoxV ℤ (3)))",
        "theorem BoxV_value_boxv: (3 : ℤ) = (3 : ℤ)",
        "theorem Wrap_self (w : Datatype.Wrap ℤ) : w = w",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The concrete value-parameter fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_concrete_valueparam_fixture_builds_in_lean() {
    let scratch = Scratch::new("concrete-valueparam-lean");
    let (_, module) = certified_direct(
        &scratch,
        "concrete_valueparam.ledger",
        "concrete_valueparam",
    );
    for line in [
        "inductive BoxV (A : Type) (x : ℤ) where",
        "| wrap : BoxV A 3 → Wrap A",
        "theorem BoxV_member: (Datatype.BoxV.boxv : Datatype.BoxV ℤ (3))",
        "theorem Vec_member: (Datatype.Vec.vnil : Datatype.Vec ℤ (Datatype.Nat.zero))",
        "theorem BoxV_value_boxv: (3 : ℤ) = (3 : ℤ)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Declaration index terms normalize through `let`, a decided `cond` and a decided `match` in
/// data constraints, computed fields and relation index columns.
#[test]
fn index_terms_normalize_and_emit_their_nat_and_int_indices() {
    let scratch = Scratch::new("index-normalized-emit");
    let main =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/index_normalized.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the index-normalized fixture emits");
    let module =
        std::fs::read_to_string(out.join("index_normalized.lean")).expect("the module is written");
    for line in [
        "inductive LetNat (A : Type) : Nat → Type where",
        " | let_nat : LetNat A (Nat.succ Nat.zero)",
        "inductive CondNat (A : Type) : Nat → Type where",
        " | cond_nat : CondNat A (Nat.succ Nat.zero)",
        "inductive MatchNat (A : Type) : Nat → Type where",
        " | match_nat : MatchNat A (Nat.succ Nat.zero)",
        "inductive LetInt : ℤ → Type where",
        " | let_int : LetInt 2",
        "inductive CondInt : ℤ → Type where",
        " | cond_int : CondInt 1",
        "inductive MatchInt : ℤ → Type where",
        " | match_int : MatchInt 1",
        "inductive Wrap where",
        " | wrap : Vec ℤ Nat.zero → Wrap",
        "inductive WrapCond where",
        " | wrapc : Vec ℤ Nat.zero → WrapCond",
        "inductive WrapMatch where",
        " | wrapm : Vec ℤ Nat.zero → WrapMatch",
        "inductive R : Datatype.Vec ℤ (Datatype.Nat.zero) → Prop where",
        "inductive RC : Datatype.Vec ℤ (Datatype.Nat.succ Datatype.Nat.zero) → Prop where",
        "theorem R_holds: Datatype.R (Datatype.Vec.vnil : Datatype.Vec ℤ (Datatype.Nat.zero))",
        "theorem RC_holds: Datatype.RC (Datatype.Vec.vcons (0 : ℤ) (Datatype.Vec.vnil : Datatype.Vec ℤ (Datatype.Nat.zero)))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The index-normalized fixture builds under the pin: the normalized Nat and Int indices and the
/// relation columns reduce to their decided constructor and numeral forms.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_index_normalized_fixture_builds_in_lean() {
    let scratch = Scratch::new("index-normalized-lean");
    let (_, module) = certified_direct(&scratch, "index_normalized.ledger", "index_normalized");
    for line in [
        " | let_nat : LetNat A (Nat.succ Nat.zero)",
        " | cond_nat : CondNat A (Nat.succ Nat.zero)",
        " | match_nat : MatchNat A (Nat.succ Nat.zero)",
        " | let_int : LetInt 2",
        " | cond_int : CondInt 1",
        " | match_int : MatchInt 1",
        "inductive Wrap where",
        "inductive R : Datatype.Vec ℤ (Datatype.Nat.zero) → Prop where",
        "theorem R_holds",
        "theorem RC_holds",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Explicit fallbacks emit as the caller's terms, with no `Inhabited` instance or default
/// binder anywhere.
#[test]
fn explicit_fallbacks_emit_without_inhabited_instances() {
    let scratch = Scratch::new("explicit-fallback-emit");
    let main =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/explicit_fallback.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the explicit-fallback fixture emits");
    let module =
        std::fs::read_to_string(out.join("explicit_fallback.lean")).expect("the module is written");
    for line in [
        "theorem Nth_int",
        "theorem Nth_real",
        "theorem Nth_set",
        "theorem Nth_product",
        "theorem Nth_any",
        "theorem Nth_carrier",
        "theorem Nth_cycle",
        "theorem Nth_tagged",
        "theorem Nth_vec",
        "theorem The_product",
        "theorem The_cycle",
        "theorem The_tagged",
        "theorem Nth_nil_nat",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("Inhabited"), "{module}");
    assert!(!module.contains("instance"), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// The explicit-fallback fixture builds under the pin with no `Inhabited` instance.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_explicit_fallback_fixture_builds_in_lean() {
    let scratch = Scratch::new("explicit-fallback-lean");
    let (_, module) = certified_direct(&scratch, "explicit_fallback.ledger", "explicit_fallback");
    for line in [
        "theorem Nth_int",
        "theorem Nth_set",
        "theorem Nth_any",
        "theorem Nth_cycle",
        "theorem The_cycle",
        "theorem Nth_tagged",
        "theorem Nth_vec",
        "theorem Nth_nil_nat",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("Inhabited"), "{module}");
    assert!(!module.contains("sorry"), "{module}");
}

/// Pattern bindings in `let` emit the substituted body: a top-level name writes its value, a
/// wildcard writes the body alone, and a constructor pattern writes the match reading each field.
#[test]
fn let_pattern_bindings_emit_the_substituted_bodies() {
    let scratch = Scratch::new("let-pattern-emit");
    let main = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/let_pattern.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the let-pattern fixture emits");
    let module =
        std::fs::read_to_string(out.join("let_pattern.lean")).expect("the module is written");
    for line in [
        "theorem Formula_pair",
        "(match p with |",
        "theorem Formula_mark (m : Datatype.Mark) : (match m with | Datatype.Mark.mkp",
        "theorem Formula_nested (w : Datatype.Wrap) : (match w with | Datatype.Wrap.wr",
        "theorem Formula_wild: (2 : ℤ) = (2 : ℤ)",
        "theorem Prod_sum_pair (a : ℤ) (b : ℤ) : (a + b) = (a + b)",
        "theorem Mark_head",
        "theorem Wrap_head",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The let-pattern fixture builds under the pin: each definition and formula over a product, a
/// one-constructor declared sort, a nested pattern, a name and a wildcard typechecks.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_let_pattern_fixture_builds_in_lean() {
    let scratch = Scratch::new("let-pattern-lean");
    let (_, module) = certified_direct(&scratch, "let_pattern.ledger", "let_pattern");
    for line in [
        "theorem Prod_sum_pair",
        "theorem Mark_head",
        "theorem Wrap_head",
        "theorem Three_any",
        "theorem Bump_any",
        "theorem Formula_pair",
        "theorem Formula_mark",
        "theorem Formula_nested",
        "theorem Formula_wild",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A `let`-bound constructor scrutinee emits the normalized match: the substitution reaches the
/// scrutinee, so the constructor-headed dependent matches reduce and a let-bound variable still
/// emits the match over the variable.
#[test]
fn a_let_bound_scrutinee_emits_the_normalized_scrutinee_match() {
    let scratch = Scratch::new("let-scrutinee-emit");
    let main =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/let_scrutinee_match.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the let-scrutinee fixture emits");
    let module = std::fs::read_to_string(out.join("let_scrutinee_match.lean"))
        .expect("the module is written");
    for line in [
        "theorem LetVec_val",
        "theorem Let_nat",
        "theorem Nested_let",
        "theorem Let_product",
        "theorem Direct_nat",
        "theorem Direct_product",
        "theorem Let_match_var (x : Datatype.Nat) : (match x with | Datatype.Nat.zero",
        "theorem Direct_product (a : ℤ) (b : ℤ) : a = a",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The let-scrutinee fixture builds under the pin: the dependent matches under let, their
/// normalized Lean matches and the direct X3 forms all typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_let_scrutinee_fixture_builds_in_lean() {
    let scratch = Scratch::new("let-scrutinee-lean");
    let (_, module) = certified_direct(
        &scratch,
        "let_scrutinee_match.ledger",
        "let_scrutinee_match",
    );
    for line in [
        "theorem LetVec_val",
        "theorem Let_nat",
        "theorem Nested_let",
        "theorem Let_product",
        "theorem Direct_nat",
        "theorem Direct_product",
        "theorem Let_match_var",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A declared carrier as an index sort emits the carrier type, the indexed inductive with the
/// carrier index at `B`, its fresh carrier argument implicit, and the law and lemma statements.
#[test]
fn an_index_at_a_declared_carrier_emits_its_inductives_and_laws() {
    let scratch = Scratch::new("carrier-index-emit");
    let main = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/carrier_index.ledger");
    let out = scratch.join("lean");
    emit(&[main], &out).expect("the carrier-index fixture emits");
    let module =
        std::fs::read_to_string(out.join("carrier_index.lean")).expect("the module is written");
    for line in [
        "inductive Bad (A : Type) : B → Type where\n  | c : {k : B} → Bad A k",
        "inductive EqB (A : Type) : B → B → Type where\n  | refl : {k : B} → EqB A k k",
        "inductive TwoB (A : Type) : B → Type where\n  | left : {k : B} → A → TwoB A k\n  | right : {k : B} → TwoB A k",
        "theorem TwoB_left_injective {A : Type} {k : B}",
        "theorem Bad_principle",
        "theorem EqB_principle",
        "theorem TwoB_left_injective",
        "theorem TwoB_apart",
        "theorem TwoB_keep_left",
        "(Datatype.Bad.c : Datatype.Bad α8 (j))",
        "(Datatype.EqB.refl : Datatype.EqB α15 (k) (k))",
        "(Datatype.TwoB.left x : Datatype.TwoB α25 (k))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The carrier-index fixture builds under the pin: the carrier-indexed inductives, their laws and
/// the laws, matches and induction at the declared carrier typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_carrier_index_fixture_builds_in_lean() {
    let scratch = Scratch::new("carrier-index-lean");
    let (_, module) = certified_direct(&scratch, "carrier_index.ledger", "carrier_index");
    for line in [
        "inductive Bad (A : Type) : B → Type where",
        "inductive EqB (A : Type) : B → B → Type where",
        "inductive TwoB (A : Type) : B → Type where",
        "theorem Bad_principle",
        "theorem EqB_principle",
        "theorem TwoB_left_injective",
        "theorem TwoB_apart",
        "theorem TwoB_keep_left",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A relation with a value-parameterized column emits a dependent `Prop` inductive whose codomain
/// binds the earlier column, with the constructor's value parameter inferred from that codomain.
#[test]
fn the_relation_valueparam_fixture_emits_its_dependent_inductive_and_clauses() {
    let scratch = Scratch::new("relation-valueparam-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/relation_valueparam.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the value-parameterized relation fixture emits");
    let module = std::fs::read_to_string(out.join("relation_valueparam.lean"))
        .expect("the module is written");
    for line in [
        "inductive R {α1 : Type} : (x : α1) → Datatype.Tagged α1 (x) → Prop where",
        "| base : ∀ (x : α1), Datatype.R x (Datatype.Tagged.tagged : Datatype.Tagged α1 (x))",
        "theorem R_base ",
        "theorem R_intro ",
        "theorem R_refl ",
        "Datatype.R.rec (motive := fun x u _ =>",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The value-parameterized relation builds under the pin: its dependent inductive, clauses and
/// relation induction typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_relation_valueparam_fixture_builds_in_lean() {
    let scratch = Scratch::new("relation-valueparam-lean");
    let (_, module) = certified_direct(
        &scratch,
        "relation_valueparam.ledger",
        "relation_valueparam",
    );
    for line in [
        "inductive R {α1 : Type} : (x : α1) → Datatype.Tagged α1 (x) → Prop where",
        "theorem R_base ",
        "theorem R_intro ",
        "theorem R_refl ",
        "Datatype.R.rec",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A mutual relation block emits one Lean `mutual inductive` block, its clause theorems and the
/// joint `relation_induction` with one motive per block relation.
#[test]
fn mutual_relations_emit_one_lean_mutual_inductive_block() {
    let scratch = Scratch::new("mutual-relation-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/mutual_relation.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the mutual relation fixture emits");
    let module =
        std::fs::read_to_string(out.join("mutual_relation.lean")).expect("the module is written");
    for line in [
        "mutual\n",
        "inductive Even : Datatype.Nat → Prop where",
        "| even_zero : Datatype.Even Datatype.Nat.zero",
        "| even_succ : ∀ (k : Datatype.Nat), Datatype.Odd k → Datatype.Even (Datatype.Nat.succ k)",
        "inductive Odd : Datatype.Nat → Prop where",
        "| odd_succ : ∀ (k : Datatype.Nat), Datatype.Even k → Datatype.Odd (Datatype.Nat.succ k)",
        "theorem Even_even_zero ",
        "theorem Even_even_succ ",
        "theorem Odd_odd_succ ",
        "theorem Even_refl ",
        "(motive_1 := fun n _ => Datatype.Even n)",
        "(motive_2 := fun n _ => Datatype.Odd n)",
        "Datatype.Even.rec",
        "Datatype.Odd.rec",
        "And.intro",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The mutual relation fixture builds under the pin: the mutual inductive block, its clause laws
/// and the joint relation induction typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_mutual_relation_fixture_builds_in_lean() {
    let scratch = Scratch::new("mutual-relation-lean");
    let (_, module) = certified_direct(&scratch, "mutual_relation.ledger", "mutual_relation");
    for line in [
        "mutual\n",
        "inductive Even : Datatype.Nat → Prop where",
        "inductive Odd : Datatype.Nat → Prop where",
        "theorem Even_refl ",
        "And.intro",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A quotient over a first-order base emits `Quot`/`Setoid` at each base sort, parameterizes `Q` by
/// its base sort parameter, and emits `Quot.lift` for a `List2` description.
#[test]
fn quotients_over_first_order_base_sorts_emit_their_lean_types() {
    let scratch = Scratch::new("quotient-bases-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/quotient_bases.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the quotient-bases fixture emits");
    let module =
        std::fs::read_to_string(out.join("quotient_bases.lean")).expect("the module is written");
    for line in [
        "def IntMod_setoid : Setoid ℤ where",
        "abbrev IntMod : Type := Quot IntMod_setoid.r",
        "def SetMod_setoid : Setoid (Set ℤ) where",
        "def SeqMod_setoid : Setoid (List ℤ) where",
        "def ProdMod_setoid : Setoid (ℤ × ℚ) where",
        "def ListMod_setoid : Setoid (Datatype.List2 ℤ) where",
        "def BoxMod_setoid : Setoid (Datatype.BoxV ℤ (3)) where",
        "def Q_setoid {α",
        ": Setoid (List α",
        "abbrev Q (α",
        ") : Type := Quot (@Q_setoid α",
        "def Gen_q {α",
        "theorem Q_q_eq {α",
        "let g : ListMod → ℤ := Quot.lift f",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The quotient-bases fixture builds under the pin: every base sort's quotient, the parameterized
/// `Q`, and both lift descriptions typecheck.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_bases_fixture_builds_in_lean() {
    let scratch = Scratch::new("quotient-bases-lean");
    let (_, module) = certified_direct(&scratch, "quotient_bases.ledger", "quotient_bases");
    for line in [
        "def IntMod_setoid : Setoid ℤ where",
        "def SetMod_setoid : Setoid (Set ℤ) where",
        "def SeqMod_setoid : Setoid (List ℤ) where",
        "def ProdMod_setoid : Setoid (ℤ × ℚ) where",
        "def ListMod_setoid : Setoid (Datatype.List2 ℤ) where",
        "def BoxMod_setoid : Setoid (Datatype.BoxV ℤ (3)) where",
        "abbrev Q (α",
        "theorem Q_q_eq {α",
        "let g : ListMod → ℤ := Quot.lift f",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Quotient sorts in first-order sort positions emit the quotient's own type as the Lean set
/// constant and as data field/value-parameter types.
#[test]
fn quotient_sorts_in_first_order_positions_emit_their_lean_types() {
    let scratch = Scratch::new("quotient-sort-positions-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/quotient_sort_positions.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the quotient sort-positions fixture emits");
    let module = std::fs::read_to_string(out.join("quotient_sort_positions.lean"))
        .expect("the module is written");
    for line in [
        "theorem IntMod_all (c : IntMod) : ∀ d, d ∈ (Set.univ : Set IntMod) → (d = d)",
        "inductive WrapIM where",
        "inductive BoxIM (k : IntMod) where",
        "theorem Q_int_all (c : Q ℤ) : ∀ d, d ∈ (Set.univ : Set (Q ℤ)) → (d = d)",
        "inductive WrapQI where",
        "inductive BoxQI (k : Q ℤ) where",
        "axiom Classify : Q ℤ → ℤ",
        "axiom HasQI : Q ℤ → Prop",
        "theorem QI_mem (c : Q ℤ) : c ∈ (Set.univ : Set (Q ℤ))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The quotient sort-positions fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_sort_positions_fixture_builds_in_lean() {
    let scratch = Scratch::new("quotient-sort-positions-lean");
    let (_, module) = certified_direct(
        &scratch,
        "quotient_sort_positions.ledger",
        "quotient_sort_positions",
    );
    for line in [
        "theorem IntMod_all",
        "theorem Q_int_all",
        "theorem Q_int_mem",
        "theorem Q_gen_all",
        "inductive WrapQI where",
        "inductive BoxQI (k : Q ℤ) where",
        "theorem QI_mem",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A quotient with a value parameter emits the value binder on the setoid, quotient sort, class
/// map, representative, generated laws and `quotient_lift` using that base value.
#[test]
fn quotient_value_parameters_emit_their_value_binders() {
    let scratch = Scratch::new("quotient-valueparam-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/quotient_valueparam.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the quotient value-parameter fixture emits");
    let module = std::fs::read_to_string(out.join("quotient_valueparam.lean"))
        .expect("the module is written");
    for line in [
        "def Q_setoid {α",
        ": Setoid (Datatype.BoxV α",
        " (n)) where",
        "r := fun a b => Datatype.SameBox n a b",
        "abbrev Q (α",
        ": Type) (n : ℤ) : Type := Quot (@Q_setoid α",
        " n).r",
        "def Q_q {α",
        " {n : ℤ} (a : Datatype.BoxV α",
        " (n)) : Q α",
        " n := Quot.mk (@Q_setoid α",
        " n).r a",
        "theorem Q_q_eq {α",
        " {n : ℤ} (a b : Datatype.BoxV α",
        " n) :",
        "(Q_q a = Q_q b → Datatype.SameBox n a b)",
        "noncomputable def Q_rep {α",
        " {n : ℤ} (c : Q α",
        " n) : Datatype.BoxV α",
        "theorem Q_rep_eq {α",
        "theorem Q_box_self",
        "theorem Q_rep_self",
        "theorem Q_lifted_const",
        "Datatype.SameBox n a b",
        "def Q_canon",
        "theorem Q_rep_class_canon",
        "theorem Q_rep_canon",
        "theorem Q_canon_rep",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The quotient value-parameter fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_value_parameter_fixture_builds_in_lean() {
    let scratch = Scratch::new("quotient-valueparam-lean");
    let (_, module) = certified_direct(
        &scratch,
        "quotient_valueparam.ledger",
        "quotient_valueparam",
    );
    for line in [
        "def Q_setoid {α",
        "abbrev Q (α",
        "def Q_q {α",
        "theorem Q_q_eq {α",
        "theorem Q_box_self",
        "theorem Q_rep_self",
        "theorem Q_lifted_const",
        "def Q_canon",
        "theorem Q_rep_class_canon",
        "theorem Q_rep_canon",
        "theorem Q_canon_rep",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A heterogeneous mutual relation block emits one `mutual inductive` block with each relation's
/// own index telescope, and the joint relation induction supplies one motive per member.
#[test]
fn heterogeneous_mutual_relations_emit_their_own_telescopes() {
    let scratch = Scratch::new("mutual-relation-hetero-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/mutual_relation_hetero.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the heterogeneous mutual relation fixture emits");
    let module = std::fs::read_to_string(out.join("mutual_relation_hetero.lean"))
        .expect("the module is written");
    for line in [
        "mutual\n",
        "inductive Even : Datatype.Nat → Prop where",
        "| even_succ : ∀ (k : Datatype.Nat), Datatype.Odd k k → Datatype.Even (Datatype.Nat.succ k)",
        "inductive Odd : Datatype.Nat → Datatype.Nat → Prop where",
        "| odd_succ : ∀ (k : Datatype.Nat), Datatype.Even k → Datatype.Odd k (Datatype.Nat.succ k)",
        "theorem Even_Odd_refl ",
        "(motive_1 := fun n _ => Datatype.Even n)",
        "(motive_2 := fun a b _ => Datatype.Odd a b)",
        "Datatype.Even.rec",
        "Datatype.Odd.rec",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A mutual relation block whose members list different relation parameters emits every member's
/// predicate parameters as leading indices in one `mutual inductive` block.
#[test]
fn heterogeneous_mutual_relation_parameters_emit_as_indices() {
    let scratch = Scratch::new("mutual-relation-parameters-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/mutual_relation_parameters.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the heterogeneous mutual relation parameter fixture emits");
    let module = std::fs::read_to_string(out.join("mutual_relation_parameters.lean"))
        .expect("the module is written");
    for line in [
        "mutual\n",
        "inductive Even : (P : Datatype.Nat → Prop) → Datatype.Nat → Prop where",
        "| even_zero : ∀ {P : Datatype.Nat → Prop}, Datatype.Even P Datatype.Nat.zero",
        "| even_succ : ∀ {P : Datatype.Nat → Prop} (k : Datatype.Nat), P k → Datatype.Odd k → Datatype.Even P (Datatype.Nat.succ k)",
        "inductive Odd : Datatype.Nat → Prop where",
        "| odd_succ : ∀ (k : Datatype.Nat), Datatype.Even Same1 k → Datatype.Odd (Datatype.Nat.succ k)",
        "theorem Even_even_zero (P : Datatype.Nat → Prop) : Datatype.Even P Datatype.Nat.zero",
        "theorem Even_even_succ (P : Datatype.Nat → Prop) (k : Datatype.Nat)",
        "theorem Odd_odd_succ (k : Datatype.Nat) : Datatype.Even Same1 k",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The heterogeneous mutual relation parameter fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_heterogeneous_mutual_relation_parameter_fixture_builds_in_lean() {
    let scratch = Scratch::new("mutual-relation-parameters-lean");
    let (_, module) = certified_direct(
        &scratch,
        "mutual_relation_parameters.ledger",
        "mutual_relation_parameters",
    );
    for line in [
        "mutual\n",
        "inductive Even : (P : Datatype.Nat → Prop) → Datatype.Nat → Prop where",
        "inductive Odd : Datatype.Nat → Prop where",
        "theorem Even_even_succ",
        "theorem Odd_odd_succ",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The heterogeneous mutual relation fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_heterogeneous_mutual_relation_fixture_builds_in_lean() {
    let scratch = Scratch::new("mutual-relation-hetero-lean");
    let (_, module) = certified_direct(
        &scratch,
        "mutual_relation_hetero.ledger",
        "mutual_relation_hetero",
    );
    for line in [
        "mutual\n",
        "inductive Even : Datatype.Nat → Prop where",
        "inductive Odd : Datatype.Nat → Datatype.Nat → Prop where",
        "theorem Even_Odd_refl ",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A value-parameterized quotient sort is emitted as a Lean set constant and at its value parameter
/// in a data field: `(Set.univ : Set (Q α n))` and `Q A n`.
#[test]
fn quotient_value_parameters_emit_in_set_constants_and_fields() {
    let scratch = Scratch::new("quotient-valueparam-positions-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/quotient_valueparam_positions.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the quotient value-parameter positions fixture emits");
    let module = std::fs::read_to_string(out.join("quotient_valueparam_positions.lean"))
        .expect("the module is written");
    for line in [
        "theorem Q_all {α",
        "(Set.univ : Set (Q α",
        "(n)))",
        "theorem Q_mem {α",
        "theorem Q_const3 {α",
        "(3)))",
        "theorem Q_comp {α",
        "inductive WrapQV (A : Type) (n : ℤ) where",
        "| wrapqv : Q A n → WrapQV A n",
        "inductive BoxQV (A : Type) (n : ℤ) (k : Q A n) where",
        "axiom ClassifyQV : Q α",
        "(3) → ℤ",
        "axiom HasQV : Q α",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The value-parameterized quotient positions fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_value_parameter_positions_fixture_builds_in_lean() {
    let scratch = Scratch::new("quotient-valueparam-positions-lean");
    let (_, module) = certified_direct(
        &scratch,
        "quotient_valueparam_positions.ledger",
        "quotient_valueparam_positions",
    );
    for line in [
        "theorem Q_all {α",
        "theorem Q_mem {α",
        "theorem Q_const3 {α",
        "theorem Q_comp {α",
        "inductive WrapQV (A : Type) (n : ℤ) where",
        "| wrapqv : Q A n → WrapQV A n",
        "axiom ClassifyQV : Q α",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Declared containers, nested sequence containers and mutual peer containers over indexed
/// families emit typed auxiliary indexed helpers instead of raw Lean nested inductives.
#[test]
fn indexed_containers_beyond_one_sequence_step_emit_helpers() {
    let scratch = Scratch::new("indexed-container-general-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/indexed_container_general.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the indexed container fixtures emit");
    let module = std::fs::read_to_string(out.join("indexed_container_general.lean"))
        .expect("the module is written");
    for line in [
        "inductive TreeBag_Seq",
        "inductive TreeSeqSeq_Seq",
        "inductive TreeSeqSeq_Seq_Seq",
        "inductive EvenBag_Seq",
        "inductive OddBag_Seq",
        "theorem TreeBag_principle",
        "theorem TreeSeqSeq_principle",
        "theorem EvenBag_OddBag_principle",
        "bempty",
        "badd",
        "def CountBag",
        "def CountTwo",
        "def ZeroBag",
        "theorem TreeBag_zero",
        "«S» ∈ 𝒫 (Set.univ : Set (TreeBag_Seq A k))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    // The emitted inductive fields are the typed helpers, never raw nested occurrences.
    assert!(
        module.contains("TreeBag_Seq A k"),
        "the declared-container field is not a helper: {module}"
    );
    assert!(
        module.contains("TreeSeqSeq_Seq_Seq A k"),
        "the nested-sequence field is not a helper: {module}"
    );
    assert!(
        module.contains("OddBag_Seq A k"),
        "the mutual peer container field is not a helper: {module}"
    );
    assert!(!module.contains("sorry"), "{module}");
}

/// The general indexed container fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_indexed_container_general_fixture_builds_in_lean() {
    let scratch = Scratch::new("indexed-container-general-lean");
    let (_, module) = certified_direct(
        &scratch,
        "indexed_container_general.ledger",
        "indexed_container_general",
    );
    for line in [
        "inductive TreeBag_Seq",
        "inductive TreeSeqSeq_Seq",
        "inductive TreeSeqSeq_Seq_Seq",
        "inductive EvenBag_Seq",
        "inductive OddBag_Seq",
        "TreeBag_Seq A k",
        "TreeSeqSeq_Seq_Seq A k",
        "OddBag_Seq A k",
        "def CountBag",
        "def CountEvenBag",
        "def CountOddBag",
        "def CountTwo",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A mutual block with differing value-parameter lists emits the common sort parameter and each
/// member's value parameters as leading indices, with its recurors and laws.
#[test]
fn mutual_data_differing_value_parameters_emit_indexed_block() {
    let scratch = Scratch::new("mutual-data-parameters-emit");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/data/mutual_data_parameters.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the differing mutual data parameter fixture emits");
    let module = std::fs::read_to_string(out.join("mutual_data_parameters.lean"))
        .expect("the module is written");
    for line in [
        "mutual",
        "inductive Even (C : Type) : ℤ → Type where",
        "inductive Odd (C : Type) : Type where",
        "theorem Even_principle",
        "theorem Odd_principle",
        "theorem Even_Odd_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The differing mutual data parameter fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_mutual_data_parameters_fixture_builds_in_lean() {
    let scratch = Scratch::new("mutual-data-parameters-lean");
    let (_, module) = certified_direct(
        &scratch,
        "mutual_data_parameters.ledger",
        "mutual_data_parameters",
    );
    for line in [
        "inductive Even (C : Type) : ℤ → Type where",
        "inductive Odd (C : Type) : Type where",
        "def CountEven",
        "def CountOdd",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// A quotient over a quotient sort and an indexed family at a quotient index emit the quotient's
/// own type as base and index, with the lift and the indexed laws.
#[test]
fn quotient_bases_and_quotient_indices_emit_their_lean_types() {
    let scratch = Scratch::new("quotient-base-index-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/quotient_base_index.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the quotient base/index fixture emits");
    let module = std::fs::read_to_string(out.join("quotient_base_index.lean"))
        .expect("the module is written");
    for line in [
        "def Q2_setoid",
        ": Setoid (Q α",
        "abbrev Q2 (α",
        "def Q2_q",
        "theorem Q2_q_eq",
        "noncomputable def Q2_rep",
        "theorem Q2_rep_eq",
        "theorem Q2_lifted_const",
        "inductive Ind (A : Type) : Q A 3 → Type where",
        "theorem Ind_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The quotient base/index fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_quotient_base_and_index_fixture_builds_in_lean() {
    let scratch = Scratch::new("quotient-base-index-lean");
    let (_, module) = certified_direct(
        &scratch,
        "quotient_base_index.ledger",
        "quotient_base_index",
    );
    for line in [
        "abbrev Q2 (α",
        "theorem Q2_lifted_const",
        "inductive Ind (A : Type) : Q A 3 → Type where",
        "theorem Ind_principle",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// An affine parity-impossible `absurd` arm emits the generalized index match with an `omega`
/// contradiction discharge.
#[test]
fn affine_parity_absurd_emits_generalized_match() {
    let scratch = Scratch::new("affine-parity-absurd-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/affine_parity_absurd.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the affine parity absurd fixture emits");
    let module = std::fs::read_to_string(out.join("affine_parity_absurd.lean"))
        .expect("the module is written");
    for line in [
        "def Step_at_one",
        "let «match.aux»",
        "False.elim (by omega)",
        "theorem Step_one_same",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The affine parity absurd fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_affine_parity_absurd_fixture_builds_in_lean() {
    let scratch = Scratch::new("affine-parity-absurd-lean");
    let (_, module) = certified_direct(
        &scratch,
        "affine_parity_absurd.ledger",
        "affine_parity_absurd",
    );
    for line in [
        "def Step_at_one",
        "let «match.aux»",
        "theorem Step_one_same",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// Non-container nested fields emit their declared applications and least-set principle premise.
#[test]
fn noncontainer_nested_fields_emit_their_types_and_principle() {
    let scratch = Scratch::new("noncontainer-nested-emit");
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/noncontainer_nested.ledger");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the non-container nested field fixture emits");
    let module = std::fs::read_to_string(out.join("noncontainer_nested.lean"))
        .expect("the module is written");
    for line in [
        "inductive Pair (A : Type) (B : Type)",
        "inductive Bad (A : Type)",
        "Pair A (Bad A)",
        "theorem Bad_principle",
        "S ∈ 𝒫 (Set.univ : Set (Pair A (Bad A)))",
        "inductive SeqBad (A : Type)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}

/// The non-container nested field fixture builds under the pin.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_noncontainer_nested_fields_fixture_builds_in_lean() {
    let scratch = Scratch::new("noncontainer-nested-lean");
    let (_, module) = certified_direct(
        &scratch,
        "noncontainer_nested.ledger",
        "noncontainer_nested",
    );
    for line in [
        "inductive Bad (A : Type)",
        "theorem Bad_principle",
        "inductive BadBox (A : Type)",
        "inductive SeqBad (A : Type)",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
    assert!(!module.contains("sorry"), "{module}");
}
