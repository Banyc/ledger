//! A definition by structural recursion: the equations it states hold by reduction, and the two the
//! law library needs check. `docs/shape.md` §2.4 states what a definition is and what it trusts.

mod harness;

use harness::{Scratch, run, tree};

/// The two equations `Length` states hold by reduction: `eq_refl` closes each, so no lemma says so.
#[test]
fn a_definition_s_equations_hold_by_reduction() {
    let file = tree("functions/list_length.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   fun    Length"), "{text}");
    assert!(text.contains("ok   lemma Length_nil"), "{text}");
    assert!(text.contains("ok   lemma Length_cons"), "{text}");
    assert!(text.contains("4 checked, 0 refused"), "{text}");
}

/// The plan's measured line: a `match` over the built-in sequence checks, and its equations are the
/// rewrites `eq_refl` closes.
#[test]
fn a_definition_over_the_built_in_sequence_checks_and_reduces() {
    let file = tree("functions/seq_sum.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   fun    Sum"), "{text}");
    assert!(text.contains("ok   lemma Sum_nil"), "{text}");
    assert!(text.contains("ok   lemma Sum_cons"), "{text}");
    assert!(text.contains("3 checked, 0 refused"), "{text}");
}

/// A term the definition builds recurses on both of the node's recursive fields, and its equation
/// holds by reduction at every payload: the sort's parameter takes no part in the recursion.
#[test]
fn a_definition_over_two_recursive_fields_checks() {
    let file = tree("functions/tree_size.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   fun    Size"), "{text}");
    assert!(text.contains("ok   lemma Size_leaf"), "{text}");
    assert!(text.contains("3 checked, 0 refused"), "{text}");
}

/// A recursion that steps on an integer states the measure it descends on, and its equations are the
/// two the order's clauses give: the exponent at most zero is `1`, and one successor multiplies by
/// the base.
#[test]
fn a_measure_definition_checks_and_its_equations_reduce() {
    let file = tree("functions/int_pow.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   fun    Pow"), "{text}");
    assert!(text.contains("ok   lemma Pow_zero"), "{text}");
    assert!(text.contains("ok   lemma Pow_succ"), "{text}");
    assert!(text.contains("3 checked, 0 refused"), "{text}");
}

/// A recursion that steps on a pair of integers states the tuple of measures it descends on, and its
/// equations are the rewrites the clauses give.
#[test]
fn a_lexicographic_measure_definition_checks_and_reduces() {
    let file = tree("functions/lexicographic.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   fun    Ack"), "{text}");
    assert!(text.contains("ok   lemma Ack_zero"), "{text}");
    assert!(text.contains("2 checked, 0 refused"), "{text}");
}

/// The equations are a reduction and not a trusted statement: an equality the arms do not produce is
/// refused, so `Length(List_nil) = 0` holds because the rewrite made it `0 = 0` and for no other
/// reason.
#[test]
fn an_equation_the_arms_do_not_produce_is_refused() {
    let scratch = Scratch::new("function-eq");
    let file = scratch.write(
        "list.ledger",
        "data List(A) = nil | cons(A, List(A))\n\n\
         def Length(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => 1 + Length(xs)\n\n\
         lemma Length_nil:\n  prove: Length(List_nil) = 1\n  proof:\n    \
         1. Length(List_nil) = 1 by eq_refl\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("eq_refl states `t = t` for one term `t`"),
        "{text}"
    );
}

/// A definition's name is a name no declaration takes: a lemma of the same name, registered before
/// any body is checked, makes the definition the one refused.
#[test]
fn a_lemma_s_name_is_no_definition_s() {
    let scratch = Scratch::new("function-name");
    let file = scratch.write(
        "nat.ledger",
        "data Nat = zero | succ(Nat)\n\n\
         def Steps(n : Nat) : Int =\n  match n with\n  | zero => 0\n  | succ(m) => 1 + Steps(m)\n\n\
         lemma Steps:\n  prove: all n in Nat: n = n\n  proof:\n    \
         1. all n in Nat: n = n by all_intro\n      \
         2. n in Nat by intro\n      \
         3. n = n by eq_refl\n      \
         end\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("Steps is already a name, so it cannot be defined again"),
        "{text}"
    );
}

/// A relation is not a recursion: its clauses may close at a tuple its own columns build, and the
/// pair of laws it states are the introduction and the elimination. `Closure` grows a list, which no
/// recursion's arm can state, and `Length_closure` is the law a structural recursion reads off it.
#[test]
fn a_relation_s_clauses_are_its_introduction_and_its_elimination() {
    let file = tree("functions/reachable.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   rel    Reachable"), "{text}");
    assert!(text.contains("ok   lemma Reachable_refl"), "{text}");
    assert!(text.contains("ok   lemma Reachable_trans"), "{text}");
    assert!(text.contains("4 checked, 0 refused"), "{text}");
}

/// The clause names a citation writes are taken: a lemma of a relation's clause name is refused, so
/// one fact has one name.
#[test]
fn a_relation_s_clause_names_are_taken() {
    let scratch = Scratch::new("relation-clause-name");
    let file = scratch.write(
        "reachable.ledger",
        "data List(A) = nil | cons(A, List(A))\n\n\
         relation Reachable(R/2, a : List, b : List) =\n\
         \x20 | here: Reachable(R, a, a)\n\
         \x20 | step: R(a, c) && Reachable(R, c, b) => Reachable(R, a, b)\n\n\
         lemma Reachable_here(R/2, a):\n  prove: Reachable(R, a, a)\n  proof:\n    \
         1. Reachable(R, a, a) by Reachable_here()\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "Reachable_here is already a name, and it is the name of Reachable's clause here"
        ),
        "{text}"
    );
}

/// A measure that is a definition of the declaration.s own sort: `decreasing Size(t)` unfolds its
/// equations, so the decrease is their arithmetic, and the same line measures `Tree` at two sorts.
#[test]
fn a_measure_into_a_declared_sort_checks_from_a_definitions_equations() {
    let scratch = Scratch::new("size-measure");
    let main = harness::installed_file(&scratch, &tree("data/size_measure.ledger"), "size_measure");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    Count",
        "ok   fun    Count_set",
        "ok   fun    Deep",
        "ok   fun    Cut",
        "ok   lemma Count_leaf",
        "ok   lemma Count_node",
        "ok   lemma Deep_leaf",
        "ok   lemma Deep_node",
        "ok   lemma Cut_leaf",
        "12 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A mutual block whose definitions state one shared measure: each peer call is checked against the
/// block's measure at the caller's arm, and the tuple form decreases lexicographically at the first
/// differing position.
#[test]
fn a_mutual_block_with_one_shared_measure_checks() {
    let file = tree("data/mutual_measure.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   fun    A",
        "ok   fun    B",
        "ok   fun    C",
        "ok   fun    D",
        "ok   lemma A_zero",
        "ok   lemma A_succ",
        "ok   lemma C_zero",
        "ok   lemma C_succ",
        "9 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// The emission of that measure: Lean's `termination_by` reads the definition's value as a `Nat`, the
/// `decreasing_by` unfolds it and states its nonnegativity, and the theorem that states it stands
/// beside the definition's equations in the module that declares it.
#[test]
fn a_measure_into_a_declared_sort_emits_termination_by_the_definition() {
    let scratch = Scratch::new("size-measure-emit");
    let main = harness::installed_file(&scratch, &tree("data/size_measure.ledger"), "size_measure");
    let emitted = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &emitted.display().to_string(),
        &main.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let tree_module =
        std::fs::read_to_string(emitted.join("data/tree.lean")).expect("data/tree.lean");
    assert!(
        tree_module.contains(
            "theorem Size_nonneg {α122 : Type} (t : Datatype.Tree α122) : 0 ≤ Size t := by\n  \
             induction t with"
        ),
        "the nonnegativity of the measure is not stated beside its equations: {tree_module}"
    );
    assert!(
        tree_module
            .contains("termination_by (Size t).toNat\ndecreasing_by all_goals (first | omega | (dsimp only [Size]; ledger_sizes Size_nonneg))"),
        "the measure on `Leaves` is not Lean's termination: {tree_module}"
    );
    let module =
        std::fs::read_to_string(emitted.join("size_measure.lean")).expect("the module is written");
    assert!(
        module.contains(
            "termination_by (data.tree.Size t).toNat\ndecreasing_by all_goals (first | omega | \
             (dsimp only [data.tree.Size]; ledger_sizes data.tree.Size_nonneg))"
        ),
        "the citing definition does not read the measure's own module: {module}"
    );
    assert!(
        module.contains("def Count_set (t : data.tree.Datatype.Tree (Set (Set ℤ))) : ℤ"),
        "the same measure at a second instantiation is not emitted: {module}"
    );
    assert!(
        tree_module.contains("theorem Depth_nonneg ")
            && tree_module.contains("split_ifs <;> omega"),
        "the Max-valued measure has no nonnegativity theorem: {tree_module}"
    );
    for line in [
        "termination_by (data.tree.Depth t).toNat",
        "decreasing_by all_goals (first | omega | (dsimp only [data.tree.Depth]; ledger_sizes data.tree.Depth_nonneg))",
        "termination_by ((data.tree.Size t).toNat, (n).toNat)",
        "((try split_ifs) <;> (first | ledger_sizes data.tree.Size_nonneg | omega))",
    ] {
        assert!(module.contains(line), "`{line}` is not emitted: {module}");
    }
}
