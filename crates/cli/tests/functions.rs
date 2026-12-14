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
