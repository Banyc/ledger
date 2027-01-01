//! The fixtures about what the checker will not accept: one refusal per file, and the message it prints.

mod harness;

use harness::{Scratch, fixtures, run, tree};

#[test]
fn every_refusal_fixture_is_refused() {
    let files = fixtures("refusals");
    assert!(!files.is_empty(), "the refusal tree holds no fixture");
    for file in files {
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{file}: {text}");
        assert!(text.contains("FAIL"), "{file}: {text}");
    }
}

/// The message each refusal file must produce, so a refusal cannot pass for the wrong reason.
#[test]
fn each_refusal_names_its_reason() {
    let reasons = [
        ("boundary_term_family", "f is not a set"),
        (
            "boundary_quantified_relation",
            "R is a Int, not a statement",
        ),
        (
            "boundary_quantified_function",
            "f is a Int, not a statement",
        ),
        ("boundary_funext", "funext is not a lemma"),
        (
            "instantiation_elimination",
            "the given for Twin's clause 0 is `all S in power_set(power_set(Z)): nil = nil => nil \
             = nil`, and the step says `all S in power_set(power_set(A))",
        ),
        (
            "two_carriers_undetermined",
            "Both is declared over `B`, and no argument of this citation fixes it",
        ),
        (
            "two_carriers_contradicts",
            "Pair_same's parameter y is declared A, and the argument is Int",
        ),
        (
            "carrier_collides",
            "Pair2 is already a name, so it cannot be declared as a carrier",
        ),
        (
            "carrier_twice",
            "A is already a name, so it cannot be declared as a carrier",
        ),
        (
            "instantiation_undetermined",
            "Seq_self is declared over `A`, and no argument of this citation fixes it",
        ),
        (
            "instantiation_contradicts",
            "Cons_in's parameter xs is declared Seq<A>, and the argument is Seq<Set<Int>>",
        ),
        ("tampered", "arith does not decide"),
        ("entailment", "arith does not decide"),
        ("numbering", "comes where step"),
        ("unsupported", "the block opens on"),
        ("header", "opens a block, and no block is here"),
        ("naming", "names the fact it eliminates"),
        ("recursive", "mentions itself"),
        ("cycle", "refers to itself through another declaration"),
        ("shadowing", "names a definition and cannot also be bound"),
        ("set_as_statement", "names a value, not a statement"),
        ("leak", "is not in scope"),
        (
            "shadowed_intro",
            "names a definition and cannot also be bound",
        ),
        ("overflow", "arith does not decide"),
        (
            "open_proposition",
            "the argument for P must be a statement with no free variables, not 1",
        ),
        ("order_on_complex", "Complex is not ordered"),
        ("ring_on_a_complex_order", "Complex is not ordered"),
        ("product_of_variables", "rat_arith does not decide"),
        ("two_variables", "arith does not decide"),
        ("ring_on_a_symbol", "ring does not decide"),
        ("arith_on_rational", "arith reads Int, and 0/1 is a Rat"),
        (
            "arith_on_a_set",
            "arith reads Int, and {n in Z: 0 < n || 0 = n} is a Set<Int>",
        ),
        (
            "undeclared_name",
            "Short is in no table: not a predicate, a symbol, a macro, or a lemma parameter, so its \
             application is not a statement",
        ),
        (
            "parameter_shadows_a_definition",
            "Short names a definition and cannot also be bound",
        ),
        (
            "parameter_twice",
            "P is a parameter twice, and a name is one thing",
        ),
        ("parameter_sort_retarget", "Int is not Set<Int>"),
        ("cons_inj_sorts", "Int is not Rat"),
        (
            "real_constraint",
            "arith does not read Real: a real is the ring oracle's to decide",
        ),
        (
            "real_in_a_complex_sum",
            "rat_arith does not read Real: a real is the ring oracle's to decide",
        ),
        (
            "arith_on_an_opaque_sort",
            "arith does not read Any: an opaque sort is for stating, not deciding",
        ),
        (
            "rat_arith_on_an_opaque_sort",
            "rat_arith does not read Any: an opaque sort is for stating, not deciding",
        ),
        ("order_on_an_opaque_sort", "Any is not a number"),
        ("complex_axes", "rat_arith does not decide"),
        (
            "well_ordering_on_reals",
            "well_ordering reads Set<Int>, and {v in Real: 0 < v} is a Set<Real>",
        ),
        ("negation_overflow", "arith does not decide"),
        ("negated_equality", "arith does not decide"),
        ("negated_product", "arith does not decide"),
        (
            "ambiguous_name",
            "Draw is already a name, so it cannot be defined again",
        ),
        ("def_argument_arity", "def Pair takes 2 arguments, not 1"),
        (
            "def_argument_sort",
            "Reads_an_integer's parameter n is declared Int, and the argument is Set<Int>",
        ),
        ("def_argument_statement", "A has the wrong kind"),
        (
            "two_argument_predicate",
            "the argument for R names 0 holes, and the parameter takes 2",
        ),
        (
            "predicate_hole_twice",
            "the argument for R names `u` twice, and one hole is one variable",
        ),
        (
            "predicate_hole_not_free",
            "the argument for R names `w` as a hole, and it is not free in the statement",
        ),
        (
            "predicate_hole_left_free",
            "the argument for R has free variables the scope does not bind and the holes do not \
             name: `s`",
        ),
        (
            "repeated_argument",
            "Base's parameter a is cited twice, and one parameter is one argument",
        ),
        ("unknown_argument", "Base has no parameter z"),
        ("citation_out_of_scope", "step 3 is not in scope"),
        ("missing_premise", "Base needs 1 premises, and 0 were cited"),
        (
            "wrong_premise",
            "the premise the citation needs is `a = b`, and the step says `b = b`",
        ),
        ("wrong_kind", "a has the wrong kind"),
        (
            "citation_wrong_sort",
            "Product_one's parameter a is declared Int, and the argument is Rat",
        ),
        (
            "citation_narrower_sort",
            "C_zero's parameter a is declared Complex, and the argument is Int: a narrowed argument is \
             read at Complex, so the step has to be at that sort, and it is Int",
        ),
        (
            "citation_narrower_literal",
            "C_lit's parameter b is declared Complex, and the argument is Rat: a narrowed argument is \
             read at Complex, so the step has to be at that sort, and it is Rat",
        ),
        (
            "citation_narrower_premise",
            "F's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so premise 1 has to be at that sort, and it is Int",
        ),
        (
            "citation_narrower_disjunction",
            "H's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so the step has to be at that sort, and one it fills is Int",
        ),
        (
            "citation_narrower_premise_disjunction",
            "M's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so premise 1 has to be at that sort, and one it fills is Int",
        ),
        (
            "citation_narrower_comprehension",
            "K's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so the step has to be at that sort, and it is Int",
        ),
        (
            "citation_narrower_comprehension_set",
            "L's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so the step has to be at that sort, and one it fills is Int",
        ),
        (
            "citation_narrower_comprehension_premise",
            "F's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so premise 1 has to be at that sort, and it is Int",
        ),
        (
            "citation_narrower_not",
            "N's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so the step has to be at that sort, and it is Int",
        ),
        (
            "citation_narrower_implication",
            "I's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so the step has to be at that sort, and one it fills is Int",
        ),
        (
            "citation_narrower_term",
            "Nt's parameter a is declared Complex, and the argument is Int: a narrowed argument is read \
             at Complex, so the step has to be at that sort, and it is Int",
        ),
        (
            "citation_wider_parameter",
            "W's parameter a is declared Int, and the argument is Rat",
        ),
        (
            "citation_conclusion",
            "the lemma's conclusion is `a = a`, and the step says `a = b`",
        ),
        (
            "source_and_proof",
            "Both carries both a proof and a source, and a lemma is one or the other",
        ),
        (
            "proof_and_source",
            "Both carries both a proof and a source, and a lemma is one or the other",
        ),
        (
            "symbol_wrong_sort",
            "symbol zeta argument 1 has sort Int, and its signature says Complex",
        ),
        (
            "predicate_wrong_sort",
            "predicate Short argument 1 has sort Int, and its signature says Complex",
        ),
        (
            "symbol_as_statement",
            "zeta is a symbol, and its application is a term, not a statement",
        ),
        (
            "symbol_as_binder",
            "Zero_dimensional is a symbol, and cannot also be bound",
        ),
        (
            "capture",
            "y is bound by `all y in Z`, and cannot also be bound",
        ),
        (
            "binder_shadows_a_parameter",
            "k is in scope, and cannot also be bound",
        ),
        ("let_escape", "y is not in scope"),
        ("let_shadow", "x is in scope, and cannot also be bound"),
        ("let_bound_ill_sorted", "z is not in scope"),
        (
            "citation_reads_a_rebound_name",
            "step 1 states `k in Z`, and the block that \
             cites it binds k again",
        ),
        ("induction_element_set", "the given for cons is `all f0"),
        (
            "induction_subset",
            "data_induction concludes over a declared sort, and `{y in Seq Int: 0 < length(y)}` names \
             none",
        ),
        ("induction_tail", "the given for cons is"),
        (
            "induction_conclusion",
            "data_induction concludes over a declared sort, and `Z` names none",
        ),
        (
            "induction_predicate",
            "the argument for P must have one free variable, and this one is a statement",
        ),
        (
            "induction_two_holes",
            "the argument for P must have one free variable the scope does not bind, and this one \
             has 2: `u`, `v`",
        ),
        (
            "induction_fixed_name_is_the_applied",
            "the argument for P fixes `n`, and `n` names it",
        ),
        (
            "induction_two_arguments",
            "data_induction's parameter P is cited twice, and one parameter is one argument",
        ),
        (
            "stray_argument",
            "eq_refl takes no schema argument, and this line supplies 1",
        ),
        (
            "block_argument",
            "all_intro takes no schema argument, and this line supplies 1",
        ),
        (
            "opening_argument",
            "intro takes no schema argument, and this line supplies 1",
        ),
        ("nil_at_an_open_sort", "has no element sort pinned"),
        ("nil_no_cons_head_writes", "has no element sort pinned"),
        (
            "occurs",
            "?1 occurs in Set<?1>, and no binding makes a sort its own part",
        ),
        (
            "pair_set_of_a_number",
            "pair_set takes a set of second components, and `1` is Int",
        ),
        (
            "eq_subst_normal_forms_differ",
            "the statement with the equal term replaced is `1 + length(ys) = 1`, and the step says \
             `length(xs) = 0`",
        ),
        (
            "data_forward_use",
            "Tree_leaf comes before its declaration: `data Tree(A) = leaf | node(Tree(A), A, \
               Tree(A))` introduces it below this line",
        ),
        (
            "data_field_arguments",
            "step's field writes Deck(A, A) and the declared sort is Deck(A), so a recursive field is \
             the declared sort at the declaration's own parameters",
        ),
        (
            "data_two_instantiations",
            "fork's field writes Two(S) and the declared sort is Two(A), so a parameter varies between \
             the declaration and its recursive field",
        ),
        (
            "data_field_sort",
            "step's field writes D(B) and the declared sort is D(A), so a parameter varies between the \
             declaration and its recursive field",
        ),
        (
            "data_indexed_family",
            "step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a parameter varies \
             between the declaration and its recursive field",
        ),
        (
            "data_index_undetermined",
            "c's constraint `n = k - k` mentions k, which no field's index binds, so it does not \
             determine the constructor's result index",
        ),
        (
            "data_index_fresh_non_affine",
            "c's constraint `n = k * k` is not affine, and an Int index constraint is affine over \
             Int variables and numerals",
        ),
        (
            "data_index_fresh_outside",
            "c's constraint `n = Box_box(k)` writes Box_box(k), and an Int index constraint is \
             integer arithmetic over Int variables and numerals",
        ),
        (
            "data_index_field_outside",
            "c's recursive field is at index k, and its constraint `n = 0` puts the result index \
             outside that field's index",
        ),
        (
            "data_index_sort",
            "Bad's index n is written at Seq Int, and an indexed family's index is an Int: a sort \
             index (a family indexed by types) stays out of scope",
        ),
        (
            "data_index_sort_parameters",
            "Bad's index n is written at Bag(B), and an indexed family's index is an Int or a declared \
             data sort applied to first-order sort arguments: a sort index (a family indexed by \
             types) stays out of scope",
        ),
        (
            "data_index_sort_argument",
            "Bad's index n is written at Bag(Int, Int), and an indexed family's index is an Int or a \
             declared data sort applied to first-order sort arguments: a sort index (a family indexed \
             by types) stays out of scope",
        ),
        (
            "data_index_product",
            "Bad's index n is written at Int * Rat, and an indexed family's index is an Int: a sort \
             index (a family indexed by types) stays out of scope",
        ),
        (
            "data_index_sort_sequence",
            "Bad's index n is written at Seq A, and an indexed family's index is an Int: a sort index \
             (a family indexed by types) stays out of scope",
        ),
        (
            "data_index_set",
            "Bad's index n is written at Set Int, and an indexed family's index is an Int: a sort \
             index (a family indexed by types) stays out of scope",
        ),
        (
            "data_index_carrier",
            "Bad's constraint `n = 0` writes 0, and the carrier index B has no constructors, \
             arithmetic or numeral reading",
        ),
        (
            "data_index_constraint_constructor_applied",
            "Bad's constraint `n = Nat_zero` names Nat_zero, which constructs Nat, and the index sort \
             Bag is not Nat: a declared-sort index compares constructors of its own sort",
        ),
        (
            "data_index_malformed",
            "c's recursive field writes Bad(A, k + 1), and a recursive field is at a local index \
             variable",
        ),
        (
            "data_index_fresh_sort",
            "Bad's constraint `n = Bag_badd(Bag_bempty, k)` introduces k at sort A, and the index \
             sort is Bag(A): a constructor-introduced index variable is typed at the index sort",
        ),
        (
            "data_index_fresh_inconsistent",
            "Bad's constraint `n = Bag_badd(k, k)` uses k at both Bag(A) and A: a \
             constructor-introduced index variable has one sort",
        ),
        (
            "data_multi_fresh_sort",
            "c's constraint `m = k + 1` uses k at both Nat and Int: a constructor-introduced index \
             variable has one sort",
        ),
        (
            "data_multi_fresh_non_affine",
            "c's constraint `n = k * k` is not affine, and an Int index constraint is affine over \
             Int variables and numerals",
        ),
        (
            "data_multi_fresh_cancelling",
            "c's constraint for component n mentions k, which no field's index binds, so it does \
             not determine component n",
        ),
        (
            "data_index_constraint_constructor",
            "Bad's constraint `n = Other_here` names Other_here, which constructs Other, and the \
             index sort Flag is not Other: a declared-sort index compares constructors of its own \
             sort",
        ),
        (
            "data_definition_index_symbol",
            "Bad's constraint `n = Raw(k)` names Raw, which is no constructor of the index sort \
             Nat: a declared-sort index compares constructors of its own sort",
        ),
        (
            "data_definition_index_symbolic",
            "Bad's constraint `n = Double(k)` names Double, which is no constructor of the index \
             sort Nat: a declared-sort index compares constructors of its own sort",
        ),
        (
            "data_definition_index_arity",
            "Bad's constraint `n = Flip(k, k)` names Flip, which is no constructor of the index \
             sort Nat: a declared-sort index compares constructors of its own sort",
        ),
        (
            "data_definition_index_ill_sorted",
            "bad's field writes Box(A, 3) and its term 3 has sort Int, and Box's term component 0 \
             is Nat",
        ),
        (
            "data_definition_index_constraint_sort",
            "Bad's constraint `n = 3` writes 3, which is no constructor application at the index \
             sort Nat: a declared-sort index compares constructors of its own sort",
        ),
        (
            "index_numeral_no_form",
            "3 is a numeral at the index sort Token, and Token has no numeral form: a numeral at a \
             declared sort reads its nullary and unary recursive constructors",
        ),
        (
            "index_numeral_negative",
            "-3 is a negative numeral at the index sort Nat, and a numeral at Nat is nonnegative",
        ),
        ("alias_cycle_self", "sort S is cyclic: S -> S"),
        ("alias_cycle_mutual", "sort A is cyclic: A -> B -> A"),
        (
            "alias_arity",
            "One takes 1 parameter(s), and this use supplies 2",
        ),
        (
            "alias_arity_bare",
            "One takes 1 parameter(s), and this use supplies 0",
        ),
        (
            "alias_rhs_not_sort",
            "sort Bad's right-hand side is Box_box, and Box_box is a constructor's term, not a sort",
        ),
        (
            "data_multi_index_undetermined",
            "c writes no constraint for component m, so its result index component m is \
             undetermined",
        ),
        (
            "data_multi_index_tuple",
            "c's recursive field index tuple binds j, and its constraints do not mention it, so \
             they do not determine component m",
        ),
        (
            "data_multi_index_malformed",
            "c's recursive field writes Bad(A, k), and a recursive field is at a local index \
             variable tuple of 2 component(s)",
        ),
        (
            "data_value_parameter_sort",
            "definition Use argument 1 has sort Box[3], and its signature says Box[4]",
        ),
        (
            "data_value_parameter_index_undetermined",
            "c writes no constraint for component m, so its result index component m is \
             undetermined",
        ),
        (
            "set_constant_parameter",
            "Id is applied to `0`, and its sort parameter A takes a sort",
        ),
        (
            "set_constant_index",
            "Id's index component 0 `n` is Int, and an indexed family's index is Nat",
        ),
        (
            "set_constant_arity",
            "Id is applied to 2 argument(s), and it takes 3",
        ),
        (
            "set_constant_value_parameter",
            "Tag's value parameter 0 `Nat_zero` is Nat, and a value parameter is Int",
        ),
        (
            "data_telescope_unbound",
            "c's field writes x : Vec(A, j) and j is neither a local index variable of the constructor \
             nor a declaration parameter, so Vec's term component 0 is out of scope",
        ),
        (
            "data_telescope_sort",
            "c's field writes x : VecI(A, k) and its term k has sort Nat, and VecI's term component 0 \
             is Int",
        ),
        (
            "data_telescope_computed",
            "c's field writes x : Vec(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term \
             at Nat, Vec's term component 0",
        ),
        (
            "data_telescope_computed_unbound",
            "c's field writes x : Vec(A, Nat_succ(j)) and j is neither a local index variable of \
             the constructor nor a declaration parameter, so Vec's term component 0 is out of scope",
        ),
        (
            "data_telescope_computed_sort",
            "c's field writes x : VecI(A, Nat_succ(k) + 1) and its term Nat_succ(k) has sort Nat, \
             and VecI's term component 0 is Int",
        ),
        (
            "data_container_index_undetermined",
            "node's recursive field is at index k, and its constraint `n = Nat_succ(j)` puts the \
             result index outside that field's index",
        ),
        (
            "data_container_index_outside",
            "node's recursive field is at index k, and its constraint `n = Nat_zero` puts the \
             result index outside that field's index",
        ),
        (
            "data_container_index_sort",
            "node's field writes Seq Tree(A, m) and its term m has sort Int, and Tree's term \
             component 0 is Nat",
        ),
        (
            "data_container_computed_unbound",
            "node's field writes Seq Tree(A, Nat_succ(j)) and j is neither a local index variable \
             of the constructor nor a declaration parameter, so Tree's term component 0 is out of \
             scope",
        ),
        (
            "data_container_computed_sort",
            "nodeI's field writes Seq TreeI(A, Nat_succ(Nat_zero)) and its term Nat_succ(Nat_zero) \
             has sort Nat, and TreeI's term component 0 is Int",
        ),
        (
            "data_container_computed_not_term",
            "node's field writes Seq Tree(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no \
             term at Nat, Tree's term component 0",
        ),
        (
            "data_mutual_index_unresolved",
            "esucc's recursive field is at index k, and its constraint `n = Nat_zero` puts the \
             result index outside that field's index",
        ),
        (
            "data_mutual_index_mixed",
            "osucc's field writes Even(A, k) and k is neither a local index variable of the \
             constructor nor a declaration parameter, so Even's term component 0 is out of scope",
        ),
        (
            "data_mutual_container_unresolved",
            "esucc's recursive field is at index k, and its constraint `n = Nat_zero` puts the \
             result index outside that field's index",
        ),
        (
            "data_mutual_container_sort",
            "esucc's field writes Seq Odd(A, m) and its term m has sort Int, and Odd's term \
             component 0 is Nat",
        ),
        (
            "data_field_unsorted",
            "a1's field writes B and no sort is declared by B: a field is a parameter, a sort declared \
             above it, a carrier, or the declaration itself",
        ),
        (
            "data_field_forward_sort",
            "a1's field writes C and C is declared below this line, so a field is typed by a sort \
             declared above it",
        ),
        (
            "data_field_parameters",
            "both's field writes Tree(A, A) and Tree takes 1 parameter(s), which this field supplies 2",
        ),
        (
            "data_field_set",
            "bad's field writes Set Bad(A) and Set Bad(A) is no container the elimination descends \
             into: a nested field is the declared sort under `Seq` steps or a declared one-parameter \
             data container",
        ),
        (
            "data_applied_field_arity",
            "wrap's field writes Tree(Int, Rat) and Tree takes 1 parameter(s), which this field \
             supplies 2",
        ),
        (
            "data_field_non_container",
            "bad's field writes Pair(Bad(A)) and Pair(Bad(A)) is Pair applied to the declared sort, \
             and Pair is no declared container the elimination descends into: a nested field is the \
             declared sort under `Seq` steps or a declared one-parameter data container",
        ),
        (
            "data_parameter_arguments",
            "hold's field writes A(B) and A is a parameter, which names a sort and takes no argument \
             of its own",
        ),
        (
            "function_mutual_non_structural",
            "a mutual call descends BadB's matched field, and n is not one; succ's recursive field \
             is m",
        ),
        (
            "function_mutual_measure_nondecreasing",
            "A's call `B(m, k)` does not decrease the measure `k`: the kernel cannot prove \
             `!(k < 0)` (the call's measure `k` is non-negative) and `k < k`",
        ),
        (
            "function_mutual_measure_mismatch",
            "B states the decreasing measure `(k, n)` in a mutual block whose A states `k`, and a \
             mutual block states one shared measure",
        ),
        (
            "function_mutual_measure_missing",
            "B states no decreasing measure in a mutual block whose A states `k`, and a mutual block \
             states one shared measure",
        ),
        (
            "function_non_structural",
            "F's call `F(List_cons(x, xs))` is not on a field of List: `List_cons` is a term this arm \
             builds, and cons's recursive field is xs",
        ),
        (
            "function_call_on_the_matched_value",
            "F's call `F(l)` is not on a field of List: the call's argument is no field the arm binds, \
             and cons's recursive field is xs",
        ),
        (
            "function_call_on_a_payload",
            "F's call `F(x)` is not on a field of List: `x` is cons's field of sort A, and cons's \
             recursive field is xs",
        ),
        (
            "function_named_alone",
            "G is a definition, so it is applied to its arguments and never named alone",
        ),
        (
            "function_predicate_parameter",
            "parameter P takes 1 arguments, not 2",
        ),
        (
            "function_predicate_recursion",
            "Map's call `Map(R, List_cons(y, xs), m)` is not on a field of List: `List_cons` is a \
             term this arm builds, and cons's recursive field is xs",
        ),
        (
            "function_arm_count",
            "Half matches on Nat and writes 1 arm(s), and the declaration has 2 clause(s)",
        ),
        (
            "function_arm_sort",
            "succ's arm is a Nat, and Half's result is Int",
        ),
        (
            "function_unsorted_parameter",
            "n has no sort, and a definition's parameter declares the sort it takes",
        ),
        (
            "function_measure_not_decreasing",
            "Bad's call `Bad(a, m + 1)` does not decrease the measure `k`",
        ),
        (
            "function_lex_measure_not_decreasing",
            "Swap's call `Swap(n, j)` does not decrease the measure `(m, n)`: the kernel cannot \
             prove that the call is below the arm at any position of the tuple, where position 1 \
             wants `n` a non-negative integer below `j + 1`; position 2 wants `n = j + 1` and `j` a \
             non-negative integer below `n`, from the 3 fact(s) the arm assumes",
        ),
        (
            "function_relation_not_decreasing",
            "Bad's call `Bad(b, m)` does not descend the relation `Empty`: the kernel cannot prove \
             `Empty(b, m + 1)` from the relation's clauses and the 3 fact(s) the arm assumes, so \
             the tuple `(b, m + 1)` fails to descend",
        ),
        (
            "function_size_not_a_definition",
            "Bad's measure `Two(t)` names `Two`, and `Two` is a lemma: a measure into a declared sort \
             is a definition of that sort into `Z`, whose equations the kernel unfolds",
        ),
        (
            "function_size_not_decreasing",
            "Bad's call `Bad(r)` does not decrease the measure `Spine(t)`: the kernel unfolds `Spine` \
             at the call and at the arm, reads the sizes its equations leave as the arithmetic's own \
             variables, and cannot prove that `Spine(r)` is below `Spine(l)` from the nonnegativity \
             of every one of them and the facts the arm assumes",
        ),
        (
            "function_size_wrong_sort",
            "Bad's measure `SizeL(t)` reads `t`, at Tree, and `SizeL` is defined on List: a measure \
             into a declared sort is a definition of the sort it measures",
        ),
        (
            "function_size_undecided",
            "Bad's call `Bad(u, l)` reads `Size(u)`, and `Size`'s equations do not decide the form of \
             `u`: it is no field the arm binds and no term the arm builds, so the call's size stays \
             an unreduced position and the arm's `(1 + Size(l)) + Size(r)` is no `Z` expression it \
             could be below",
        ),
        (
            "function_size_arm_missing_fact",
            "Depth's arm `node` states `1 + cond(Depth(r) < Depth(l), Depth(l), Depth(r) - 2)`, \
             and a measure the kernel unfolds is a size its own equations make nonnegative: the \
             kernel cannot prove the body nonnegative from the equations it unfolds and the \
             nonnegativity of its recursive calls: the missing fact is `0 <= 1 + cond(Depth(r) < \
             Depth(l), Depth(l), Depth(r) - 2)`",
        ),
        (
            "function_measure_missing",
            "Unmeasured matches on the integer and states no `decreasing` measure",
        ),
        (
            "relation_unsorted_variable",
            "Reachable's clause step names z, and only a column of Reachable or the clause's own \
             binders give a clause variable its sort",
        ),
        (
            "relation_conclusion",
            "Reachable takes 3 argument(s), and the clause here applies it to 2: a clause of a \
             relation is the least set's one instance, applied to the relation's own tuple",
        ),
        (
            "relation_unapplied_parameter",
            "P is applied by no clause of the relation at argument 1, so the declaration fixes no \
             sort for it",
        ),
        (
            "relation_index_undetermined",
            "Bad's column v is written at Vec(A, n), whose index `n` names n, and n is no earlier \
             column of Bad: an indexed column's index is one of the relation's own columns",
        ),
        (
            "relation_index_wrong",
            "All's clause bad closes at `Vec_vnil`, which is Vec[Nat_zero], and its column v is \
             written at Vec(A, n): the value's index does not match the clause's index",
        ),
        (
            "relation_value_parameter",
            "a value-parameterized column's value is one of the relation's own columns",
        ),
        (
            "quotient_transitivity",
            "TripMod's trans obligation cites Near_trans, which is not proved here, so the obligation \
             is assumed rather than checked",
        ),
        (
            "quotient_canon_unproved",
            "BitQuot's canon_exists obligation cites CanonBit_exists, which is not proved here, so \
             the obligation is assumed rather than checked",
        ),
        (
            "quotient_canon_uniqueness",
            "BitQuot's canon_unique obligation is `all a in Bit: all b in Bit: CanonBit(a) && \
             CanonBit(b) && Alike(a, b) => a = b`, and the declaration states `all a in Bit: all b \
             in Bit: Alike(a, b) => a = b`",
        ),
        (
            "well_founded_induction_no_lemma",
            "well_founded_induction on `Below` citing `Below_wf`, and the well-foundedness the line \
             cites, `Below_wf`, is no lemma",
        ),
        (
            "fold_over_int",
            "fold reads Int, and Int is no declared container: a fold folds a sequence or a declared \
             sort with one base constructor and one payload constructor",
        ),
        (
            "fold_over_application",
            "fold reads Int, and Int is no declared container: a fold folds a sequence or a declared \
             sort with one base constructor and one payload constructor",
        ),
        ("fold_step_unbound", "y is not in scope"),
        (
            "fold_step_wrong_sort",
            "fold takes an identity at Int and a step at Set<Int>, and a fold's two arms have one \
             sort",
        ),
        (
            "match_incomplete_arms",
            "match on Flag writes 1 arm(s), and the declaration has 2 clause(s)",
        ),
        (
            "match_arm_wrong_sort",
            "match arms have one sort, and the arms are Int and Flag",
        ),
        (
            "match_over_int",
            "match reads Int, and Int is no declared sort",
        ),
        (
            "match_duplicate_arm",
            "on is written twice, and one constructor of Flag is one arm",
        ),
        (
            "dependent_match_scrutinee",
            "the zero arm of match on Nat is unreachable, and an unreachable arm writes absurd",
        ),
        (
            "dependent_match_nonconstructor_scrutinee",
            "match on NatId(k) refines the result sort, and the scrutinee is no variable",
        ),
        (
            "dependent_match_compound_pattern",
            "the succ arm of match on Nat has sort Box[j], and its pattern Nat_succ(Nat_succ(j)) \
             does not determine the result sort: j stands outside the pattern",
        ),
        (
            "dependent_match_pattern",
            "the fsucc arm of match on Fin has sort Fin[Nat_succ(Fin_to_nat(xs))], and its pattern \
             Fin_fsucc(xs) does not determine the result sort: xs stands outside the pattern",
        ),
        (
            "data_fibre_step",
            "the given for Vec_vnil is `0 = 0`, and the step says `0 = n`",
        ),
        (
            "match_index_refinement",
            "the vcons arm of match on Vec has sort Vec[0], and Bad's result is Vec[n]: the \
             constructor's index constraint is k + 1, so the arm does not refine the fibre index",
        ),
        (
            "dependent_pair_indices",
            "the vnil arm of match on Vec has sort Vec[n], and Zip's result is Vec[m]: the \
             constructor's index constraint is Flag_on, so the arm does not refine the fibre index",
        ),
        (
            "head_int_positive_index",
            "the vnil arm of match on Vec has sort Vec[0], and Head's result is A: the \
             constructor's index constraint is 0, so the arm does not refine the fibre index",
        ),
        (
            "head_int_not_absurd",
            "the vnil arm of match on Vec writes an absurd body, and the arm's index constraint \
             0 does not contradict the scrutinee's index k + 1 by the index sort's apartness",
        ),
        (
            "absurd_outside_arm",
            "absurd is the body of an unreachable match arm, and it stands nowhere else",
        ),
        (
            "dependent_pair_int",
            "the vcons arm of match on Vec has sort Vec[k + 1], and the constructor's index \
             constraint is k + 1, so the arm does not refine the fibre index",
        ),
        (
            "product_arm_constructor",
            "cons is no constructor of pair, and an arm is written for one",
        ),
        (
            "product_arm_binders",
            "pair carries 2 field(s), and this arm binds 1",
        ),
        (
            "product_projection",
            "definition First argument 1 has sort A, and its signature says A * B",
        ),
        (
            "nested_pattern_incomplete",
            "match on Nat leaves a case uncovered: succ(succ(_))",
        ),
        (
            "nested_pattern_overlap",
            "match on Nat has overlapping patterns: succ(k) and succ(zero)",
        ),
        (
            "nested_pattern_wrong_sort",
            "succ is no constructor of Flag, and a constructor pattern at Flag is written for one",
        ),
        (
            "let_pattern_refutable",
            "let pattern zero on Nat is refutable: another value takes succ",
        ),
        (
            "let_pattern_ill_sorted",
            "mkp carries 2 field(s), and this pattern writes 3",
        ),
        (
            "let_scrutinee_unreachable_body",
            "the zero arm of match on Nat is unreachable, and an unreachable arm writes absurd",
        ),
        (
            "data_container_without_occurrence",
            "node's field writes Two(A, Int) and Two has no parameter carrying the declared sort, \
             and a nested field is one parameter position of a declared container carrying it at \
             the declaration's own parameters",
        ),
        (
            "data_container_fixed_argument",
            "node's field writes Two(Tree(A), Flag) and Flag is no parameter of the declaration \
             and no built-in sort, so a container's other parameter carries a declaration \
             parameter, a built-in sort, or a declared sort applied to its arguments",
        ),
        (
            "index_cond_undecided",
            "d's constraint `n = cond(0 < 0, 1, 2)` writes cond(0 < 0, 1, 2), and an Int \
             index constraint is integer arithmetic over Int variables and numerals",
        ),
        (
            "index_match_symbolic",
            "D's constraint `n = match k with | zero => Nat_zero | succ(j) => j` writes match k \
             with | zero => Nat_zero | succ(j) => j, which is no constructor application at the \
             index sort Nat: a declared-sort index compares constructors of its own sort",
        ),
    ];
    let files = fixtures("refusals");
    for (name, reason) in reasons {
        let file = files
            .iter()
            .find(|file| file.ends_with(&format!("{name}.ledger")))
            .unwrap_or_else(|| panic!("{name}.ledger is missing"));
        let (code, text) = run(&["check", file]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
    }
}

/// Matching two indexed values whose indices are the same variable conjoins the outer arm's
/// refinement with the inner scrutinee's index, so the same pair checks on the declared-sort family
/// (`tests/data/dependent_pair.ledger`); distinct indices stay refused (`dependent_pair_indices`).
#[test]
fn a_dependent_pair_match_conjoins_at_one_index() {
    let file = tree("data/dependent_pair.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    Swap",
        "ok   lemma Swap_nil",
        "ok   lemma Swap_vcons",
        "5 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Lambda terms and a function sort have no surface form: the parser refuses both before the kernel
/// reads anything.
#[test]
fn the_first_order_boundary_has_no_surface_form() {
    let scratch = harness::Scratch::new("boundary-forms");
    for (name, source) in [
        ("lambda", "def Id = \\x -> x\n"),
        (
            "function_sort",
            "lemma Apply(f : Int -> Int):\n  prove: f = f\n  proof:\n    1. f = f by eq_refl\n",
        ),
    ] {
        let file = scratch.write(&format!("{name}.ledger"), source);
        let (code, text) = run(&["check", &file.display().to_string()]);
        assert_eq!(code, 2, "{name}: {text}");
        assert!(
            text.contains("a declaration was expected"),
            "{name}: {text}"
        );
    }
}

/// A sort alias's right-hand side that writes no sort expression is refused by the parser before
/// the kernel reads anything, and a mutually cyclic alias names each of its two declarations.
#[test]
fn a_sort_alias_whose_right_hand_side_is_not_a_sort_is_refused() {
    let scratch = harness::Scratch::new("alias-not-sort");
    let file = scratch.write("bad.ledger", "sort Bad = Int + 1\n");
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("a declaration was expected"), "{text}");
    let (code, text) = run(&[
        "check",
        &harness::tree("refusals/alias_cycle_mutual.ledger"),
    ]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("FAIL sort   A: sort A is cyclic: A -> B -> A"),
        "{text}"
    );
    assert!(
        text.contains("FAIL sort   B: sort B is cyclic: B -> A -> B"),
        "{text}"
    );
}

/// A datatype's refusal names the declaration it refuses on the line `check` prints, and the reason
/// is the sentence after it: the declaration's own refusal is the only one, and it is not a second
/// naming of the same declaration.
#[test]
fn a_data_refusal_names_the_declaration_it_refuses() {
    for (name, declaration) in [
        ("data_field_arguments", "Deck"),
        ("data_two_instantiations", "Two"),
        ("data_field_sort", "D"),
        ("data_indexed_family", "Pair"),
        ("data_index_undetermined", "Bad"),
        ("data_index_fresh_non_affine", "Bad"),
        ("data_index_fresh_outside", "Bad"),
        ("data_index_field_outside", "Bad"),
        ("data_index_sort", "Bad"),
        ("data_index_sort_parameters", "Bad"),
        ("data_index_sort_argument", "Bad"),
        ("data_index_product", "Bad"),
        ("data_index_sort_sequence", "Bad"),
        ("data_index_set", "Bad"),
        ("data_index_carrier", "Bad"),
        ("data_index_malformed", "Bad"),
        ("data_index_fresh_sort", "Bad"),
        ("data_index_fresh_inconsistent", "Bad"),
        ("data_multi_fresh_sort", "Bad"),
        ("data_multi_fresh_non_affine", "Bad"),
        ("data_multi_fresh_cancelling", "Bad"),
        ("data_index_constraint_constructor", "Bad"),
        ("data_index_constraint_constructor_applied", "Bad"),
        ("data_definition_index_symbol", "Bad"),
        ("data_definition_index_symbolic", "Bad"),
        ("data_definition_index_arity", "Bad"),
        ("data_definition_index_ill_sorted", "Bad"),
        ("data_definition_index_constraint_sort", "Bad"),
        ("index_numeral_no_form", "Box"),
        ("index_numeral_negative", "Box"),
        ("data_multi_index_undetermined", "Bad"),
        ("data_value_parameter_index_undetermined", "Bad"),
        ("data_multi_index_tuple", "Bad"),
        ("data_multi_index_malformed", "Bad"),
        ("data_telescope_unbound", "Bad"),
        ("data_telescope_sort", "Bad"),
        ("data_telescope_computed", "Bad"),
        ("data_telescope_computed_unbound", "Bad"),
        ("data_telescope_computed_sort", "Bad"),
        ("data_container_index_undetermined", "Tree"),
        ("data_container_index_outside", "Tree"),
        ("data_container_index_sort", "Tree"),
        ("data_container_computed_unbound", "Tree"),
        ("data_container_computed_sort", "TreeI"),
        ("data_container_computed_not_term", "Tree"),
        ("data_mutual_index_unresolved", "Even"),
        ("data_mutual_index_mixed", "Odd"),
        ("data_mutual_container_unresolved", "Even"),
        ("data_mutual_container_sort", "Even"),
        ("data_field_unsorted", "A"),
        ("data_field_forward_sort", "A"),
        ("data_field_parameters", "Both"),
        ("data_applied_field_arity", "Wrap"),
        ("data_parameter_arguments", "Box"),
        ("data_field_set", "Bad"),
        ("data_field_non_container", "Bad"),
        ("data_container_without_occurrence", "Tree"),
        ("data_container_fixed_argument", "Tree"),
    ] {
        let (code, text) = run(&["check", &harness::tree(&format!("refusals/{name}.ledger"))]);
        assert_eq!(code, 1, "{name}: {text}");
        let line = format!("FAIL data   {declaration}: ");
        assert!(text.contains(&line), "{name} must say `{line}`: {text}");
    }
}

/// A definition's refusal names the definition it refuses, and the reason is the sentence after it:
/// the call, the field and the sort are all in that one line.
#[test]
fn a_function_refusal_names_the_declaration_it_refuses() {
    for (name, declaration) in [
        ("function_mutual_non_structural", "BadA"),
        ("function_mutual_measure_nondecreasing", "A"),
        ("function_mutual_measure_mismatch", "B"),
        ("function_mutual_measure_missing", "B"),
        ("function_non_structural", "F"),
        ("function_call_on_the_matched_value", "F"),
        ("function_call_on_a_payload", "F"),
        ("function_named_alone", "F"),
        ("function_predicate_parameter", "All_of"),
        ("function_predicate_recursion", "Map"),
        ("function_arm_count", "Half"),
        ("function_arm_sort", "Half"),
        ("function_unsorted_parameter", "Half"),
        ("function_size_not_a_definition", "Bad"),
        ("function_size_not_decreasing", "Bad"),
        ("function_size_wrong_sort", "Bad"),
        ("function_size_undecided", "Bad"),
        ("function_size_arm_missing_fact", "Bad"),
    ] {
        let (code, text) = run(&["check", &harness::tree(&format!("refusals/{name}.ledger"))]);
        assert_eq!(code, 1, "{name}: {text}");
        let line = format!("FAIL fun    {declaration}: ");
        assert!(text.contains(&line), "{name} must say `{line}`: {text}");
    }
}

#[test]
fn a_rule_applies_to_a_whole_line_only() {
    let (code, text) = run(&["check", &harness::tree("refusals/subformula.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("the right side is `Q && P`"), "{text}");
}

#[test]
fn generalizing_a_constant_is_refused() {
    let (code, text) = run(&[
        "check",
        &harness::tree("refusals/constant_generalization.ledger"),
    ]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("what the block concludes is `P(0)`, and the step says `P(x)`"),
        "{text}"
    );
}

/// A proof runs one way: a step cites what is already established, never what it is establishing.
#[test]
fn no_step_is_justified_by_a_later_one() {
    for name in ["forward_ref.ledger", "self_ref.ledger", "sibling.ledger"] {
        let (code, text) = run(&["check", &harness::tree(&format!("refusals/{name}"))]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains("is not in scope"), "{name}: {text}");
    }
}

#[test]
fn a_block_may_not_assume_what_it_concludes() {
    let (code, text) = run(&["check", &harness::tree("refusals/wrong_assumption.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("what the block assumes is `P`, and the step says `Q`"),
        "{text}"
    );
}

#[test]
fn a_name_is_not_a_fact() {
    let (code, text) = run(&["check", &harness::tree("refusals/named_fact.ledger")]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("eq_refl states"), "{text}");
}

/// A missing explicit fallback is refused by the parser with one pinned message for each form.
#[test]
fn a_missing_fallback_is_refused_with_its_pinned_message() {
    let scratch = Scratch::new("missing-fallback");
    for (name, source, reason) in [
        (
            "nth.ledger",
            "lemma Nth_without_fallback(xs : Seq Int, k : Int):\n  prove: nth(xs, k) = nth(xs, k)\n  proof:\n    1. nth(xs, k) = nth(xs, k) by eq_refl\n",
            "`nth(xs, i, d)` takes a sequence, an index and an explicit fallback `d`",
        ),
        (
            "the.ledger",
            "lemma The_without_fallback(a : Int):\n  prove: the(v, v = a) = a\n  proof:\n    1. the(v, v = a) = a by eq_refl\n",
            "`the(x, F, d)` takes a variable, a formula and an explicit fallback `d`",
        ),
    ] {
        let file = scratch.write(name, source);
        let (code, text) = run(&["check", &file.display().to_string()]);
        assert_eq!(code, 2, "{name}: {text}");
        assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
    }
}

/// A mutual relation block keeps its non-positive, cross-file forward and column-shape refusals.
#[test]
fn mutual_relation_refusals_keep_their_messages() {
    for (name, reason) in [
        (
            "mutual_relation_negative",
            "Even's clause even_succ assumes `!Odd(k)`, and a relation recurs only as a premise of \
             its own or a mutual relation's application",
        ),
        (
            "mutual_relation_forward",
            "Even's clause even_succ assumes `Odd(k)`, and a relation recurs only as a premise of \
             its own application",
        ),
        (
            "mutual_relation_peer_arity",
            "Even's clause even_succ applies it to 1 argument(s), and its tuple is 2",
        ),
        (
            "mutual_relation_induction_parameters",
            "Even and Odd state different relation parameter lists, and relation_induction eliminates \
             a block whose relations state one relation parameter list",
        ),
    ] {
        let file = tree(&format!("refusals/{name}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
    }
}

/// A quotient base sort's malformed shape, open parameter and relation column each keep their
/// pinned refusal.
#[test]
fn quotient_base_refusals_keep_their_messages() {
    for (name, reason) in [
        (
            "quotient_base_column",
            "SameInt's column a is Int, and a quotient relation's column 1 is written at Rat",
        ),
        (
            "quotient_base_parameter",
            "Q's base Seq B writes B, and B is no parameter of Q: a quotient base's open \
             parameters are written before the semicolon",
        ),
        (
            "quotient_base_malformed",
            "Q's base List2(Int, Int) applies List2 to 2 sort argument(s), and List2 takes 1",
        ),
    ] {
        let file = tree(&format!("refusals/{name}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
    }
}

/// A quotient sort applied to an argument at the wrong arity keeps its pinned refusal.
#[test]
fn a_quotient_sort_with_the_wrong_argument_count_is_refused() {
    let file = tree("refusals/quotient_sort_arity.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("IntMod is applied to 1 argument(s), and it takes 0"),
        "{text}"
    );
}

/// A quotient value parameter's base must use a bound value parameter at its declared sort.
#[test]
fn quotient_value_parameter_refusals_keep_their_messages() {
    for (name, reason) in [
        (
            "quotient_valueparam_unbound",
            "Q's base BoxV(A, n) writes n: n is not in scope",
        ),
        (
            "quotient_valueparam_sort",
            "Q's base BoxV(A, n) writes n at Rat, and BoxV's parameter n is written at Int",
        ),
    ] {
        let file = tree(&format!("refusals/{name}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
    }
}

/// A value-parameterized data or quotient sort must be applied to its value parameters in every
/// declaration sort position.
#[test]
fn partial_value_parameter_sort_applications_are_refused() {
    for (name, reasons) in [
        (
            "partial_valueparam_sorts",
            vec![
                "wrapf's field writes BoxV(A) and BoxV takes 2 parameter(s), which this field supplies 1",
                "WrapV's value parameter k is written at BoxV(A) and BoxV takes 2 parameter(s), which this value parameter supplies 1",
                "SamePV: BoxV is applied to 1 argument(s), and it takes 2",
                "QVI: BoxV is applied to 1 argument(s), and it takes 2",
                "FPV: BoxV is applied to 1 argument(s), and it takes 2",
                "PPV: BoxV is applied to 1 argument(s), and it takes 2",
                "evenf's field writes BoxV(A) and BoxV takes 2 parameter(s), which this field supplies 1",
                "BadBase: BoxV is applied to 1 argument(s), and it takes 2",
            ],
        ),
        (
            "partial_quotient_sorts",
            vec![
                "wrapf's field writes Q(A) and Q takes 2 parameter(s), which this field supplies 1",
                "WrapV's value parameter k is written at Q(A) and Q takes 2 parameter(s), which this value parameter supplies 1",
                "SameQ: Q is applied to 1 argument(s), and it takes 2",
                "QVI: Q is applied to 1 argument(s), and it takes 2",
                "FPV: Q is applied to 1 argument(s), and it takes 2",
                "PPV: Q is applied to 1 argument(s), and it takes 2",
                "QEmpty: Q is applied to 1 argument(s), and it takes 2",
            ],
        ),
    ] {
        let file = tree(&format!("refusals/{name}.ledger"));
        let (code, text) = run(&["check", &file]);
        assert_eq!(code, 1, "{name}: {text}");
        for reason in reasons {
            assert!(text.contains(reason), "{name} must say `{reason}`: {text}");
        }
    }
}

/// A mutual data block whose members state different sort-parameter lists is refused with the
/// pinned block-parameter message.
#[test]
fn mutual_data_sort_parameters_are_refused() {
    let file = tree("refusals/mutual_data_sort_parameters.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "One and Two state different sort parameter lists, and a mutual data block states one sort parameter list"
        ),
        "{text}"
    );
    let (code, text) = run(&["certify", &file]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "One and Two state different sort parameter lists, and a mutual data block states one sort parameter list"
        ),
        "{text}"
    );
}

/// Propositional equality between sorts has no surface form and is refused by the parser.
#[test]
fn propositional_index_equality_has_no_surface_form() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/parser/propositional_index_equality.ledger")
        .display()
        .to_string();
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("a declaration was expected"), "{text}");
}
