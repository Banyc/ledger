//! A `data` declaration and the three rules that decide it: the sort it declares, the equality rules
//! that read its constructors, and the principle. `docs/shape.md` §2.4 states the rules and what they
//! trust; `docs/plan/datatype-native.md` §2 what a declaration is.

mod harness;

use harness::{Scratch, installed_file, run, tree};

/// The acceptance file: one `data` line, so every declaration `check` reports is the surface's own.
fn generated() -> String {
    tree("data/generated_tree.ledger")
}

/// A second datatype of the shape, with other names: nothing below its one `data` line is written for
/// `Tree`, so a file that checks is a declaration the kernel reads and no name it was tuned to.
fn generated_bin() -> String {
    tree("data/generated_bin.ledger")
}

/// A datatype of the two-field shape with other names: `Chain(A) = stop | step(Chain(A), A)`.
fn generated_list() -> String {
    tree("data/generated_list.ledger")
}

/// The parameterless shape: `Count = stop | step(Count)`, whose one recursive field is its bare name.
fn generated_nat() -> String {
    tree("data/generated_nat.ledger")
}

/// The wide shape: four fields, three of them recursive. Arity is not a shape the declaration refuses.
fn generated_tern() -> String {
    tree("data/generated_tern.ledger")
}

/// A declaration is its sort: `check` reports the one line, and no name below it is generated.
#[test]
fn a_declaration_is_one_line_of_the_file() {
    for (fixture, name) in [
        (generated(), "Tree"),
        (generated_bin(), "Bin"),
        (generated_list(), "Chain"),
        (generated_nat(), "Count"),
        (generated_tern(), "Tern"),
    ] {
        let (code, text) = run(&["check", &fixture]);
        assert_eq!(code, 0, "{text}");
        assert!(text.contains(&format!("ok   data   {name}")), "{text}");
        assert!(text.contains("1 checked, 0 refused"), "{text}");
    }
}

/// Arity is the declaration's: a constructor of nine fields, five of them recursive, declares its sort
/// and nothing refuses it, because no address arithmetic carries the fields.
#[test]
fn a_constructor_of_nine_fields_declares_its_sort() {
    let scratch = Scratch::new("data-wide");
    let file = scratch.write(
        "wide.ledger",
        "data Wide(A) = tip | fork(Wide(A), A, Wide(A), Wide(A), A, Wide(A), Wide(A), A, Wide(A))\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   data   Wide"), "{text}");
    assert!(text.contains("1 checked, 0 refused"), "{text}");
}

/// The declaration proves nothing, so a file holding only one contributes no proved declaration: the
/// four laws are the emission's, and none is a `proof:` block.
#[test]
fn a_declaration_proves_nothing() {
    let scratch = Scratch::new("data-report");
    let main = installed_file(&scratch, &generated(), "tree");
    let (code, text) = run(&["report", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("tree: 0 proved, 0 attributed"), "{text}");
}

/// The file's own sort is a name no declaration takes, and the constructors are its terms: a `def`
/// that spells one is refused rather than shadowing the declaration.
#[test]
fn a_declaration_s_own_names_are_taken() {
    let scratch = Scratch::new("data-name");
    let file = scratch.write(
        "tree.ledger",
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n\ndef Tree_leaf = 0\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("Tree_leaf names a declaration and cannot also be bound")
            || text.contains("Tree_leaf is already a name"),
        "{text}"
    );
}

/// A name a declaration introduces stands where the line stands, so a line above it that names one is
/// refused, naming the name and the declaration.
#[test]
fn a_use_of_a_constructor_above_the_declaration_is_refused() {
    let scratch = Scratch::new("data-forward");
    let file = scratch.write(
        "tree.ledger",
        "def Uses = Tree_leaf\n\ndata Tree(A) = leaf | node(Tree(A), A, Tree(A))\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "FAIL def   Uses: Tree_leaf comes before its declaration: `data Tree(A) = leaf | \
             node(Tree(A), A, Tree(A))` introduces it below this line"
        ),
        "{text}"
    );
}

/// The same line below the declaration is the ordinary forward use of a declaration already written.
#[test]
fn a_use_of_a_constructor_below_the_declaration_checks() {
    let scratch = Scratch::new("data-forward-below");
    let file = scratch.write(
        "tree.ledger",
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n\n\
         lemma Tree_leaf_itself:\n  prove: Tree_leaf = Tree_leaf\n  proof:\n    \
         1. Tree_leaf = Tree_leaf by eq_refl\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Tree_leaf_itself"), "{text}");
}

/// A field that recurses at a name the declaration does not have is refused: `Chain(S)` is no
/// `Chain(A)`, so a parameter would vary between the declaration and its own recursion.
#[test]
fn a_field_that_writes_another_name_for_z_is_refused() {
    let scratch = Scratch::new("data-field");
    let file = scratch.write("deed.ledger", "data Deed(A) = base | step(Deed(S))\n");
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "step's field writes Deed(S) and the declared sort is Deed(A), so a parameter varies \
             between the declaration and its recursive field"
        ),
        "{text}"
    );
}

/// A declared sort's three rules, cited from the file that declares it: a constructor of one field is
/// injective, two constructors are disjoint, and the sort's principle is instantiated at a statement.
#[test]
fn the_rules_a_declared_sort_is_decided_by_check() {
    let scratch = Scratch::new("data-rules");
    let file = tree("data/derived_principle.ledger");
    let main = installed_file(&scratch, &file, "derived");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Count_step_inj",
        "Count_stop_step_apart",
        "Count_every_step",
        "Count_apart",
    ] {
        assert!(text.contains(&format!("ok   lemma {lemma}")), "{text}");
    }
    assert!(
        text.contains("derived.ledger: 5 checked, 0 refused"),
        "{text}"
    );
}

/// The principle cited at one given for a sort of two, and at a term: each refusal names the argument
/// it read, so neither passes for the other's reason.
#[test]
fn the_principle_refuses_a_wrong_count_and_a_term() {
    let scratch = Scratch::new("data-rules-refused");
    let file = tree("data/derived_principle_refused.ledger");
    let main = installed_file(&scratch, &file, "derived");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    for reason in [
        "Count declares 2 constructor(s), so its principle reads one given each, and this line \
         cites 1",
        "data_induction takes a statement for P",
    ] {
        assert!(text.contains(reason), "{reason}: {text}");
    }
}

/// A declaration binds its parameters as the set their elements belong to, so a field of a
/// parameter's sort ranges over a set and the principle states at a family: `Tree(A)` is a set term,
/// `A` is a set, and `P` may mention either.
#[test]
fn a_payload_field_of_a_parameter_reads_the_principle() {
    let scratch = Scratch::new("data-parameter");
    let file = scratch.write(
        "tree.ledger",
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n\n\
         lemma Tree_the_same:\n  \
         given 1: Tree_leaf = Tree_leaf\n  \
         given 2: all l in Tree(A): all x in A: all r in Tree(A): l = l => r = r => \
         Tree_node(l, x, r) = Tree_node(l, x, r)\n  \
         prove: all t in Tree(A): t = t\n  \
         proof:\n    \
         3. all t in Tree(A): t = t by data_induction(1, 2, P = t = t)\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Tree_the_same"), "{text}");
}

/// The three rules are rules: the list `ledger rules` prints carries them, so a step spells them the
/// way it spells every other rule.
#[test]
fn the_rules_a_declared_sort_is_decided_by_are_listed() {
    let (code, text) = run(&["rules"]);
    assert_eq!(code, 0, "{text}");
    for rule in ["data_inj", "data_disjoint", "data_induction"] {
        assert!(text.contains(&format!("{rule} ")), "{text}");
    }
    for retired in [
        "seq_induction",
        "cons_inj",
        "product_equal",
        "product_repeat_succ",
        "powers_length",
        "powers_nth",
        "nth_cons_succ",
        "nth_cons_zero",
        "nth_append_left",
        "nth_append_right",
        "append_length",
        "repeat_succ",
        "repeat_length",
        "repeat_nth",
        "repeat_nonpos",
        "gfold_equal",
        "filter_in",
        "filter_out",
        "filter_distinct",
        "of_fn_length",
        "of_fn_nth",
        "gfold_cons",
        "cond_pos",
        "cond_neg",
        "power_set_in",
        "power_set_out",
        "union_in",
        "union_out",
        "s_union_in",
        "s_union_out",
        "pair_in",
        "pair_out",
        "empty_elim",
    ] {
        assert!(
            !text.contains(&format!("{retired} ")),
            "{retired} is retired, and `ledger rules` lists it: {text}"
        );
    }
    assert_eq!(text.lines().count(), 38, "{text}");
    assert!(text.contains("relation_induction "), "{text}");
    assert!(text.contains("well_founded_induction "), "{text}");
}

/// The declaration the plan names, written the way the plan writes it: `nil` and `cons` are keywords
/// to every other production and a constructor position reads them as names, so the file checks as
/// one declaration and nothing is refused.
#[test]
fn the_declaration_the_plan_names_checks_with_its_keyword_constructors() {
    let scratch = Scratch::new("data-named-list");
    let file = scratch.write("list.ledger", "data List(A) = nil | cons(A, List(A))\n");
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   data   List"), "{text}");
    assert!(text.contains("1 checked, 0 refused"), "{text}");
}

/// The built-in sequence is the kernel's declaration: the word `Seq` names one sort everywhere, so a
/// `data` line at it is a second declaration of that sort, and a file states over `Seq Int` with the
/// prelude's four laws.
#[test]
fn the_built_in_sequence_is_declared_once() {
    let scratch = Scratch::new("data-keyword-sort");
    let again = scratch.write("seq.ledger", "data Seq(A) = nil | cons(A, Seq(A))\n");
    let (code, text) = run(&["check", &again.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "Seq is the built-in sequence's declaration, and a `data` line does not declare it again"
        ),
        "{text}"
    );
    let file = scratch.write(
        "use.ledger",
        "lemma Every_sequence_is_itself(xs):\n  prove: xs = xs\n  proof:\n    \
         1. nil = nil by eq_refl\n    \
         2. all a in Z: all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by hypothesis(1)\n    \
         3. all xs in Seq Int: xs = xs by data_induction(1, 2, P = z = z)\n",
    );
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &out.display().to_string(),
        &file.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("use.lean")).expect("the emitted module");
    assert!(
        module.contains("Ledger.seq_principle"),
        "the five laws are the prelude's: {module}"
    );
    assert!(
        !module.contains("inductive Seq"),
        "the sort Lean declares is emitted nowhere: {module}"
    );
}

/// The field the sequence's declaration writes at the family is the recursive one, so a constructor
/// stands in it: `cons(x, cons(y, xs))` is a term of the one sort, and `data_inj` takes both fields
/// apart.
#[test]
fn a_field_that_writes_the_sequence_family_is_the_recursive_one() {
    let scratch = Scratch::new("data-shadowed-field");
    let file = scratch.write(
        "seq.ledger",
        "lemma Seq_cons_nested(x, y, xs, a, b):\n  \
         given 1: cons(x, cons(y, xs)) = cons(a, b)\n  \
         prove: x = a && cons(y, xs) = b\n  \
         proof:\n    \
         2. x = a && cons(y, xs) = b by data_inj(1)\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Seq_cons_nested"), "{text}");
}

/// A keyword a declaration takes names the built-in family, whose two clauses `match` reads: `l : Seq`
/// writes no sort, and `l : Seq(A)` is the built-in sequence, matched on as `nil` and `cons`.
#[test]
fn a_sort_a_keyword_names_reads_the_built_in_s_clauses() {
    let scratch = Scratch::new("data-keyword-sort-refused");
    let bare = scratch.write(
        "bare.ledger",
        "def Length(l : Seq) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => 1 + Length(xs)\n",
    );
    let (code, text) = run(&["check", &bare.display().to_string()]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("a declaration was expected"), "{text}");
    let applied = scratch.write(
        "applied.ledger",
        "opaque A : Type\n\ndef Length(l : Seq(A)) : Int =\n  match l with\n  \
         | nil => 0\n  | cons(x, xs) => 1 + Length(xs)\n",
    );
    let (code, text) = run(&["check", &applied.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   fun    Length"), "{text}");
    // The equations are the built-in's own terms, and the emission is Lean's `List`.
    let proof = scratch.write(
        "equation.ledger",
        "opaque A : Type\n\ndef Length(l : Seq(A)) : Int =\n  match l with\n  \
         | nil => 0\n  | cons(x, xs) => 1 + Length(xs)\n\n\
         lemma Length_nil:\n  prove: Length(nil) = 0\n  proof:\n    1. Length(nil) = 0 by eq_refl\n",
    );
    let (code, text) = run(&["check", &proof.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        "--emit-lean",
        &out.display().to_string(),
        &applied.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("applied.lean")).expect("the emitted module");
    for line in [
        "def Length (l : List A) : ℤ :=",
        "  | List.nil => (0 : ℤ)",
        "  | List.cons x xs => ((1 : ℤ) + Length xs)",
    ] {
        assert!(module.contains(line), "{line} is not in:\n{module}");
    }
}

/// The built-in sequence is a declared sort, so a proof reaches it as it reaches `Tree(A)`: one
/// `data_induction` citation, one given per clause, and the step discharged under the clause's own
/// binders.
#[test]
fn the_sequence_s_principle_checks_like_a_declared_sort_s() {
    let scratch = Scratch::new("sequence-principle");
    let file = scratch.write(
        "seq.ledger",
        "lemma Every_sequence_is_itself(xs : Seq Int):\n  \
         prove: xs = xs\n  \
         proof:\n    \
         1. nil = nil by eq_refl\n    \
         2. all a in Z: all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by all_intro\n      \
         3. a in Z by intro\n      \
         4. all xs in Seq Int: (xs = xs) => (cons(a, xs) = cons(a, xs)) by all_intro\n        \
         5. xs in Seq Int by intro\n        \
         6. (xs = xs) => (cons(a, xs) = cons(a, xs)) by imply_intro\n          \
         7. xs = xs by suppose\n          \
         8. cons(a, xs) = cons(a, xs) by eq_refl\n          \
         end\n        \
         end\n      \
         end\n    \
         9. all xs in Seq Int: xs = xs by data_induction(1, 2, P = z = z)\n   \
         10. xs in Seq Int by z_in\n   \
         11. xs = xs by all_elim(9, 10) [xs]\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("1 checked, 0 refused"), "{text}");
}

/// The declaration's two clauses are its constructors' terms, so the two equality rules decide them:
/// `cons` is its fields, and `nil` is no `cons`. Both conclusions are what the declaration states,
/// and neither needs a sequence rule.
#[test]
fn a_cons_spine_is_injective_and_nil_is_apart_from_cons() {
    let scratch = Scratch::new("sequence-equations");
    let file = scratch.write(
        "seq.ledger",
        "lemma Cons_spine(t : Int, xs : Seq Int, u : Int, ys : Seq Int):\n  \
         given 1: cons(t, xs) = cons(u, ys)\n  \
         prove: t = u && xs = ys\n  \
         proof:\n    \
         2. t = u && xs = ys by data_inj(1)\n\n\
         lemma Nil_is_no_cons(t : Int, xs : Seq Int):\n  \
         given 1: nil = cons(t, xs)\n  \
         prove: false\n  \
         proof:\n    \
         2. false by data_disjoint(1)\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma Cons_spine"), "{text}");
    assert!(text.contains("ok   lemma Nil_is_no_cons"), "{text}");
}

/// The sequence's declaration is the kernel's, so the emitted tree writes no `inductive` for it: Lean
/// declares `List`. The four laws stand once, in the prelude, and every citation reads them there.
#[test]
fn the_sequence_s_laws_are_the_prelude_s() {
    let scratch = Scratch::new("sequence-emitted");
    let out = scratch.join("lean");
    let (code, text) = run(&[
        "certify",
        &harness::library("main.ledger"),
        "--emit-lean",
        &out.display().to_string(),
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("data/seq.lean")).expect("the emitted module");
    assert!(
        !module.contains("inductive Seq"),
        "no second inductive is written for the sequence: {module}"
    );
    assert!(
        module.contains("Ledger.seq_principle") && module.contains("Ledger.seq_cons_injective"),
        "the citations read the prelude's laws: {module}"
    );
    let prelude = std::fs::read_to_string(out.join("Prelude.lean")).expect("the emitted prelude");
    for law in [
        "theorem seq_cons_injective",
        "theorem seq_nil_cons_apart",
        "theorem seq_cases",
        "theorem seq_principle",
    ] {
        assert!(prelude.contains(law), "{law} is not in:\n{prelude}");
    }
}

/// A quotient declaration checks its base sort, its two-column relation and three proved
/// equivalence obligations, and introduces the class map and its equality law.
#[test]
fn a_quotient_declaration_checks_with_its_obligations() {
    let file = tree("data/quotient_sort.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Bit",
        "ok   rel    Same",
        "ok   quot   BitMod",
        "ok   lemma Bit_q_cong",
        "ok   lemma Bit_q_exact",
        "ok   lemma Lifted_identity",
        "ok   lemma Bit_rep_member",
        "11 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A quotient declaration with a canonical form checks the predicate it names is a definition, the
/// two proofs that discharge its existence and uniqueness laws, and generates the two facts that say
/// the representative is canonical and that a canonical element is its own representative.
#[test]
fn a_quotient_declaration_with_a_canonical_form_checks_its_two_laws() {
    let file = tree("data/quotient_canon.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Bit",
        "ok   rel    Alike",
        "ok   def   CanonBit",
        "ok   quot   BitQuot",
        "ok   lemma BitQuot_rep_canon_fact",
        "ok   lemma BitQuot_canon_rep_fact",
        "11 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Two `data` declarations that cite each other are one mutual block, its four laws per sort check,
/// and definitions over the two sorts recurse through each other on the constructor field.
#[test]
fn a_mutual_declaration_checks_with_its_laws_and_mutual_definitions() {
    let file = tree("data/mutual_even_odd.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Even",
        "ok   data   Odd",
        "ok   lemma Even_succ_inj",
        "ok   lemma Even_zero_apart",
        "ok   lemma Odd_succ_inj",
        "ok   lemma Odd_one_apart",
        "ok   lemma Even_refl",
        "ok   fun    CountEven",
        "ok   fun    CountOdd",
        "ok   lemma CountEven_succ",
        "ok   lemma CountOdd_succ",
        "12 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}
/// Two indexed `data` declarations that cite each other are one mutual block: a peer field at a
/// local index variable binds that variable for the constructor's constraint, the laws and fibre
/// induction hold for both sorts, and definitions recurse through the block on the peer field.
#[test]
fn a_mutual_indexed_block_checks_with_its_laws_and_mutual_definition() {
    let file = tree("data/mutual_indexed.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Even",
        "ok   data   Odd",
        "ok   lemma Even_esucc_inj",
        "ok   lemma Even_apart",
        "ok   lemma Odd_osucc_inj",
        "ok   fun    CountEven",
        "ok   fun    CountOdd",
        "ok   lemma CountEven_ezero",
        "ok   lemma CountEven_esucc",
        "ok   lemma CountOdd_osucc",
        "ok   lemma Even_count",
        "ok   lemma Odd_count",
        "13 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A mutual indexed block whose constructors carry the sibling sort under a container: the
/// container-wrapped peer field binds the local index variable `k`, the laws and fibre induction
/// hold on both sorts, and the mutual definitions fold the peer containers.
#[test]
fn a_mutual_indexed_container_block_checks_with_its_laws_and_mutual_folding() {
    let file = tree("data/mutual_indexed_container.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Even",
        "ok   data   Odd",
        "ok   lemma Even_esucc_inj",
        "ok   lemma Even_apart",
        "ok   lemma Odd_osucc_inj",
        "ok   fun    CountEven",
        "ok   fun    CountOdd",
        "ok   lemma CountEven_ezero",
        "ok   lemma CountEven_esucc",
        "ok   lemma CountOdd_osucc",
        "ok   fun    Even_at_zero",
        "ok   fun    ZeroEven",
        "ok   fun    ZeroOdd",
        "ok   lemma Even_zero",
        "ok   lemma Odd_zero",
        "16 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A declaration whose field carries the declared sort under a sequence step, at one step
/// (`Rose(A)`) and at two (`Deep(A)`): the four laws check, the step assumes the container's own
/// hypothesis, and a definition over the sort and one over the container both check.
#[test]
fn a_declaration_under_a_sequence_step_checks_with_its_laws() {
    let file = tree("data/nested_rose.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Rose",
        "ok   lemma Rose_leaf_or_rose",
        "ok   lemma Rose_leaf_injective",
        "ok   lemma Rose_leaf_rose_apart",
        "ok   fun    Count",
        "ok   fun    Crown",
        "ok   data   Deep",
        "ok   lemma Deep_deep_exists",
        "12 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A declaration whose field carries the declared sort under a declared container: `Nest(A)`'s
/// `Bag(Nest(A))` through the recursive `Bag`, and `Stick(A)`'s `Wrap(Stick(A))` through the finite
/// `Wrap`; both declarations and both laws check through the container's own induction.
#[test]
fn a_declaration_under_a_declared_container_checks_with_its_laws() {
    let file = tree("data/nested_bag.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Bag",
        "ok   data   Nest",
        "ok   lemma Nest_nest_exists",
        "ok   data   Wrap",
        "ok   data   Stick",
        "ok   lemma Stick_stick_exists",
        "6 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A declaration under a multi-parameter container: `Tree(A)`'s field is `Two(Tree(A), A)`, the
/// induction sits at the occurrence's parameter position, the two laws read `Tree`, and `Count`
/// descends the occurrence through the nested pattern.
#[test]
fn a_declaration_under_a_multi_parameter_container_checks_with_its_laws() {
    let file = tree("data/nested_multi_container.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Two",
        "ok   data   Tree",
        "ok   lemma Tree_node_inj",
        "ok   lemma Tree_leaf_apart",
        "ok   lemma Tree_leaf_or_node",
        "ok   fun    Count",
        "ok   lemma Count_leaf",
        "ok   lemma Count_node",
        "8 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A fold term over a sequence field and over a declared container: the `rose` and `nest` arms
/// fold their container fields, and the recursive calls on the fold entries are structural.
#[test]
fn a_fold_term_over_a_container_checks_in_a_definition_arm() {
    let file = tree("data/nested_size.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    Size",
        "ok   fun    NestSize",
        "ok   lemma Size_rose",
        "ok   lemma Size_leaf",
        "ok   lemma NestSize_nest",
        "8 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// The nested step's hypothesis is the container's, so a given that omits it is not the given the
/// principle reads: the refusal prints both the expected statement and the one the step wrote.
#[test]
fn the_nested_step_refuses_a_given_without_the_container_s_hypothesis() {
    let scratch = Scratch::new("data-nested-given");
    let file = scratch.write(
        "rose.ledger",
        "data Rose(A) = leaf(A) | rose(A, Seq(Rose(A)))\n\n\
         lemma Rose_refl:\n  prove: all u in Rose(A): u = u\n  proof:\n    \
         1. all f0 in A: Rose_leaf(f0) = Rose_leaf(f0) by all_intro\n      \
         2. f0 in A by intro\n      \
         3. Rose_leaf(f0) = Rose_leaf(f0) by eq_refl\n      \
         end\n    \
         4. all f0 in A: all f1 in Seq(Rose(A)): Rose_rose(f0, f1) = Rose_rose(f0, f1) by all_intro\n      \
         5. f0 in A by intro\n      \
         6. all f1 in Seq(Rose(A)): Rose_rose(f0, f1) = Rose_rose(f0, f1) by all_intro\n        \
         7. f1 in Seq(Rose(A)) by intro\n        \
         8. Rose_rose(f0, f1) = Rose_rose(f0, f1) by eq_refl\n        \
         end\n      \
         end\n    \
         9. all u in Rose(A): u = u by data_induction(1, 4, P = u = u)\n",
    );
    let (code, text) = run(&["check", &file.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("filter(f1?0, x?0, x?0 = x?0) = f1?0 => Rose_rose(f0?1, f1?0)"),
        "the expected given names the container's hypothesis: {text}"
    );
}

/// A value-indexed family: `Vec(A, n)` at an `Int` index, its constructors constrained by `at`,
/// `data_inj`/`data_disjoint` at the constrained constructors, and a structural definition over the
/// indexed sort whose recursive call descends on the field at the tail index.
#[test]
fn an_indexed_family_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/indexed_vec.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Vec",
        "ok   lemma Vec_vcons_inj",
        "ok   lemma Vec_apart",
        "ok   fun    Length",
        "ok   lemma Length_vcons",
        "5 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A value-indexed family at a declared sort: `Vec(A, n)` at a `Nat` index, its constructors
/// comparing the index sort's own constructors, its laws, a structural definition, and a lemma by
/// fibre induction.
#[test]
fn an_indexed_nat_vec_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/indexed_nat_vec.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   lemma Vec_vcons_inj",
        "ok   lemma Vec_apart",
        "ok   fun    Length",
        "ok   lemma Length_vcons",
        "ok   fun    Code",
        "ok   lemma Code_vcons",
        "ok   lemma Vec_code",
        "9 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A constructor whose result index introduces a fresh index variable: `fzero` at any successor
/// index, `fsucc` with the recursive field binding the index, its laws, a structural definition,
/// fibre induction with the fresh variable bound over the index sort, and an impossible arm.
#[test]
fn a_fin_fresh_index_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/fin.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Fin",
        "ok   lemma Fin_fzero_self",
        "ok   lemma Fin_fsucc_inj",
        "ok   lemma Fin_apart",
        "ok   fun    Fin_to_nat",
        "ok   lemma Fin_to_nat_fsucc",
        "ok   lemma Fin_to_nat_fzero",
        "ok   lemma Fin_fibre",
        "ok   fun    Fin_empty",
        "ok   lemma Fin_one",
        "12 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A constructor-introduced fresh `Int` index variable: `Step` and `Window` applications,
/// `data_inj`/`data_disjoint`, match refinement, a structural definition and fibre induction
/// binding the fresh variable over `Int`.
#[test]
fn an_int_fresh_index_checks_with_its_applications_laws_and_fibre() {
    let file = tree("data/int_fresh_index.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Step",
        "ok   data   Window",
        "ok   def   Step_here_at",
        "ok   def   Step_here_six",
        "ok   def   Window_win_at",
        "ok   def   Window_win_double",
        "ok   def   Step_next_at",
        "ok   lemma Step_here_six_at",
        "ok   lemma Step_double_here_at",
        "ok   lemma Window_double_win_at",
        "ok   lemma Window_six",
        "ok   lemma Step_next_inj",
        "ok   lemma Step_apart",
        "ok   fun    Step_keep",
        "ok   fun    Window_keep",
        "ok   fun    Step_code",
        "ok   lemma Step_code_next",
        "ok   lemma Step_fibre",
        "18 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Fresh index variables in every component: the declared-sort and affine `Int` forms, applications
/// solving each component, `data_inj`/`data_disjoint`, match refinement and absurdity, a structural
/// definition and fibre induction binding every component's fresh variable.
#[test]
fn a_multi_index_fresh_family_checks_with_its_laws_and_fibre() {
    let file = tree("data/multi_index_fresh.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   PairIdx",
        "ok   data   PairShared",
        "ok   data   IPair",
        "ok   data   PairRec",
        "ok   def   PairIdx_at",
        "ok   def   PairShared_at",
        "ok   def   IPair_at",
        "ok   def   IPair_six",
        "ok   lemma PairIdx_at_self",
        "ok   lemma IPair_at_self",
        "ok   lemma PairRec_rsucc_inj",
        "ok   lemma PairRec_apart",
        "ok   fun    PairRec_keep",
        "ok   fun    PairRec_empty",
        "ok   fun    PairRec_count",
        "ok   lemma PairRec_count_rsucc",
        "ok   lemma PairRec_fibre",
        "ok   lemma IPair_six_at",
        "19 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A dependent `match` on a constructor-headed compound scrutinee refines the result sort through
/// the constructor equality with each arm's pattern; an impossible arm accepts `absurd`, and a
/// non-dependent compound match keeps checking.
#[test]
fn a_dependent_match_on_a_compound_scrutinee_refines_the_result_sort() {
    let file = tree("data/compound_scrutinee_match.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   carrier A",
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   data   Box",
        "ok   data   Choice",
        "ok   fun    BoxOf",
        "ok   fun    IdVec",
        "ok   lemma Shift_arm",
        "ok   lemma PairKeep_arm",
        "ok   lemma Compound_nil",
        "ok   lemma Zero_scrutinee",
        "ok   lemma Seq_head",
        "ok   lemma Vec_scrutinee",
        "ok   lemma Box_scrutinee",
        "ok   fun    Pick",
        "ok   lemma Nested_compound",
        "ok   lemma Pick_right",
        "17 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A definition call as an index term: `Flip` and `Double` normalize to constructor terms in a
/// declared-sort constraint and a computed field index, and the normalized term carries through
/// `data_inj`/`data_disjoint`, match refinement, fibre induction and the laws.
#[test]
fn a_definition_call_index_term_checks_in_constraints_fields_and_laws() {
    let file = tree("data/definition_index_term.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   def   Flip",
        "ok   data   Even",
        "ok   lemma Even_esucc_inj",
        "ok   lemma Even_apart",
        "ok   fun    Even_count",
        "ok   lemma Even_count_esucc",
        "ok   lemma Even_count_ezero",
        "ok   fun    Even_keep",
        "ok   fun    Even_empty",
        "ok   lemma Even_fibre",
        "ok   fun    Double",
        "ok   data   Box",
        "ok   data   Wrap",
        "ok   data   WrapFlip",
        "ok   data   WrapDouble",
        "ok   fun    Unwrap",
        "ok   lemma Unwrap_wrap",
        "ok   lemma Wrap_box",
        "19 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A numeral at a declared-sort index reads the index sort's constructor chain in every position:
/// a `data` field sort, a constructor constraint, a lemma statement, a definition signature and an
/// indexed-family term application.
#[test]
fn an_index_numeral_checks_with_its_declared_sort_chain() {
    let file = tree("data/index_numeral.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   data   Three",
        "ok   data   Box",
        "ok   lemma Vec_three_self",
        "ok   lemma Box_box_self",
        "ok   fun    Unbox",
        "ok   lemma Unbox_box",
        "ok   lemma Three_self",
        "ok   lemma Vec_three_some",
        "10 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A sort alias is transparent in every sort position: `V0(A)` expands to `Vec(A, Nat_zero)` and
/// `Pair3(A)` to `Vec(A, 3)` in a field, a lemma statement, a definition signature, a relation
/// column and a parameterless alias over a carrier.
#[test]
fn a_sort_alias_checks_as_its_expansion() {
    let file = tree("data/sort_alias.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   sort   V0",
        "ok   sort   Pair3",
        "ok   sort   Vec3",
        "ok   data   Bump",
        "ok   lemma V0_self",
        "ok   lemma V0_is_expansion",
        "ok   def   Keep",
        "ok   def   Keep_expansion",
        "ok   lemma Pair3_self",
        "ok   lemma Vec3_self",
        "ok   rel    Holds",
        "ok   lemma Bump_field",
        "14 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A telescope: `Tele(A, n)` has a dependent field `x : Vec(A, k)` at the recursive index variable
/// `k` and its recursive field `Tele(A, k)`, with its laws, a structural definition, fibre induction
/// and a concrete construction at the constrained tail.
#[test]
fn a_telescope_checks_with_its_dependent_field_and_structural_definition() {
    let file = tree("data/telescope.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   data   Tele",
        "ok   lemma Tele_tcons_inj",
        "ok   lemma Tele_apart",
        "ok   fun    Count",
        "ok   lemma Count_tcons",
        "ok   lemma Tele_count",
        "ok   lemma Tele_one",
        "9 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A telescope field at a computed index expression: `Vec(A, Nat_succ(k))` at the `Nat` index,
/// `VecI(A, k + 1)` at the `Int` index and the composition `Vec(A, Nat_succ(Nat_succ(k)))`, each
/// with its laws, structural definition, fibre induction and concrete construction.
#[test]
fn a_computed_telescope_checks_with_its_index_expressions_and_laws() {
    let file = tree("data/telescope_computed.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Tele",
        "ok   lemma Tele_tcons_inj",
        "ok   lemma Tele_apart",
        "ok   fun    Count",
        "ok   lemma Count_tcons",
        "ok   lemma Tele_count",
        "ok   lemma Tele_one",
        "ok   data   VecI",
        "ok   data   TeleI",
        "ok   lemma TeleI_ticons_inj",
        "ok   lemma TeleI_apart",
        "ok   fun    CountI",
        "ok   lemma CountI_ticons",
        "ok   lemma TeleI_count",
        "ok   lemma TeleI_one",
        "ok   data   Tele2",
        "ok   lemma Tele2_t2cons_inj",
        "ok   fun    Count2",
        "ok   lemma Count2_t2cons",
        "ok   lemma Tele2_count",
        "22 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A recursive container field of an indexed family: `Tree(A, n)`'s `node` field is
/// `Seq(Tree(A, k))`, so the container field binds `k`, the constructor's constraint determines the
/// result index, and the laws, the structural fold definition and fibre induction check.
#[test]
fn an_indexed_container_family_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/indexed_container.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Tree",
        "ok   lemma Tree_node_inj",
        "ok   lemma Tree_apart",
        "ok   fun    Count",
        "ok   lemma Count_node",
        "ok   fun    Zero",
        "ok   lemma Tree_zero",
        "8 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A container field at a computed index expression: `Tree` at `Seq(Tree(A, Nat_succ(k)))`,
/// `TreeI` at `Seq(TreeI(A, k + 1))` and `Tree2` at `Seq(Tree2(A, Nat_succ(Nat_succ(k))))`, with
/// their laws, structural fold definitions and fibre induction.
#[test]
fn a_container_field_at_a_computed_index_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/container_computed.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Tree",
        "ok   lemma Tree_node_inj",
        "ok   lemma Tree_apart",
        "ok   fun    Count",
        "ok   lemma Count_node",
        "ok   fun    Zero",
        "ok   lemma Tree_zero",
        "ok   lemma Tree_one",
        "ok   data   TreeI",
        "ok   lemma TreeI_nodeI_inj",
        "ok   lemma TreeI_apart",
        "ok   fun    CountI",
        "ok   lemma CountI_nodeI",
        "ok   fun    ZeroI",
        "ok   lemma TreeI_zeroI",
        "ok   data   Tree2",
        "ok   lemma Tree2_node2_inj",
        "ok   lemma Tree2_apart",
        "ok   fun    Count2",
        "ok   lemma Count2_node2",
        "ok   fun    Zero2",
        "ok   lemma Tree2_zero2",
        "23 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A value-indexed family at a declared parameterised sort applied to the family's parameter:
/// `Vec(A, n)` is indexed by `Bag A`, its constraints are `Bag`'s constructor terms at `A`, and its
/// laws, structural definitions and fibre lemma check.
#[test]
fn an_indexed_bag_family_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/indexed_bag.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Bag",
        "ok   data   Vec",
        "ok   lemma Vec_vcons_inj",
        "ok   lemma Vec_apart",
        "ok   fun    Length",
        "ok   lemma Length_vcons",
        "ok   fun    Elements",
        "ok   lemma Elements_vcons",
        "ok   lemma Vec_elements",
        "9 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A declared data sort applied to first-order sort arguments is an index sort: `Bag(Int)`,
/// `Bag(Seq(Nat))` and `Bag(Box(Int))` index families whose constructors, laws, pattern clauses and
/// fibre induction read the index sort's constructors at those arguments.
#[test]
fn an_applied_index_sort_family_checks_with_its_laws_and_fibre_induction() {
    let file = tree("data/index_applied_sort.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Bag",
        "ok   data   Bad",
        "ok   data   BagVec",
        "ok   lemma BagVec_apart",
        "ok   lemma BagVec_bvcons_inj",
        "ok   fun    BagIntSum",
        "ok   lemma BagIntSum_badd",
        "ok   fun    BagVec_code",
        "ok   lemma BagVec_code_bvcons",
        "ok   lemma BagVec_code_fibre",
        "ok   data   SeqBag",
        "ok   fun    SeqBag_read",
        "ok   lemma SeqBag_read_cons",
        "ok   data   BoxBag",
        "ok   fun    BoxBag_read",
        "ok   lemma BoxBag_read_cons",
        "18 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A value parameter: `Box(x)` and `Tag(A, x)` have one element at every value, `Vec2(A, x, n)`
/// fixes `x` while constructors constrain index `n`; the laws, definitions and fibre induction check.
#[test]
fn a_value_parameter_family_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/value_parameter.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Box",
        "ok   fun    Box_read",
        "ok   lemma Box_read_box",
        "ok   lemma Box_ind",
        "ok   data   Tag",
        "ok   fun    Tag_read",
        "ok   lemma Tag_read_tag",
        "ok   lemma Tag_ind",
        "ok   data   Vec2",
        "ok   lemma Vec2_vcons_inj",
        "ok   lemma Vec2_apart",
        "ok   fun    Code",
        "ok   lemma Code_vcons",
        "ok   lemma Vec2_code",
        "15 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

#[test]
fn a_value_parameter_at_any_first_order_sort_checks_with_its_laws() {
    let file = tree("data/value_parameter_sorts.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   carrier B",
        "ok   data   Box",
        "ok   fun    Box_read",
        "ok   lemma Box_ind",
        "ok   data   BoxSet",
        "ok   fun    BoxSet_read",
        "ok   lemma BoxSet_ind",
        "ok   data   BoxSeq",
        "ok   fun    BoxSeq_read",
        "ok   lemma BoxSeq_ind",
        "ok   data   BoxProd",
        "ok   fun    BoxProd_read",
        "ok   lemma BoxProd_ind",
        "ok   data   Tag",
        "ok   fun    Tag_read",
        "ok   lemma Tag_ind",
        "ok   data   BoxPair",
        "ok   fun    BoxPair_read",
        "ok   lemma BoxPair_ind",
        "ok   data   BoxOwn",
        "ok   fun    BoxOwn_read",
        "ok   lemma BoxOwn_ind",
        "30 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A value-indexed family at a tuple of indices: `Pair(A, n, m)` at two declared-sort components
/// and the equality family `Id(A, x, y)` whose constructor equates its two index components. The
/// fixture uses data_inj/data_disjoint, structural recursion, fibre induction and match refinement.
#[test]
fn an_indexed_multi_family_checks_with_its_laws_and_structural_definition() {
    let file = tree("data/indexed_multi.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Pair",
        "ok   lemma Pair_pair_inj",
        "ok   lemma Pair_apart",
        "ok   fun    Count",
        "ok   lemma Count_pair",
        "ok   lemma Pair_count",
        "ok   data   Id",
        "ok   fun    Id_left",
        "ok   lemma Id_left_refl",
        "ok   lemma Id_left_fibre",
        "ok   fun    Id_diag",
        "ok   lemma Id_diag_refl",
        "ok   data   IPair",
        "ok   lemma IPair_self",
        "ok   def   IPair_at",
        "16 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// The carrier-parameterised equality family `Id(A, x, y)` and the indexed `Vec`/`Fin` families over
/// `Nat`: each membership is written as the sort itself and as `Set(sort)` alike, the laws of `Id`
/// hold at `Id(A, x, y)`, and `z_in`, `all`, `some` and comprehension accept both spellings.
#[test]
fn the_id_parameterised_family_checks_with_membership_sorts() {
    let file = tree("data/id_parameterised.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   data   Fin",
        "ok   data   Id",
        "ok   lemma Id_principle",
        "ok   fun    Symm",
        "ok   lemma Id_symm",
        "ok   fun    Trans",
        "ok   lemma Id_trans",
        "ok   lemma Id_subst",
        "ok   lemma Id_let",
        "ok   lemma Id_refl_member",
        "ok   lemma Id_refl_member_set",
        "ok   lemma Id_some",
        "ok   lemma Id_comprehend",
        "ok   lemma Vec_member",
        "ok   lemma Vec_vnil_member",
        "ok   lemma Fin_member",
        "ok   lemma Fin_some",
        "19 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A value parameter and an index at a declaration's own carrier parameter: `Tagged(A, x : A)` has
/// its reader and principle, `Eq(A, x, y)` has its four laws with diagonal membership and a
/// dependent match, and `Fresh(A, n : A)` types its constructor-introduced index variable at `A`.
#[test]
fn a_carrier_parameter_value_and_index_check_with_their_laws() {
    let file = tree("data/carrier_parameter.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Tagged",
        "ok   fun    Tagged_read",
        "ok   lemma Tagged_read_tagged",
        "ok   lemma Tagged_ind",
        "ok   data   Eq",
        "ok   lemma Eq_principle",
        "ok   fun    Symm",
        "ok   lemma Eq_symm",
        "ok   fun    Trans",
        "ok   lemma Eq_trans",
        "ok   lemma Eq_subst",
        "ok   lemma Eq_refl_member",
        "ok   fun    Eq_diag",
        "ok   data   Fresh",
        "ok   lemma Fresh_principle",
        "15 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A relation whose column is an indexed sort: `All` has its index column before `Vec(A, n)`,
/// `All_intro` builds it by data induction, `All_refl` eliminates it by `relation_induction` over
/// the index and value, and `Same` states the tuple-indexed `Id` form.
#[test]
fn a_relation_at_an_indexed_column_checks_with_induction() {
    let file = tree("data/relation_indexed.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   rel    All",
        "ok   lemma All_intro",
        "ok   lemma All_refl",
        "ok   data   Id",
        "ok   rel    Same",
        "ok   lemma Same_refl",
        "8 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// The positive-index projection: the absurd `vnil` arm is unreachable by the index sort's
/// apartness, a nested match's absurd arm checks, and the nested-index contradiction checks too.
#[test]
fn a_head_positive_index_checks_its_absurd_arm() {
    let file = tree("data/head_positive_index.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    Head",
        "ok   lemma Head_vcons",
        "ok   fun    Pick",
        "ok   lemma Pick_right",
        "ok   lemma Head_match",
        "ok   fun    Take",
        "ok   lemma Take_none",
        "11 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A dependent pair at one index: the outer arm's refinement is conjoined with the inner
/// scrutinee's index, so the matching constructor closes and the contradictory arm is absurd.
#[test]
fn a_dependent_pair_conjoins_its_nested_refinements() {
    let file = tree("data/dependent_pair.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   fun    Swap",
        "ok   lemma Swap_nil",
        "ok   lemma Swap_vcons",
        "5 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Elimination at the fibre: fibre induction at the index motive, a `match` whose arms use the
/// index refinement, a `fold` over the indexed family, and a description at the fibre.
#[test]
fn an_indexed_family_eliminates_at_the_fibre() {
    let file = tree("data/indexed_fibre.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Vec",
        "ok   fun    Length",
        "ok   lemma Vec_length",
        "ok   fun    Reindex",
        "ok   lemma Reindex_vnil",
        "ok   def   SumCount",
        "ok   lemma SumCount_self",
        "ok   lemma Desc_at_fibre",
        "8 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A local abbreviation `let y = t in u`: an arm's term, a definition's nested term, a lemma
/// statement, a proof step, and a formula body, each definitionally the substituted term.
#[test]
fn a_let_term_checks_in_an_arm_a_statement_a_step_and_nested() {
    let file = tree("data/let_term.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   fun    Bump",
        "ok   def   Twice",
        "ok   lemma Bump_zero",
        "ok   lemma Bump_succ",
        "ok   lemma Let_statement",
        "ok   lemma Let_step",
        "ok   lemma Let_nested",
        "ok   lemma Let_formula_body",
        "ok   lemma Twice_two",
        "10 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A `match` term on a declared sort: a nested match in a definition arm, a match in a lemma
/// statement, and a recursion through a match on a recursive field, all definitional.
#[test]
fn a_match_term_checks_in_an_arm_a_statement_and_a_nested_match() {
    let file = tree("data/match_term.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Toggle",
        "ok   fun    Flip",
        "ok   fun    Height",
        "ok   lemma Match_on_is_field",
        "ok   lemma Flip_off",
        "ok   lemma Height_on",
        "6 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// The product sort's one constructor `pair(a, b)` is read by `match`: the projections reduce on a
/// pair, injectivity is `data_inj`, eta is the one-constructor principle, and a match term checks in
/// a definition, a statement and nested in an arm.
#[test]
fn a_product_sort_is_eliminated_by_its_pair() {
    let file = tree("data/product_elimination.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    First",
        "ok   fun    Second",
        "ok   fun    Swap",
        "ok   fun    FirstInner",
        "ok   lemma First_pair",
        "ok   lemma Second_pair",
        "ok   lemma Pair_inj",
        "ok   lemma Pair_eta",
        "ok   lemma Swap_statement",
        "ok   lemma Swap_definition",
        "12 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A dependent `match` on a parameter refines the result sort per arm: `Fin_of_nat` checks at
/// its two refined fibres and recurses structurally, its laws reduce by `eq_refl` and induction,
/// and a match term in a statement is read at the result family `Fin(A, Nat_succ(n))`.
#[test]
fn a_dependent_match_refines_the_result_sort() {
    let file = tree("data/dependent_match.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Fin",
        "ok   fun    Fin_to_nat",
        "ok   fun    Fin_of_nat",
        "ok   lemma Fin_of_nat_zero",
        "ok   lemma Fin_of_nat_succ",
        "ok   lemma Fin_of_nat_to_nat",
        "ok   lemma Match_statement",
        "8 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Nested constructor patterns check in structural definitions, multiple arms per outer
/// constructor, multiple binder positions, wildcards, a dependent match in a statement and in a
/// definition, and arm equations that reduce by instantiating the nested pattern.
#[test]
fn nested_constructor_patterns_check() {
    let file = tree("data/nested_pattern.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    Alt",
        "ok   fun    Is_zero",
        "ok   fun    Pair_first",
        "ok   fun    Pair_merge",
        "ok   fun    Fin_of_nat_nested",
        "ok   lemma Alt_two",
        "ok   lemma Is_zero_succ",
        "ok   lemma Pair_merge_eq",
        "ok   lemma Match_nested_statement",
        "ok   lemma Match_nested_case",
        "ok   lemma Fin_of_nat_nested_succ",
        "14 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Concrete sort arguments carry into fields, match arms, nested patterns, elimination and ordinary
/// applied-sort fields: `List2(Int)`, `Pair2(Int, Rat)`, `Tree(Int)`, `Vec(Int, Nat_succ(n))`,
/// `data_induction` over `List2(Int)`, and `Wrap(List2(Int))` / `Wrap2(Pair2(Int, Rat))`.
#[test]
fn a_concrete_sort_argument_checks_in_match_induction_and_ordinary_fields() {
    let file = tree("data/concrete_sort_argument.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   fun    Head",
        "ok   fun    Length",
        "ok   fun    Fst",
        "ok   fun    Pay",
        "ok   fun    HeadV",
        "ok   fun    Nested",
        "ok   fun    Unwrap",
        "ok   fun    Unwrap2",
        "ok   lemma Head_cons",
        "ok   lemma Nested_cons",
        "ok   lemma List2_head_self",
        "ok   lemma Wrap_cons",
        "ok   lemma Wrap2_mk",
        "20 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A nested field under a declared container with several recursive positions and a fixed
/// declared-sort position: `Tree`'s `Two(Tree(A), Tree(A))` and `Tree2`'s `Two(Tree2(A), List2(A))`, with
/// the laws, induction at both recursive positions and none at the fixed sort, and nested patterns.
#[test]
fn a_declaration_under_a_multi_occurrence_container_checks_with_its_laws() {
    let file = tree("data/container_multi_occurrence.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Two",
        "ok   data   List2",
        "ok   data   Tree",
        "ok   data   Tree2",
        "ok   lemma Tree_node_inj",
        "ok   lemma Tree_leaf_apart",
        "ok   lemma Tree2_node_inj",
        "ok   lemma Tree2_leaf_apart",
        "ok   lemma Tree_refl",
        "ok   lemma Tree2_refl",
        "ok   fun    Count",
        "ok   lemma Count_leaf",
        "ok   lemma Count_node",
        "ok   fun    Len",
        "ok   fun    Count2",
        "ok   lemma Count2_leaf",
        "ok   lemma Count2_node",
        "17 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Explicit fallbacks at every first-order element sort: numbers, sets, sequences, products,
/// `Any`, a carrier, declared sorts (with parameters, value parameters and indices), a cyclic
/// sort and a sort with a field that has no closed term.
#[test]
fn explicit_fallbacks_check_at_every_first_order_sort() {
    let file = tree("data/explicit_fallback.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   lemma Nth_int",
        "ok   lemma Nth_rat",
        "ok   lemma Nth_real",
        "ok   lemma Nth_complex",
        "ok   lemma Nth_set",
        "ok   lemma Nth_seq",
        "ok   lemma Nth_product",
        "ok   lemma Nth_any",
        "ok   lemma Nth_carrier",
        "ok   lemma Nth_nat",
        "ok   lemma Nth_cycle",
        "ok   lemma Nth_boxg",
        "ok   lemma Nth_tagged",
        "ok   lemma Nth_vec",
        "ok   lemma The_product",
        "ok   lemma The_set",
        "ok   lemma The_seq",
        "ok   lemma The_any",
        "ok   lemma The_carrier",
        "ok   lemma The_cycle",
        "ok   lemma The_tagged",
        "ok   lemma The_vec",
        "41 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Concrete sort and value arguments on a value-parameterized declared sort: its constructor
/// term, set constant, nested field, match and equality check at `BoxV(Int, 3)`.
#[test]
fn concrete_value_parameters_instantiate_sort_and_value_arguments() {
    let file = tree("data/concrete_valueparam.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   def   BoxV_const",
        "ok   def   BoxV_generic",
        "ok   def   BoxF_const",
        "ok   def   Box2_const",
        "ok   def   Wrap_const",
        "ok   def   Vec_const",
        "ok   fun    BoxV_value",
        "ok   lemma BoxV_member",
        "ok   lemma BoxF_member",
        "ok   lemma Vec_member",
        "ok   lemma Id_member_B",
        "ok   lemma Id_member_Z",
        "ok   lemma BoxV_given",
        "ok   lemma BoxV_value_boxv",
        "ok   lemma Wrap_self",
        "23 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Declaration index terms normalize through `let`, a decided `cond` and a decided `match` in
/// data constraints, computed field indices and relation index columns.
#[test]
fn index_terms_normalize_through_let_cond_and_match() {
    let file = tree("data/index_normalized.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   LetNat",
        "ok   data   CondNat",
        "ok   data   MatchNat",
        "ok   data   LetInt",
        "ok   data   CondInt",
        "ok   data   MatchInt",
        "ok   data   Wrap",
        "ok   data   WrapCond",
        "ok   data   WrapMatch",
        "ok   rel    R",
        "ok   rel    RC",
        "ok   lemma R_holds",
        "ok   lemma RC_holds",
        "ok   lemma Wrap_self",
        "16 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Pattern bindings in `let`: a product pattern, a one-constructor declared sort, a nested
/// pattern, a name and a wildcard, each standing for the body with its fields read out of the
/// value; the constructor-headed statements reduce to the substituted bodies.
#[test]
fn let_pattern_bindings_check_in_terms_and_formulas() {
    let file = tree("data/let_pattern.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Unit",
        "ok   data   Mark",
        "ok   data   Wrap",
        "ok   def   Prod_sum",
        "ok   def   Mark_first",
        "ok   def   Mark_second",
        "ok   def   Wrap_second",
        "ok   def   Three",
        "ok   def   Bump",
        "ok   lemma Prod_sum_pair",
        "ok   lemma Prod_head",
        "ok   lemma Mark_head",
        "ok   lemma Wrap_head",
        "ok   lemma Three_any",
        "ok   lemma Bump_any",
        "ok   lemma Formula_pair",
        "ok   lemma Formula_pair_value",
        "ok   lemma Formula_mark",
        "ok   lemma Formula_nested",
        "ok   lemma Formula_wild",
        "21 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A `let`-bound constructor scrutinee reads through the abbreviation: `Nat_succ(k)` bound to `x`
/// or nested to `y` makes the `zero` arm unreachable and accepts `absurd`, a product value reads the
/// pair head, and the direct X3 matches and a let-bound variable's match stay unchanged.
#[test]
fn a_let_bound_scrutinee_reads_its_constructor_head() {
    let file = tree("data/let_scrutinee_match.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   data   Vec",
        "ok   def   LetVec",
        "ok   lemma LetVec_val",
        "ok   lemma Let_nat",
        "ok   lemma Nested_let",
        "ok   lemma Let_product",
        "ok   lemma Direct_nat",
        "ok   lemma Direct_product",
        "ok   lemma Let_match_var",
        "10 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A declared carrier `B` as an index sort: `Bad`, `EqB`, `TwoB`, their laws, `data_inj`,
/// `data_disjoint`, match refinement and fibre `data_induction` at the carrier index.
#[test]
fn an_index_at_a_declared_carrier_checks_with_its_laws() {
    let file = tree("data/carrier_index.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   carrier B",
        "ok   data   Bad",
        "ok   data   EqB",
        "ok   data   TwoB",
        "ok   def   Bad_at",
        "ok   def   EqB_at",
        "ok   fun    EqB_diag",
        "ok   lemma Bad_principle",
        "ok   lemma EqB_principle",
        "ok   lemma TwoB_left_injective",
        "ok   lemma TwoB_apart",
        "ok   fun    TwoB_keep",
        "ok   lemma TwoB_keep_left",
        "13 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A relation column at a value-parameterized declared sort: the earlier column is the value
/// parameter of the later column's sort, and the clause, introduction and elimination all check.
#[test]
fn a_relation_at_a_value_parameterized_column_checks_with_induction() {
    let file = tree("data/relation_valueparam.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Tagged",
        "ok   rel    R",
        "ok   lemma R_intro",
        "ok   lemma R_refl",
        "4 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Two relations whose clauses recurse through each other form one mutual block: both declarations
/// check, their clause introduction facts are cited, and one `relation_induction` eliminates the
/// block with a motive for each relation.
#[test]
fn mutual_relations_check_as_one_block_and_eliminate_together() {
    let file = tree("data/mutual_relation.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   rel    Even",
        "ok   rel    Odd",
        "ok   lemma Even_zero",
        "ok   lemma Even_refl",
        "5 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A quotient over any first-order base sort: built-in, set, sequence, product, applied declared
/// sort, value-parameterized sort at concrete arguments, and a parameterized quotient sort `Q(A)`
/// with a concrete `quotient_lift` over a `List2` base.
#[test]
fn quotients_over_first_order_base_sorts_check_with_their_laws() {
    let file = tree("data/quotient_bases.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   List2",
        "ok   data   BoxV",
        "ok   quot   IntMod",
        "ok   quot   SetMod",
        "ok   quot   SeqMod",
        "ok   quot   ProdMod",
        "ok   quot   ListMod",
        "ok   quot   BoxMod",
        "ok   quot   Q",
        "ok   lemma Gen_q_self",
        "ok   lemma Seq_rep_self",
        "ok   lemma Lifted_const",
        "ok   lemma Box_q_self",
        "ok   lemma Box_rep_self",
        "43 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Quotient sorts in first-order sort positions: bare and parameterized quotient binders,
/// membership, comprehension, data fields and value parameters, alias and symbol/predicate
/// signatures all check.
#[test]
fn quotient_sorts_work_in_every_first_order_sort_position() {
    let file = tree("data/quotient_sort_positions.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   lemma IntMod_all",
        "ok   lemma IntMod_mem",
        "ok   data   WrapIM",
        "ok   data   BoxIM",
        "ok   lemma Q_int_all",
        "ok   lemma Q_int_mem",
        "ok   lemma Q_gen_all",
        "ok   data   WrapQI",
        "ok   data   BoxQI",
        "ok   sort   QI",
        "ok   symbol Classify",
        "ok   symbol HasQI",
        "ok   def   QI_set",
        "ok   lemma QI_mem",
        "57 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Value parameters on a quotient declaration: `Q(A, n)` carries the base's value parameter through
/// the obligations, class map, representative, laws and lift.
#[test]
fn quotient_value_parameters_bind_the_base_value_parameter() {
    let file = tree("data/quotient_valueparam.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   BoxV",
        "ok   rel    SameBox",
        "ok   lemma SameBox_refl_law",
        "ok   lemma SameBox_symm_law",
        "ok   lemma SameBox_trans_law",
        "ok   def   CanonBox",
        "ok   lemma CanonBox_exists",
        "ok   lemma CanonBox_unique",
        "ok   quot   Q",
        "ok   lemma Q_box_self",
        "ok   lemma Q_rep_self",
        "ok   lemma SameBox_const_respects",
        "ok   lemma Q_lifted_const",
        "13 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A value-parameterized quotient sort `Q(A, n)` is a set constant and declaration sort in quantifier,
/// membership, comprehension, data-field, data-value-parameter, sort-alias and signature positions.
#[test]
fn quotient_value_parameters_occupy_every_sort_position() {
    let file = tree("data/quotient_valueparam_positions.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   quot   Q",
        "ok   lemma Q_all",
        "ok   lemma Q_mem",
        "ok   lemma Q_const3",
        "ok   lemma Q_comp",
        "ok   data   WrapQV",
        "ok   data   BoxQV",
        "ok   sort   QV",
        "ok   symbol ClassifyQV",
        "ok   symbol HasQV",
        "15 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A mutual relation block need not share one relation parameter list: `Even(P/1, n)` and `Odd(n)`
/// check as one SCC, with `Odd`'s clause applying the parameterized peer at `Same1`.
#[test]
fn heterogeneous_mutual_relation_parameters_check_in_one_block() {
    let file = tree("data/mutual_relation_parameters.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   rel    Same1",
        "ok   rel    Even",
        "ok   rel    Odd",
        "4 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A mutual relation block need not share one column shape: `Even` (one column) and `Odd` (two
/// columns) check as one SCC and eliminate through one `relation_induction` with one conjunct each.
#[test]
fn heterogeneous_mutual_relations_check_with_joint_elimination() {
    let file = tree("data/mutual_relation_hetero.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Nat",
        "ok   rel    Even",
        "ok   rel    Odd",
        "ok   lemma Even_Odd_refl",
        "4 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Indexed recursive occurrences under a declared container, nested sequence steps and a mutual
/// peer container check and emit via their auxiliary indexed helpers.
#[test]
fn indexed_containers_beyond_one_sequence_step_check() {
    let file = tree("data/indexed_container_general.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Bag",
        "ok   data   TreeBag",
        "ok   data   TreeSeqSeq",
        "ok   data   EvenBag",
        "ok   data   OddBag",
        "ok   lemma TreeBag_self",
        "ok   lemma TreeSeqSeq_self",
        "ok   data   Two",
        "ok   data   TreeTwo",
        "ok   fun    CountBag",
        "ok   lemma CountBag_node",
        "ok   fun    CountEvenBag",
        "ok   fun    CountOddBag",
        "ok   lemma CountEvenBag_esucc",
        "ok   fun    CountTwo",
        "ok   fun    ZeroBag",
        "ok   lemma TreeBag_zero",
        "18 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A mutual data block whose members state different value-parameter lists lifts each member's
/// value parameters to leading Lean indices and checks as one block.
#[test]
fn mutual_data_parameters_check() {
    let file = tree("data/mutual_data_parameters.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Even",
        "ok   data   Odd",
        "ok   fun    CountEven",
        "ok   fun    CountOdd",
        "ok   lemma Even_refl",
        "ok   lemma Odd_refl",
        "10 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// A quotient sort is a quotient base and an indexed-family index: `Q2` is a quotient over
/// `Q(A, n)`, and `Ind` is indexed by `Q(A, 3)`.
#[test]
fn quotient_bases_and_quotient_indices_check() {
    let file = tree("data/quotient_base_index.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   quot   Q",
        "ok   quot   Q2",
        "ok   lemma Q2_lifted_const",
        "ok   data   Ind",
        "ok   lemma Ind_self",
        "15 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// The parity-impossible `here` arm of `Step(1)` is accepted and emits a generalized index match.
#[test]
fn affine_parity_absurd_checks() {
    let file = tree("data/affine_parity_absurd.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Step",
        "ok   fun    Step_at_one",
        "ok   lemma Step_one_same",
        "3 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}

/// Non-container nested fields over declared sorts check through the general nested-field walk.
#[test]
fn noncontainer_nested_fields_check() {
    let file = tree("data/noncontainer_nested.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "ok   data   Pair",
        "ok   data   Box",
        "ok   data   Bad",
        "ok   data   BadBox",
        "ok   data   SeqBad",
        "5 checked, 0 refused",
    ] {
        assert!(text.contains(line), "`{line}` is missing: {text}");
    }
}
