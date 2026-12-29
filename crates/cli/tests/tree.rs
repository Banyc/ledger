//! `ledger check` of a crate root: the modules a root's `mod` lines reach, and the names each
//! file's `use` lines bind.

mod harness;

use std::path::Path;

use harness::{library, run, tree};

/// A citation of another file's lemma checks where a root says which file the module is, and the
/// tree prints one line per declaration of every module it reaches.
#[test]
fn a_cross_file_citation_checks_in_tree_mode() {
    let root = tree("structure/scoped/main.ledger");
    let (code, text) = run(&["check", &root]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ok   lemma One_is_positive"), "{text}");
    assert!(text.contains("ok   lemma Zero_lt_one"), "{text}");
    assert!(
        text.contains("structure/scoped/order.ledger: 1 checked"),
        "{text}"
    );
}

/// A name no `use` line reaches is not in scope, so the file that cites it is refused.
#[test]
fn a_citation_with_no_use_is_refused() {
    let root = tree("structure/missing_use/main.ledger");
    let (code, text) = run(&["check", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("Zero_lt_one is not a lemma"), "{text}");
}

/// A `use` binds in the file that carries it and nowhere else: the sibling that cites the same name
/// is refused, and the file that names it is not.
#[test]
fn a_use_binding_is_local_to_its_file() {
    let root = tree("structure/local/main.ledger");
    let (code, text) = run(&["check", &root]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("local/a.ledger: ok"), "{text}");
    assert!(text.contains("local/main.ledger: ok"), "{text}");
    assert!(text.contains("local/b.ledger: FAIL"), "{text}");
}

/// A file that is not `main.ledger` is checked alone: its `use` lines name nothing, so a citation of
/// another file's lemma is refused rather than resolved.
#[test]
fn a_file_that_is_not_a_root_is_checked_alone() {
    let file = tree("structure/perfile/cite.ledger");
    let (code, text) = run(&["check", &file]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("Zero_lt_one is not a lemma"), "{text}");
}

/// The library is one tree: its root reaches every file, every module it reaches checks, and the one
/// file that may assume nothing cites another's lemma.
#[test]
fn the_library_tree_checks() {
    let (code, text) = run(&["check", &library("main.ledger")]);
    assert_eq!(code, 0, "{text}");
    for line in [
        "std/main.ledger: 0 checked",
        "std/logic/mod.ledger: 0 checked",
        "std/logic/excluded_middle.ledger: 1 checked",
        "std/logic/conditional.ledger: 2 checked",
        "std/order/mod.ledger: 9 checked",
        "std/rational/mod.ledger: 9 checked",
        "std/rational/ring.ledger: 23 checked",
        "std/complex/mod.ledger: 0 checked",
        "std/complex/ring.ledger: 23 checked",
        "std/real/mod.ledger: 0 checked",
        "std/real/ring.ledger: 23 checked",
        "std/seq/mod.ledger: 42 checked",
        "std/seq/perm.ledger: 6 checked",
        "std/set/cardinality.ledger: 110 checked",
        "std/set/subsets.ledger: 44 checked",
        "std/set/relation.ledger: 46 checked",
        "std/set/function.ledger: 34 checked",
        "std/set/image.ledger: 30 checked",
        "std/set/terms.ledger: 16 checked",
        "std/set/mod.ledger: 0 checked",
        "std/set/algebra.ledger: 13 checked",
        "std/int/mod.ledger: 0 checked",
        "std/int/induction.ledger: 5 checked",
        "std/int/binary.ledger: 29 checked",
        "std/int/ackermann.ledger: 2 checked",
        "std/int/well_founded.ledger: 4 checked",
        "std/int/countdown.ledger: 2 checked",
        "std/int/division.ledger: 10 checked",
        "std/int/gcd.ledger: 17 checked",
        "std/int/euclid.ledger: 7 checked",
        "std/int/modular.ledger: 53 checked",
        "std/int/prime.ledger: 14 checked",
        "std/int/valuation.ledger: 35 checked",
        "std/int/factorization.ledger: 134 checked",
        "std/int/order.ledger: 53 checked",
        "std/int/ring.ledger: 22 checked",
        "std/int/absolute.ledger: 19 checked",
        "std/int/divisibility.ledger: 4 checked",
        "std/int/residue.ledger: 8 checked",
        "std/algebra/mod.ledger: 0 checked",
        "std/algebra/group.ledger: 15 checked",
        "std/algebra/coset.ledger: 32 checked",
        "std/algebra/ring.ledger: 10 checked",
        "std/algebra/ring_basic.ledger: 40 checked",
        "std/algebra/ring_examples.ledger: 20 checked",
        "std/algebra/finite.ledger: 31 checked",
        "std/algebra/cyclic.ledger: 14 checked",
        "std/algebra/power.ledger: 95 checked",
        "std/algebra/hom.ledger: 9 checked",
        "std/int/fermat.ledger: 43 checked",
        "std/int/rsa.ledger: 23 checked",
        "std/data/mod.ledger: 0 checked",
        "std/data/tree.ledger: 22 checked",
        "std/data/list.ledger: 18 checked",
        "std/data/pairs.ledger: 6 checked",
        "std/data/nat.ledger: 21 checked",
        "std/data/vec.ledger: 32 checked",
        "std/data/id.ledger: 8 checked",
        "std/data/eq.ledger: 10 checked",
        "std/data/seq.ledger: 55 checked",
        "std/data/relation.ledger: 5 checked",
        "std/data/described.ledger: 24 checked",
        "std/data/filter.ledger: 22 checked",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
    assert!(text.contains("ok   fun    Div"), "{text}");
    assert!(text.contains("ok   lemma Division"), "{text}");
    // The datatypes: the sequence is the kernel's registration, so no line declares it.
    assert!(text.contains("ok   data   Tree"), "{text}");
    assert!(text.contains("ok   data   List"), "{text}");
    assert!(text.contains("ok   data   Nat"), "{text}");
    assert!(!text.contains("ok   data   Seq"), "{text}");
    assert!(
        text.contains("std/data/seq.ledger: ok   carrier A"),
        "{text}"
    );
    assert!(
        text.contains("std/data/seq.ledger: ok   lemma Seq_nil_or_cons"),
        "the sequence's principle is the declaration's: {text}"
    );
    assert!(text.contains("ok   rel    Reachable"), "{text}");
    assert!(text.contains("ok   rel    Closure"), "{text}");
    assert!(text.contains("ok   lemma Reachable_refl"), "{text}");
    assert!(text.contains("ok   lemma Reachable_trans"), "{text}");
    assert!(text.contains("ok   lemma Length_closure"), "{text}");
    assert!(text.contains("ok   rel    Reachable"), "{text}");
    assert!(text.contains("ok   rel    Closure"), "{text}");
    assert!(text.contains("ok   lemma Reachable_refl"), "{text}");
    assert!(text.contains("ok   lemma Reachable_trans"), "{text}");
    assert!(text.contains("ok   lemma Length_closure"), "{text}");
    assert!(text.contains("ok   fun    Size"), "{text}");
    assert!(text.contains("ok   fun    Depth"), "{text}");
    assert!(text.contains("ok   fun    Mirror"), "{text}");
    assert!(text.contains("ok   fun    Flatten"), "{text}");
    assert!(text.contains("ok   lemma Mirror_involutive"), "{text}");
    assert!(text.contains("ok   lemma Length_flatten"), "{text}");
    assert!(text.contains("ok   lemma Size_flatten"), "{text}");
    assert!(text.contains("ok   fun    Length"), "{text}");
    assert!(text.contains("ok   lemma Length_nil"), "{text}");
    assert!(text.contains("ok   lemma Length_cons"), "{text}");
    assert!(text.contains("ok   lemma Tree_leaf_or_node"), "{text}");
    assert!(text.contains("ok   lemma List_nil_or_cons"), "{text}");
    assert!(text.contains("ok   lemma Nat_zero_or_succ"), "{text}");
    assert!(text.contains("ok   fun    Add"), "{text}");
    assert!(text.contains("ok   fun    Mul"), "{text}");
    assert!(text.contains("ok   lemma Add_zero"), "{text}");
    assert!(text.contains("ok   lemma Add_succ"), "{text}");
    assert!(text.contains("ok   lemma Mul_zero"), "{text}");
    assert!(text.contains("ok   lemma Mul_succ"), "{text}");
    assert!(text.contains("ok   lemma Add_zero_right"), "{text}");
    assert!(text.contains("ok   lemma Add_succ_right"), "{text}");
    assert!(text.contains("ok   lemma Add_comm"), "{text}");
    assert!(text.contains("ok   lemma Add_assoc"), "{text}");
    assert!(text.contains("ok   lemma Add_mid"), "{text}");
    assert!(text.contains("ok   lemma Mul_distrib"), "{text}");
    assert!(text.contains("ok   fun    To_int"), "{text}");
    assert!(text.contains("ok   lemma To_int_add"), "{text}");
    assert!(text.contains("ok   lemma To_int_mul"), "{text}");
    assert!(text.contains("ok   fun    Nth"), "{text}");
    assert!(text.contains("ok   def   Distinct"), "{text}");
    assert!(text.contains("ok   fun    Sum"), "{text}");
    assert!(text.contains("ok   fun    Concat"), "{text}");
    assert!(text.contains("ok   fun    Rev"), "{text}");
    assert!(text.contains("ok   fun    Filter"), "{text}");
    assert!(text.contains("ok   lemma Sum_concat"), "{text}");
    assert!(text.contains("ok   lemma Rev_involutive"), "{text}");
    assert!(text.contains("ok   lemma Sum_rev"), "{text}");
    assert!(text.contains("ok   lemma Filter_length"), "{text}");
    assert!(text.contains("ok   lemma Nth_append_left"), "{text}");
    assert!(text.contains("ok   lemma Nth_append_right"), "{text}");
    assert!(text.contains("ok   fun    Gcd"), "{text}");
    assert!(text.contains("ok   lemma Gcd_is_a_combination"), "{text}");
    assert!(text.contains("ok   rel    Desc"), "{text}");
    assert!(text.contains("ok   lemma Desc_wf"), "{text}");
    assert!(text.contains("ok   fun    Countdown"), "{text}");
    assert!(text.contains("ok   lemma Countdown_zero"), "{text}");
    assert!(text.contains("ok   lemma FTA_existence"), "{text}");
    assert!(text.contains("ok   lemma FTA_uniqueness"), "{text}");
    assert!(text.contains("ok   lemma Exponent_formula"), "{text}");
    assert!(text.contains("ok   lemma Gcd_exponents"), "{text}");
    assert!(text.contains("ok   lemma Lcm_exponents"), "{text}");
    assert!(text.contains("ok   lemma Unit_iff_coprime"), "{text}");
    assert!(text.contains("ok   lemma Prime_imp_field"), "{text}");
    assert!(
        text.contains("ok   lemma Coset_disjoint_or_equal"),
        "{text}"
    );
    assert!(text.contains("ok   lemma Image_nth"), "{text}");
    assert!(text.contains("ok   lemma Card_bijection"), "{text}");
    assert!(text.contains("ok   lemma Coset_order"), "{text}");
    assert!(text.contains("ok   lemma Coset_pairs_bijection"), "{text}");
    assert!(text.contains("ok   lemma Card_append"), "{text}");
    assert!(text.contains("ok   lemma Card_partition"), "{text}");
    assert!(text.contains("ok   lemma Card_eq"), "{text}");
    assert!(text.contains("ok   lemma Lagrange"), "{text}");
    assert!(
        text.contains("ok   lemma Subgroup_of_abelian_normal"),
        "{text}"
    );
    assert!(
        text.contains("ok   lemma Left_cosets_partition_on"),
        "{text}"
    );
    assert!(
        text.contains("ok   lemma Field_imp_IntegralDomain"),
        "{text}"
    );
    assert!(
        text.contains("ok   lemma IntegralDomain_cancel_left"),
        "{text}"
    );
    assert!(text.contains("ok   lemma Complex_ring"), "{text}");
    assert!(
        text.contains("ok   lemma Complex_integral_domain"),
        "{text}"
    );
    assert!(text.contains("ok   lemma Complex_cancel"), "{text}");
    assert!(text.contains("ok   lemma Ring_zero_mul_right"), "{text}");
    assert!(text.contains("ok   lemma PowSeq_nth"), "{text}");
    assert!(text.contains("ok   lemma Pigeonhole"), "{text}");
    assert!(text.contains("ok   lemma PowG_add"), "{text}");
    assert!(text.contains("ok   lemma PowG_mul"), "{text}");
    assert!(text.contains("ok   lemma Order_exists"), "{text}");
    assert!(text.contains("ok   lemma Card_subsets"), "{text}");
    assert!(text.contains("ok   lemma Powers_subgroup"), "{text}");
    assert!(text.contains("ok   lemma Powers_card"), "{text}");
    assert!(text.contains("ok   lemma Cyclic_eq_Powers"), "{text}");
    assert!(text.contains("ok   lemma Cyclic_card"), "{text}");
    assert!(text.contains("ok   lemma Cyclic_order_divides"), "{text}");
    assert!(text.contains("ok   lemma Group_pow_order"), "{text}");
    assert!(text.contains("ok   lemma Card_remove"), "{text}");
    assert!(text.contains("ok   lemma Pow_zero"), "{text}");
    assert!(text.contains("ok   lemma Pow_succ"), "{text}");
    assert!(text.contains("ok   lemma Nonzero_classes_group"), "{text}");
    assert!(text.contains("ok   lemma PowG_class_bridge"), "{text}");
    assert!(text.contains("ok   lemma Fermat_unit"), "{text}");
    assert!(text.contains("ok   lemma Fermat"), "{text}");
    assert!(text.contains("ok   lemma RSA"), "{text}");
    assert!(text.contains("ok   data   ModPoint"), "{text}");
    assert!(text.contains("ok   rel    ModEq"), "{text}");
    assert!(text.contains("ok   lemma ModEq_refl"), "{text}");
    assert!(text.contains("ok   lemma ModEq_symm"), "{text}");
    assert!(text.contains("ok   lemma ModEq_trans"), "{text}");
    assert!(text.contains("ok   quot   Residue"), "{text}");
    assert!(text.contains("ok   def   Class_q"), "{text}");
    assert!(text.contains("ok   lemma Class_q_eq_iff"), "{text}");
    assert!(text.contains("ok   def   Classes_are_indexed_q"), "{text}");
    assert!(
        text.contains("ok   lemma Classes_are_indexed_q_by_range"),
        "{text}"
    );
}

/// `data_induction` is the kernel's rule and the sequence is a declared sort, so the factorization
/// file cites the principle and declares no `Seq_induction` axiom: the structural principle is not
/// part of the trusted base.
#[test]
fn the_sequence_s_principle_is_a_rule_not_an_axiom() {
    let text =
        std::fs::read_to_string(library("int/factorization.ledger")).expect("a library file");
    assert!(!text.contains("axiom Seq_induction"), "{text}");
    assert!(text.contains("by data_induction("), "{text}");
}

/// The one declaration of a library file, from its `lemma` or `def` line to the next: a `source:`
/// clause and a `proof:` block are its own, so a test reads which of the two a law carries. A name is
/// the whole name before the parameter list or the colon, because `Card_append_at` is another law.
fn declaration(text: &str, name: &str) -> String {
    let mut held = Vec::new();
    let mut inside = false;
    for line in text.lines() {
        let starts = [format!("lemma {name}"), format!("def {name}")]
            .iter()
            .any(|head| {
                line.strip_prefix(head)
                    .is_some_and(|rest| rest.starts_with('(') || rest.starts_with(':'))
            });
        if starts {
            inside = true;
        } else if inside && (line.starts_with("lemma ") || line.starts_with("def ")) {
            break;
        }
        if inside {
            held.push(line);
        }
    }
    assert!(!held.is_empty(), "{name} is not declared");
    held.join("\n")
}

/// The rule is generic in the element sort, so an induction over `Seq (Set Int)` is a ledger proof:
/// `Length_nonneg`, `Card_append_at`, `Distinct_bound`, `Card_subsets`, `Card_partition`,
/// `Card_of_unique` and `Pigeonhole` carry a `proof:` and no attribution, so `std/` cites no theorem.
#[test]
fn the_rule_proves_the_length_of_a_sequence_of_sets() {
    let sequence = std::fs::read_to_string(library("data/seq.ledger")).expect("a library file");
    let proved = declaration(&sequence, "Length_nonneg");
    assert!(proved.contains("  proof:"), "{proved}");
    assert!(proved.contains("by data_induction("), "{proved}");
    assert!(
        proved.contains("Seq(A)") && proved.contains("0 < Length(l) || 0 = Length(l)"),
        "the law is one statement at every element sort: {proved}"
    );
    assert!(!proved.contains("source:"), "{proved}");
    let text = std::fs::read_to_string(library("set/cardinality.ledger")).expect("a library file");
    let appended = declaration(&text, "Card_append_at");
    assert!(appended.contains("by append_length("), "{appended}");
    assert!(!appended.contains("source:"), "{appended}");
    let at_set_int = declaration(&text, "Card_append");
    assert!(
        at_set_int.contains("by Card_append_at("),
        "`Card_append` reads the generic law: {at_set_int}"
    );
    for counted in [
        "Card_of_unique",
        "Pigeonhole",
        "Card_subsets",
        "Card_partition",
    ] {
        let held = declaration(&text, counted);
        assert!(held.contains("  proof:"), "{counted} is proved: {held}");
        assert!(!held.contains("source:"), "{counted} is proved: {held}");
    }
    let partitioned = declaration(&text, "Card_partition");
    assert!(
        partitioned.contains("by Blocks_count("),
        "`Card_partition` reads the blocks' own count: {partitioned}"
    );
}

/// The library states nothing as an axiom: every law is either proved in the file that states it or
/// the theorem a `source:` clause names in the pin, so no declaration is trusted without a proof.
#[test]
fn the_library_declares_no_axiom() {
    let mut axioms = Vec::new();
    for path in harness::library_files() {
        let text = std::fs::read_to_string(&path).expect("a library file");
        for (index, line) in text.lines().enumerate() {
            if line.starts_with("axiom ") {
                axioms.push(format!("{path}:{}: {line}", index + 1));
            }
        }
    }
    assert!(axioms.is_empty(), "{axioms:#?}");
}

/// The excluded middle is cited where it was expanded: `expanded` counts the case splits still
/// written out, a disjunction closed by `classical`. The two-name split is written out because both
/// its names are the lemma's own, and a hole is a name the declaration does not bind.
#[test]
fn a_case_split_cites_the_excluded_middle() {
    for (name, expanded, cited) in [("int/division.ledger", 0, 3), ("int/gcd.ledger", 1, 3)] {
        let text = std::fs::read_to_string(library(name)).expect("a library file");
        let blocks = text
            .lines()
            .filter(|line| line.contains("|| !(") && line.contains("by classical("))
            .count();
        assert_eq!(blocks, expanded, "{name}");
        assert_eq!(
            text.matches("by Excluded_middle(P = ").count(),
            cited,
            "{name}"
        );
    }
}

/// A copy of the library at a scratch root, with `extra` appended to its `main.ledger`.
fn library_copy(name: &str, extra: &str) -> std::path::PathBuf {
    let root = std::env::temp_dir().join(format!("ledger-tree-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let source = Path::new(&library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy(&source, &root);
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str(extra);
    std::fs::write(&main, text).expect("the root is written");
    main
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a scratch directory");
    for entry in std::fs::read_dir(from).expect("the library is read") {
        let path = entry.expect("an entry").path();
        let target = to.join(path.file_name().expect("a name"));
        if path.is_dir() {
            copy(&path, &target);
        } else {
            std::fs::copy(&path, &target).expect("a library file");
        }
    }
}

/// The image pair law cites its totality and single-valuedness premises: without them the citation
/// is refused before Lean runs, since the pair exists only where `R` pairs the element and the union
/// `Image` reads is that pair's second component only where `R` is single-valued.
#[test]
fn the_image_pair_law_needs_the_totality_premise() {
    let main = library_copy(
        "image",
        "\nuse crate::data::seq::Nth;\nuse crate::int::modular::Range;\nuse crate::set::image::Image;\n\
         use crate::set::image::Image_nth_at;\nuse crate::set::image::Pairs_right;\n\n\
         lemma Image_nth_without_the_totality(R, xs, k):\n  \
         given 1: k in Range(length(xs))\n  \
         prove: some y in power_set(Z): [nth(xs, k, {}), y] in R && nth(Image(R, xs), k, {}) = y\n  \
         proof:\n    \
         2. some y in power_set(Z): [nth(xs, k, {}), y] in R && nth(Image(R, xs), k, {}) = y by Image_nth_at(1)\n",
    );
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("Image_nth_at needs 3 premises, and 1 were cited"),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(main.parent().expect("the scratch root"));
}

/// The successor law is citable only with its premise: at `k = -1` the unconditional form forces
/// the head to equal `nth(xs, -1, 0)`, so the law's conclusion carries `k in Range(length(xs))` and a
/// step that drops the premise does not reach its statement.
#[test]
fn the_successor_law_needs_the_range_premise() {
    let main = library_copy(
        "nth",
        "\nuse crate::int::modular::Range;\nuse crate::seq::Nth_succ;\n\n\
         lemma Nth_succ_without_the_range:\n  \
         prove: all t in Z: all xs in Seq Int: all k in Z: nth(cons(t, xs), k + 1, 0) = nth(xs, k, 0)\n  \
         proof:\n    \
         1. all t in Z: all xs in Seq Int: all k in Z: nth(cons(t, xs), k + 1, 0) = nth(xs, k, 0) by \
         Nth_succ(d = 0)\n",
    );
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("k in {k in Z: (0 < k || 0 = k) && k < length(xs)} =>"),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(main.parent().expect("the scratch root"));
}

/// `Ring_one_unique` needs its `one in A` premise: `Ring_on` states the multiplicative identity law
/// and not that the identity is a carrier element, so a citation that passes `e in A` where the
/// premise is `one in A` is refused.
#[test]
fn the_identity_uniqueness_needs_the_identity_in_the_carrier() {
    let main = library_copy("one", "");
    let file = main
        .parent()
        .expect("the library has a directory")
        .join("algebra/ring_basic.ledger");
    let mut text = std::fs::read_to_string(&file).expect("a library file");
    text.push_str(
        "\nlemma One_unique_without_one(A, Add, Mul, zero, one, e):\n  \
         given 1: Ring_on(A, Add, Mul, zero, one)\n  \
         given 2: e in A\n  \
         given 3: Op_identity(A, Mul, e)\n  \
         prove: e = one\n  \
         proof:\n    \
         4. e = one by Ring_one_unique(A = A, Add = Add, Mul = Mul, zero = zero, one = one, e = e, 1, 2, 3)\n",
    );
    std::fs::write(&file, text).expect("a library file");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains("the premise the citation needs is `one in A`, and the step says `e in A`"),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(main.parent().expect("the scratch root"));
}

/// `gfold_equal` and this plan's eleven — the eight set-former rules, `empty_elim`, and the
/// conditional's two — are named theorems in `std/`, not rules: none has a line. The list prints 38,
/// the 48 the plan began with minus those eleven plus `well_founded_induction`.
#[test]
fn the_retired_rules_are_not_rules() {
    let (code, text) = run(&["rules"]);
    assert_eq!(code, 0, "{text}");
    for retired in [
        "gfold_equal",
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
            !text
                .lines()
                .any(|line| line.starts_with(&format!("{retired} "))),
            "{retired} is retired, and `ledger rules` lists it: {text}"
        );
    }
    assert_eq!(text.lines().count(), 38, "{text}");
    assert!(text.contains("well_founded_induction "), "{text}");
}
