//! The two readings the generator rests on: which lines are declarations, which sorts their
//! binders take, and which names a ledger file can write. Plus emissions over scratch trees, since
//! the files are the output.

use std::path::PathBuf;

use ast::SortName;

use crate::lean::{Mapped, Unread, declarations, signature};
use crate::ledger::mapped;
use crate::{Failure, Reason, emit};

fn names(text: &str) -> Vec<String> {
    declarations(text)
        .into_iter()
        .map(|declaration| declaration.name)
        .collect()
}

fn sorts(rest: &str) -> Mapped {
    signature(rest).expect("the signature maps")
}

#[test]
fn a_declaration_is_a_keyword_at_column_zero_and_a_name() {
    let text = concat!(
        "import New.Zeros\n",
        "\n",
        "theorem riemannHypothesis : RiemannHypothesis := by\n",
        "  trivial\n",
        "  theorem indented_is_no_declaration : True := trivial\n",
        "theorem. Hence a prose line in a doc comment names nothing.\n",
        "lemma New.zeros_on_line : True := by trivial\n",
        "lemma New.zeta_zeros_on_line\n",
        "lemma). A second prose line.\n",
    );
    assert_eq!(
        names(text),
        [
            "riemannHypothesis",
            "New.zeros_on_line",
            "New.zeta_zeros_on_line"
        ]
    );
}

#[test]
fn an_attribute_a_modifier_and_a_comment_do_not_hide_a_declaration() {
    let text = concat!(
        "/-- A prose line at the first column is not a declaration:\n",
        "theorem is a word, and so is a `lemma` that ends a line.\n",
        "-/\n",
        "@[simp]\n",
        "theorem attributed : True := trivial\n",
        "@[simp, norm_cast] protected lemma modified : True := trivial\n",
        "public noncomputable theorem exposed : True := trivial\n",
        "/- an outer /- nested -/ block, and its theorem is prose -/\n",
        "-- theorem commented_out : True := trivial\n",
        "theorem real : True := trivial\n",
    );
    assert_eq!(names(text), ["attributed", "modified", "exposed", "real"]);
}

#[test]
fn a_dotted_name_is_written_with_an_underscore() {
    assert_eq!(
        mapped("New.zeros_on_line").as_deref(),
        Some("New_zeros_on_line")
    );
    assert_eq!(
        mapped("_root_.New.mul_lt_l₀").as_deref(),
        Some("_root__New_mul_lt_l₀")
    );
}

#[test]
fn a_name_a_ledger_file_cannot_write_is_no_name() {
    for declaration in ["New.zeros_on_line'", "`New.foo`.", "", "i", "all", "0th"] {
        assert_eq!(mapped(declaration), None, "{declaration}");
    }
}

#[test]
fn each_number_type_maps_to_its_sort() {
    let mapped = sorts(" (a : ℕ) (b : ℤ) (c : ℚ) (d : ℝ) (e : ℂ) : True := trivial");
    assert_eq!(
        mapped.sorts,
        [
            SortName::Int,
            SortName::Int,
            SortName::Rat,
            SortName::Real,
            SortName::Complex
        ]
    );
    assert_eq!(mapped.dropped, 0);
    let mapped = sorts(" (a : Nat) (b : Int) (c : Rat) (d : Real) (e : Complex) : True := trivial");
    assert_eq!(
        mapped.sorts,
        [
            SortName::Int,
            SortName::Int,
            SortName::Rat,
            SortName::Real,
            SortName::Complex
        ]
    );
}

#[test]
fn a_binder_type_that_is_not_a_proposition_is_the_opaque_sort() {
    let mapped = sorts(" (α : Type) (A : Matrix n m k) (R : Type*) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Any, SortName::Any, SortName::Any]);
    assert_eq!(mapped.dropped, 0);
    let mapped = sorts(" x y : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Any, SortName::Any]);
    let mapped = sorts(" [CommRing R] : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Any]);
}

#[test]
fn a_binder_whose_type_is_inferred_is_the_opaque_sort() {
    let mapped = sorts(" {z} (x) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Any, SortName::Any]);
    assert_eq!(mapped.dropped, 0);
}

#[test]
fn a_primed_name_and_a_strict_implicit_group_are_read() {
    let mapped = sorts(" x' (h' : x < y) ⦃z⦄ : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Any, SortName::Any]);
    assert_eq!(mapped.dropped, 1);
}

#[test]
fn an_implicit_sort_binder_is_arity_and_an_instance_binder_is_a_hypothesis() {
    let mapped = sorts(" {x : ℝ} [NeZero n] (y : ℕ) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Real, SortName::Int]);
    assert_eq!(mapped.dropped, 1);
}

#[test]
fn binders_that_span_lines_are_read_in_order() {
    let mapped = sorts(" {x : ℝ}\n  (n : ℕ)\n  (h : 0 < x) : True := by trivial");
    assert_eq!(mapped.sorts, [SortName::Real, SortName::Int]);
    assert_eq!(mapped.dropped, 1);
}

/// A comment is one comment to every reader, nested blocks included: a signature reads the same
/// whatever a comment inside it says, and a delimiter or a colon in one is not structure.
#[test]
fn a_comment_inside_a_signature_is_no_part_of_it() {
    let mapped = sorts(" (x : ℕ) /- outer /- inner -/ still inner -/ (y : ℚ) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Int, SortName::Rat]);
    assert_eq!(mapped.dropped, 0);
    let mapped = sorts(" (x /- ) : ( -/ : ℕ) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Int]);
    let mapped = sorts(" (h : ℕ /- the count -/) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Int]);
    let mapped = sorts(" (x : ℕ) -- a line comment with a ( in it\n  (y : ℚ) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Int, SortName::Rat]);
    assert_eq!(mapped.dropped, 0);
}

#[test]
fn a_declaration_with_no_binders_is_nullary() {
    let mapped = sorts(" : RiemannHypothesis := by trivial");
    assert_eq!(mapped.sorts, []);
    assert_eq!(mapped.dropped, 0);
    assert!(
        mapped_err(" := by trivial")
            .detail
            .contains("no statement type")
    );
}

#[test]
fn a_proposition_binder_is_a_dropped_hypothesis_not_a_sort() {
    let mapped = sorts(" (h : x < y) (hy : x = 0) (hz : p ∣ q) : True := trivial");
    assert_eq!(mapped.sorts, []);
    assert_eq!(mapped.dropped, 3);
    let mapped =
        sorts(" {x : ℝ} {nx ny : ℕ} (h : IsNat x nx) (hy : ny * ny = nx) : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Real, SortName::Int, SortName::Int]);
    assert_eq!(mapped.dropped, 2);
}

/// A default value after `:=` is not part of a binder's type. Read whole, `ℕ := 0` carries an `=`
/// and would be a hypothesis: the parameter would vanish from the arity and land in the dropped
/// count.
#[test]
fn a_default_value_is_not_part_of_a_binders_type() {
    let mapped = sorts(" (n : ℕ := 0) {m : ℚ := 1/2} : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Int, SortName::Rat]);
    assert_eq!(mapped.dropped, 0);
}

#[test]
fn an_arrow_binder_is_a_dropped_hypothesis() {
    let mapped = sorts(" (f : ℕ → ℕ) (g : R →+* S) {x : ℝ} : True := trivial");
    assert_eq!(mapped.sorts, [SortName::Real]);
    assert_eq!(mapped.dropped, 2);
}

#[test]
fn a_signature_that_cannot_be_read_is_reported_not_guessed() {
    assert!(
        mapped_err(" (h : P\n : True := trivial")
            .detail
            .contains("no top-level")
    );
    assert!(
        mapped_err(" := by trivial")
            .detail
            .contains("no statement type")
    );
    assert!(
        mapped_err(" (x : ℕ] : True := trivial")
            .detail
            .contains("mismatched")
    );
    assert!(
        mapped_err(" (h : True)) : True := trivial")
            .detail
            .contains("unbalanced")
    );
    // A blank line ends a signature that never reaches a `:`, so the reader stops there instead of
    // reading the next declaration's `:` and its binders into this one.
    assert!(
        mapped_err(" (x : ℕ)\n\nlemma next : True := trivial")
            .detail
            .contains("before the body")
    );
    // A block comment that never closes has no extent, so no scanner walks past one.
    assert!(
        mapped_err(" (x : ℕ) /- never closed : True := trivial")
            .detail
            .contains("unclosed block comment")
    );
}

fn mapped_err(rest: &str) -> Unread {
    signature(rest).expect_err("the signature is not mapped")
}

/// A tree with two modules, one of them naming a declaration twice and one declaring nothing.
fn scratch(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("ledger-gen-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(lean.join("New")).expect("a scratch tree");
    std::fs::write(lean.join("Statements.lean"), "def Zeros : Prop := True\n")
        .expect("the empty module");
    std::fs::write(
        lean.join("New/Main.lean"),
        concat!(
            "lemma New.zeros_on_line : True := by trivial\n",
            "theorem New.zeta_zeros_on_line : True := New.zeros_on_line\n",
            "lemma New.zeros_on_line : True := by trivial\n",
            "lemma primed' : True := trivial\n",
        ),
    )
    .expect("the module");
    root
}

#[test]
fn every_module_emits_a_file_and_the_rest_is_reported() {
    let root = scratch("emit");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    assert_eq!(report.modules, 4);
    assert_eq!(report.files, 2);
    assert_eq!(report.declarations, 2);
    assert_eq!(report.parameters, 0);
    assert_eq!(report.hypotheses, 0);
    let skipped: Vec<&str> = report
        .skipped
        .iter()
        .map(|skip| skip.declaration.as_str())
        .collect();
    assert_eq!(skipped, ["New.zeros_on_line", "primed'"]);
    assert_eq!(
        report.summary(),
        "4 mod units, 2 files, 2 declarations, all attributed, 2 skipped: 1 already declared, 1 \
         not a ledger name"
    );
    let main = std::fs::read_to_string(out.join("lean/New/Main.ledger")).expect("the file");
    assert!(
        main.contains("source: lean:New.Main.New.zeta_zeros_on_line"),
        "{main}"
    );
    assert!(
        main.starts_with(
            "# Lean module New.Main, 2 declarations, all attributed, 2 skipped, 0 parameters, 0 \
             hypotheses dropped."
        ),
        "{main}"
    );
    let empty = std::fs::read_to_string(out.join("lean/Statements.ledger")).expect("the file");
    assert!(
        empty.starts_with(
            "# Lean module Statements, 0 declarations, all attributed, 0 parameters, 0 hypotheses \
             dropped."
        ),
        "{empty}"
    );
    let root_file = std::fs::read_to_string(out.join("main.ledger")).expect("the crate root");
    assert!(root_file.ends_with("mod lean;\n"), "{root_file}");
    let first = std::fs::read_to_string(out.join("lean/mod.ledger")).expect("the first level");
    assert!(first.ends_with("mod New;\nmod Statements;\n"), "{first}");
    let nested = std::fs::read_to_string(out.join("lean/New/mod.ledger")).expect("below New");
    assert!(nested.ends_with("mod Main;\n"), "{nested}");
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

#[test]
fn a_predicate_carries_its_sorts_and_the_import_claims_their_closure() {
    let root = scratch("sorts");
    std::fs::write(
        root.join("lean/New/Sorts.lean"),
        concat!(
            "lemma tagged {x : ℝ} (n : ℕ) (h : 0 < x) : True := trivial\n",
            "lemma basis (α : Type) : True := trivial\n",
            "lemma function (f : ℕ → ℕ) : True := trivial\n",
        ),
    )
    .expect("the module");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    assert_eq!(report.declarations, 5);
    assert_eq!(report.parameters, 3);
    assert_eq!(report.hypotheses, 2);
    assert_eq!(
        report.summary(),
        "5 mod units, 3 files, 5 declarations, all attributed, 2 skipped: 1 already declared, 1 \
         not a ledger name; 2 hypothesis binders dropped"
    );
    let text = std::fs::read_to_string(out.join("lean/New/Sorts.ledger")).expect("the file");
    assert!(text.contains("predicate tagged : Real -> Int\n"), "{text}");
    assert!(
        text.contains("prove: all x0 in Real: all x1 in Z: tagged(x0, x1)"),
        "{text}"
    );
    assert!(text.contains("predicate basis : Any\n"), "{text}");
    assert!(text.contains("prove: all x0 in Any: basis(x0)"), "{text}");
    assert!(text.contains("predicate function\n"), "{text}");
    assert!(
        text.starts_with(
            "# Lean module New.Sorts, 3 declarations, all attributed, 3 parameters, 2 \
             hypotheses dropped."
        ),
        "{text}"
    );
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// One dropped hypothesis is one binder: the closing line's noun follows the count, and the header
/// says how many were dropped.
#[test]
fn one_dropped_hypothesis_is_one_binder() {
    let root = scratch("one-hypothesis");
    std::fs::write(
        root.join("lean/New/One.lean"),
        "lemma tagged (h : 0 < x) : True := trivial\n",
    )
    .expect("the module");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    assert_eq!(report.parameters, 0);
    assert_eq!(report.hypotheses, 1);
    assert_eq!(
        report.summary(),
        "5 mod units, 3 files, 3 declarations, all attributed, 2 skipped: 1 already declared, 1 \
         not a ledger name; 1 hypothesis binder dropped"
    );
    let text = std::fs::read_to_string(out.join("lean/New/One.ledger")).expect("the file");
    assert!(text.contains("predicate tagged\n"), "{text}");
    assert!(
        text.starts_with(
            "# Lean module New.One, 1 declarations, all attributed, 0 parameters, 1 \
                          hypotheses dropped."
        ),
        "{text}"
    );
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// A module whose second declaration maps to the import name the first one already wrote: the two
/// names are one ledger name pair, so the second cannot be emitted beside the first.
#[test]
fn a_name_that_collides_with_an_attribution_is_skipped_not_merged() {
    let root = scratch("collide");
    std::fs::write(
        root.join("lean/New/Collide.lean"),
        concat!(
            "lemma alpha : True := by trivial\n",
            "lemma alpha_attributed : True := by trivial\n",
        ),
    )
    .expect("the module");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    let collide: Vec<&crate::Skip> = report
        .skipped
        .iter()
        .filter(|skip| skip.module == "New.Collide")
        .collect();
    let [skip] = collide.as_slice() else {
        panic!("one skip: {collide:?}");
    };
    assert_eq!(skip.declaration, "alpha_attributed");
    assert_eq!(
        skip.reason,
        Reason::Collision {
            name: "alpha_attributed".to_owned()
        }
    );
    let text = std::fs::read_to_string(out.join("lean/New/Collide.ledger")).expect("the file");
    assert_eq!(text.matches("predicate alpha").count(), 1, "{text}");
    assert_eq!(
        text.matches("predicate alpha_attributed\n").count(),
        0,
        "{text}"
    );
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// A declaration whose binders do not read is skipped with its reason rather than guessed at as
/// nullary, and the closing line names the category so a tree cannot read as complete.
#[test]
fn a_signature_that_cannot_be_read_is_skipped_not_guessed() {
    let root = scratch("unreadable");
    std::fs::write(
        root.join("lean/New/Unread.lean"),
        concat!(
            "lemma broken (x : ℕ)\n",
            "\n",
            "lemma fine : True := trivial\n",
        ),
    )
    .expect("the module");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    let unread: Vec<&crate::Skip> = report
        .skipped
        .iter()
        .filter(|skip| skip.module == "New.Unread")
        .collect();
    let [skip] = unread.as_slice() else {
        panic!("one skip: {unread:?}");
    };
    assert_eq!(skip.declaration, "broken");
    assert_eq!(
        skip.reason,
        Reason::Unreadable {
            detail: "no top-level `:` before the body".to_owned()
        }
    );
    assert_eq!(
        skip.reason.detail(),
        "unreadable signature: no top-level `:` before the body"
    );
    assert_eq!(
        report.summary(),
        "5 mod units, 3 files, 3 declarations, all attributed, 3 skipped: 1 already declared, 1 \
         not a ledger name, 1 unreadable signature"
    );
    let text = std::fs::read_to_string(out.join("lean/New/Unread.ledger")).expect("the file");
    assert_eq!(text.matches("predicate fine\n").count(), 1, "{text}");
    assert_eq!(text.matches("broken").count(), 0, "{text}");
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// Nothing is written before the directory is refused: a half-written tree is not a report.
#[test]
fn a_misplaced_out_directory_is_refused_before_anything_is_written() {
    let root = scratch("misplaced");
    let out = root.join("not-assumptions");
    let failure = emit(&root.join("lean"), &out).expect_err("nothing is emitted");
    assert!(matches!(failure, Failure::Misplaced(_)), "{failure:?}");
    assert!(
        failure
            .message()
            .contains("under a directory named `assumptions` or `std/mathlib`"),
        "{}",
        failure.message()
    );
    assert!(!root.join("not-assumptions").exists(), "{root:?}");
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// A component a `mod` line cannot name would leave a file nothing reaches, so the tree is refused
/// and nothing is written: not the good modules, and not the wiring either.
#[test]
fn a_component_that_cannot_be_a_mod_name_writes_nothing() {
    for (name, file) in [
        ("spaced", "My Dir/Mod.lean"),
        ("dotted", "New/Main.v2.lean"),
    ] {
        let root = scratch(&format!("name-{name}"));
        let path = root.join("lean").join(file);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a scratch tree");
        std::fs::write(&path, "lemma x : True := trivial\n").expect("the module");
        let out = root.join("assumptions");
        let failure = emit(&root.join("lean"), &out).expect_err("nothing is emitted");
        assert!(
            matches!(failure, Failure::Refused(_)),
            "{file}: {failure:?}"
        );
        assert!(
            failure.message().contains("cannot be a `mod` name"),
            "{file}: {}",
            failure.message()
        );
        assert!(!out.exists(), "{file}: nothing is written");
        std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
    }
}

#[test]
fn a_module_named_like_a_ledger_keyword_takes_a_trailing_underscore() {
    let root = std::env::temp_dir().join(format!("ledger-gen-keyword-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lean = root.join("lean");
    std::fs::create_dir_all(lean.join("Complex")).expect("a scratch tree");
    for module in ["Int", "Rat", "Set"] {
        std::fs::write(
            lean.join(format!("{module}.lean")),
            format!("lemma {module}_decl : True := trivial\n"),
        )
        .expect("the module");
    }
    std::fs::write(
        lean.join("Complex/Sub.lean"),
        "lemma sub : True := trivial\n",
    )
    .expect("a module below a keyword directory");
    let out = root.join("assumptions");
    let report = emit(&lean, &out).expect("the tree is emitted");
    assert_eq!(report.files, 4);
    let wiring = std::fs::read_to_string(out.join("lean/mod.ledger")).expect("the wiring");
    assert_eq!(
        wiring,
        concat!(
            "# The modules of lean: one `mod` per file and directory below it.\n",
            "mod Complex_;\nmod Int;\nmod Rat_;\nmod Set;\n",
        )
    );
    for (file, cited) in [
        ("lean/Complex_/Sub.ledger", "lean:Complex.Sub.sub"),
        ("lean/Int.ledger", "lean:Int.Int_decl"),
        ("lean/Rat_.ledger", "lean:Rat.Rat_decl"),
        ("lean/Set.ledger", "lean:Set.Set_decl"),
    ] {
        let text = std::fs::read_to_string(out.join(file))
            .unwrap_or_else(|error| panic!("{file}: {error}"));
        assert!(text.contains(&format!("source: {cited}")), "{file}: {text}");
    }
    let nested =
        std::fs::read_to_string(out.join("lean/Complex_/mod.ledger")).expect("below Complex");
    assert!(nested.ends_with("mod Sub;\n"), "{nested}");
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

/// Two modules that want one ledger name, a module named `Mod`, which would be the wiring file a
/// directory holds on a host that ignores case, and a directory named `Rat__` that already holds the
/// `_` a file's own escape would take: each takes another `_` until its name is free.
#[test]
fn a_name_another_entry_holds_takes_another_underscore() {
    let root = scratch("escaped-collide");
    for module in ["Mod", "Mod_", "Rat", "Rat_"] {
        std::fs::write(
            root.join(format!("lean/{module}.lean")),
            format!("lemma {module}_decl : True := trivial\n"),
        )
        .expect("the module");
    }
    std::fs::create_dir_all(root.join("lean/Rat__")).expect("a directory beside the files");
    std::fs::write(
        root.join("lean/Rat__/Sub.lean"),
        "lemma sub : True := trivial\n",
    )
    .expect("a module below the directory");
    let out = root.join("assumptions");
    let report = emit(&root.join("lean"), &out).expect("the tree is emitted");
    assert_eq!(report.files, 7);
    let wiring = std::fs::read_to_string(out.join("lean/mod.ledger")).expect("the wiring");
    assert_eq!(
        wiring,
        concat!(
            "# The modules of lean: one `mod` per file and directory below it.\n",
            "mod Mod_;\nmod Mod__;\nmod New;\nmod Rat_;\nmod Rat__;\nmod Rat___;\n",
            "mod Statements;\n",
        )
    );
    for (file, cited) in [
        ("lean/Mod_.ledger", "lean:Mod.Mod_decl"),
        ("lean/Mod__.ledger", "lean:Mod_.Mod__decl"),
        ("lean/Rat_.ledger", "lean:Rat.Rat_decl"),
        ("lean/Rat___.ledger", "lean:Rat_.Rat__decl"),
        ("lean/Rat__/Sub.ledger", "lean:Rat__.Sub.sub"),
    ] {
        let text = std::fs::read_to_string(out.join(file))
            .unwrap_or_else(|error| panic!("{file}: {error}"));
        assert!(text.contains(&format!("source: {cited}")), "{file}: {text}");
    }
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

#[test]
fn one_tree_in_gives_the_same_bytes_out() {
    let root = scratch("twice");
    emit(&root.join("lean"), &root.join("first/assumptions")).expect("the tree is emitted");
    emit(&root.join("lean"), &root.join("second/assumptions")).expect("the tree is emitted again");
    for path in [
        "main.ledger",
        "lean/mod.ledger",
        "lean/New/mod.ledger",
        "lean/New/Main.ledger",
        "lean/Statements.ledger",
    ] {
        let first =
            std::fs::read(root.join("first/assumptions").join(path)).expect("the first tree");
        let second =
            std::fs::read(root.join("second/assumptions").join(path)).expect("the second tree");
        assert_eq!(first, second, "{path}");
    }
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}

#[test]
fn a_tree_that_is_not_there_is_unreadable() {
    let root = scratch("absent");
    let missing = root.join("nowhere");
    let failure = emit(&missing, &root.join("out/assumptions")).expect_err("nothing is emitted");
    assert!(matches!(failure, Failure::Unreadable(_)));
    std::fs::remove_dir_all(&root).expect("the scratch tree is gone");
}
