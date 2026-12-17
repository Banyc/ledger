//! What `--emit-lean` writes: the tree's shape, the replay's declaration order, and the same bytes
//! twice.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use certify::{Failure, Report, Request, run};

/// A scratch directory that removes itself, so a failed test leaves nothing behind.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path =
            std::env::temp_dir().join(format!("ledger-certify-{}-{name}", std::process::id()));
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

fn emit(roots: &[PathBuf], out: &Path) -> Result<Report, Failure> {
    run(&Request {
        roots,
        out: Some(out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).expect("the emitted file")
}

/// Every emitted file, by the path below the emit directory, with its bytes.
fn tree(directory: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut found = BTreeMap::new();
    let mut pending = vec![directory.to_path_buf()];
    while let Some(path) = pending.pop() {
        for entry in std::fs::read_dir(&path).expect("the emit directory") {
            let entry = entry.expect("a directory entry").path();
            if entry.is_dir() {
                pending.push(entry);
            } else {
                let key = entry
                    .strip_prefix(directory)
                    .expect("a file below the directory")
                    .to_path_buf();
                found.insert(key, std::fs::read(&entry).expect("the emitted file"));
            }
        }
    }
    found
}

const FORWARD: &str = "\
def Nonneg = {n in Z: 0 < n || 0 = n}

lemma Uses(P/1):
  prove: all v in {n in Nonneg: P(n)}: 0 < v || 0 = v
  proof:
    1. all v in {n in Nonneg: P(n)}: 0 < v || 0 = v by Nonneg_of_subset(P = P(n))

lemma Nonneg_of_subset(P/1):
  prove: all v in {n in Nonneg: P(n)}: 0 < v || 0 = v
  proof:
    1. all v in {n in Nonneg: P(n)}: 0 < v || 0 = v by all_intro
      2. v in {n in Nonneg: P(n)} by intro
      3. v in Nonneg && P(v) by comprehend_out(2)
      4. v in Nonneg by and_elim_l(3)
      5. v in Z && (0 < v || 0 = v) by comprehend_out(4)
      6. 0 < v || 0 = v by and_elim_r(5)
      end
";

#[test]
fn a_value_parameter_at_an_unresolved_sort_is_a_type_parameter() {
    let scratch = Scratch::new("poly");
    let file = scratch.write(
        "poly.ledger",
        "lemma Same(a, b, c):\n  given 1: a = b\n  given 2: c = c\n  prove: a = b\n  proof:\n    3. a = b by hypothesis(1)\n",
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("poly.lean"));
    // `a` and `b` are one sort and `c` is another, and each type parameter is named for the sort's
    // index, so two sorts stay two types and one sort stays one.
    assert!(
        text.contains(
            "theorem Same {α1 : Type} {α2 : Type} (a : α1) (b : α1) (c : α2) (h1 : a = b)"
        ),
        "{text}"
    );
}

#[test]
fn a_sequence_nth_reads_is_the_type_parameter_with_its_inhabited_instance() {
    let scratch = Scratch::new("inhabited");
    let file = scratch.write(
        "nth.ledger",
        "lemma Same(xs):\n  prove: nth(xs, 0) = nth(xs, 0)\n  proof:\n    1. nth(xs, 0) = nth(xs, 0) by eq_refl\n",
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("nth.lean"));
    // `Ledger.nth` is total through `default`, so the element sort it reads needs `Inhabited`; the
    // type parameter is the one the sequence's own binder names.
    assert!(
        text.contains("theorem Same {α4 : Type} [Inhabited α4] (xs : List α4)"),
        "{text}"
    );
}

#[test]
fn a_lemma_the_schedule_drops_is_refused_rather_than_left_out() {
    let scratch = Scratch::new("cycle");
    let file = scratch.write(
        "cycle.ledger",
        "lemma Base(a, b):\n  given 1: a = b\n  prove: a = b\n  proof:\n    2. a = b by Base(1)\n",
    );
    let out = scratch.join("lean");
    let failure = emit(&[file], &out).expect_err("a self-citing lemma is refused");
    assert!(
        failure.message().contains("Base cites itself"),
        "{}",
        failure.message()
    );
}

#[test]
fn a_nil_at_no_element_sort_is_refused_rather_than_written_bare() {
    let scratch = Scratch::new("nil");
    let file = scratch.write(
        "nil.ledger",
        "lemma Nil_with_no_element:\n  prove: append(nil, nil) = nil\n  proof:\n    1. append(nil, nil) = nil by eq_refl\n",
    );
    let out = scratch.join("lean");
    let failure = emit(&[file], &out).expect_err("a `nil` at no element sort is refused");
    assert!(
        failure.message().contains("has no element sort pinned"),
        "{}",
        failure.message()
    );
}

#[test]
fn a_nil_at_a_pinned_element_sort_is_written_at_its_type() {
    let scratch = Scratch::new("nil-typed");
    let file = scratch.write(
        "typed.ledger",
        "lemma Cons_one:\n  prove: [1] = [1]\n  proof:\n    1. [1] = [1] by eq_refl\n",
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("typed.lean"));
    // `[]` is read at a `List α`, so the type is written from the row's Lean spelling and no bare
    // `[]` is left for Lean to guess.
    assert!(
        text.contains("exact rfl") && text.contains("([] : List ℤ)"),
        "{text}"
    );
    assert!(!text.contains(" : [] = []"), "{text}");
}

#[test]
fn a_nil_no_cons_head_writes_is_refused() {
    let scratch = Scratch::new("nil-open");
    let file = scratch.write(
        "open.ledger",
        "lemma One_nil_written_and_one_not(x):\n  prove: cons(x, nil) = cons(x, nil) && nil = nil\n  proof:\n    1. cons(x, nil) = cons(x, nil) by eq_refl\n    2. nil = nil by eq_refl\n    3. cons(x, nil) = cons(x, nil) && nil = nil by and_intro(1, 2)\n",
    );
    let out = scratch.join("lean");
    let failure = emit(&[file], &out).expect_err("the second `nil` has no `cons` head to write it");
    // Lean reads a bare `[]`'s element type off the term around it, and the `cons` writes one for its
    // own tail alone: the `nil` beside it is a `List ?m` Lean leaves unsolved.
    assert!(
        failure.message().contains("has no element sort pinned"),
        "{}",
        failure.message()
    );
}

#[test]
fn a_nil_written_by_a_cons_head_is_left_bare() {
    let scratch = Scratch::new("nil-written");
    let file = scratch.write(
        "written.ledger",
        "lemma Cons_one_way(x):\n  prove: cons(x, nil) = cons(x, nil)\n  proof:\n    1. cons(x, nil) = cons(x, nil) by eq_refl\n",
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("written.lean"));
    assert!(
        text.contains("(List.cons x [])") && !text.contains("has no element"),
        "{text}"
    );
}

#[test]
fn an_empty_set_in_a_citation_argument_is_the_position_s_and_not_a_type_of_its_own() {
    let scratch = Scratch::new("empty-argument");
    let file = scratch.write(
        "empty.ledger",
        concat!(
            "lemma Transitive(a, b, c):\n",
            "  given 1: a = b\n",
            "  given 2: b = c\n",
            "  prove: a = c\n",
            "  proof:\n",
            "    3. a = c by eq_subst(2, 1)\n",
            "\n",
            "lemma Through(A : Set (Set Int), C : Set (Set Int)):\n",
            "  given 1: A = {}\n",
            "  given 2: {} = C\n",
            "  prove: A = C\n",
            "  proof:\n",
            "    3. A = C by Transitive(a = nth([A], 0), b = {}, c = C, 1, 2)\n",
        ),
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("empty.lean"));
    let declaration = text
        .lines()
        .find(|line| line.starts_with("theorem Through"))
        .expect("the citing theorem");
    // The position decides the empty set's element sort, and an argument written at an open one is a
    // type parameter this theorem would have to quantify over.
    assert!(!declaration.contains("{α"), "{declaration}");
}

#[test]
fn the_conditional_s_equations_are_the_simp_rewrites_of_the_tree() {
    let scratch = Scratch::new("conditional");
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/logic/conditional.ledger");
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the tree emits");
    let text = read(&out.join("conditional.lean"));
    for name in ["cond_pos", "cond_neg"] {
        assert!(
            text.contains(&format!("@[simp] theorem {name} ")),
            "{name} is the conditional's equation and carries `@[simp]`: {text}"
        );
    }
    assert_eq!(text.matches("@[simp]").count(), 2, "{text}");
}

#[test]
fn a_block_destructs_a_copy_so_the_fact_a_step_below_cites_stays_in_scope() {
    let scratch = Scratch::new("kept");
    let file = scratch.write(
        "kept.ledger",
        concat!(
            "lemma Through(A : Set Int):\n",
            "  given 1: 0 in A || 0 in A\n",
            "  prove: 0 in A || 0 in A\n",
            "  proof:\n",
            "    2. 0 in A || 0 in A by hypothesis(1)\n",
            "    3. 0 in A || 0 in A by or_elim(2)\n",
            "      4. 0 in A by suppose(2)\n",
            "      5. 0 in A || 0 in A by hypothesis(2)\n",
            "      end\n",
            "      6. 0 in A by suppose(2)\n",
            "      7. 0 in A || 0 in A by or_intro_r(6)\n",
            "      end\n",
        ),
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("kept.lean"));
    let destruct = text
        .lines()
        .find(|line| line.contains("rcases "))
        .expect("the `or_elim` destructs its fact");
    // `rcases` clears the hypothesis it reads, and step 5 cites that fact below it: the name has to be
    // one the destruct does not take.
    assert!(
        !destruct.contains("rcases h2 "),
        "the block destructs the fact step 5 cites, so its name leaves scope: {destruct}"
    );
}

#[test]
fn a_nth_at_an_uninhabited_element_sort_is_refused() {
    let scratch = Scratch::new("nth-uninhabited");
    let file = scratch.write(
        "nth.ledger",
        "lemma Nth_at_any(xs : Seq Any):\n  prove: nth(xs, 0) = nth(xs, 0)\n  proof:\n    1. nth(xs, 0) = nth(xs, 0) by eq_refl\n",
    );
    let out = scratch.join("lean");
    let failure = emit(&[file], &out).expect_err("`nth` at an uninhabited sort is refused");
    assert!(
        failure
            .message()
            .contains("reads an element of Any, and Lean has no `Inhabited Any` instance"),
        "{}",
        failure.message()
    );
}

#[test]
fn a_citing_lemma_is_written_after_the_lemma_it_cites() {
    let scratch = Scratch::new("forward");
    let file = scratch.write("forward.ledger", FORWARD);
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("forward.lean"));
    let cited = text
        .find("theorem Nonneg_of_subset")
        .expect("the cited lemma");
    let citing = text.find("theorem Uses").expect("the citing lemma");
    assert!(
        cited < citing,
        "the citing lemma must come second, because Lean has no forward reference:\n{text}"
    );
}

#[test]
fn a_citation_applies_its_parameters_and_the_cited_premises() {
    let scratch = Scratch::new("citation");
    let file = scratch.write("citation.ledger", FORWARD);
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("citation.lean"));
    assert!(
        text.contains("exact Nonneg_of_subset (P := fun (n : ℤ) => P n)"),
        "{text}"
    );

    let file = scratch.write(
        "values.ledger",
        concat!(
            "lemma Base(b, c):\n",
            "  given 1: 0 < b\n",
            "  given 2: b * c = c\n",
            "  prove: b * c = c\n",
            "  proof:\n",
            "    3. b * c = c by hypothesis(2)\n",
            "\n",
            "lemma Uses(b, c):\n",
            "  given 1: 0 < b\n",
            "  given 2: b * c = c\n",
            "  prove: b * c = c\n",
            "  proof:\n",
            "    3. b * c = c by Base(2, b = b, c = c)\n",
        ),
    );
    let out = scratch.join("values");
    emit(&[file], &out).expect("the value parameters emit");
    let text = read(&out.join("values.lean"));
    assert!(text.contains("exact Base (b := b) (c := c) h2"), "{text}");
}

/// A predicate parameter of any arity writes one lambda over the holes the citation names, in the
/// order the parameter applies them, so a graph `t = Tree_node(l, x, r)` fills the four arguments of
/// a `P/4` at one site. The fixture is `tests/machinery/holes.ledger`, which `check` reads too.
#[test]
fn a_citation_writes_a_lambda_over_every_hole_in_order() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/machinery/holes.ledger");
    let scratch = Scratch::new("holes");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("the holes emit");
    let text = read(&out.join("holes.lean"));
    for lambda in [
        "(P := fun (p : Set ℤ) (q : ℤ) => p = {u ∈ (Set.univ : Set ℤ) | u = q})",
        "(P := fun (l : Set ℤ) (x : ℤ) (r : Set ℤ) => l = {u ∈ (Set.univ : Set ℤ) | ((u = x) ∨ (u ∈ l)) ∨ (u ∈ r)})",
        "(P := fun (t : Set ℤ) (l : Set ℤ) (x : ℤ) (r : Set ℤ) => t = {u ∈ (Set.univ : Set ℤ) | ((u = x) ∨ (u ∈ l)) ∨ (u ∈ r)})",
    ] {
        assert!(text.contains(lambda), "{lambda} is missing: {text}");
    }
}

/// An argument the cited declaration does not name takes nothing out of the application, so the
/// writer refuses it rather than writing a theorem application the citation does not ask for.
#[test]
fn a_citation_argument_must_name_a_distinct_parameter() {
    let scratch = Scratch::new("citation-argument");
    for (stem, cited, reason) in [
        (
            "stray",
            "Nonneg_of_subset(Q = P(n))",
            "Nonneg_of_subset has no parameter Q",
        ),
        (
            "repeated",
            "Nonneg_of_subset(P = P(n), P = P(n))",
            "Nonneg_of_subset's parameter P is cited twice",
        ),
    ] {
        let file = scratch.write(
            &format!("{stem}.ledger"),
            &format!(
                "{FORWARD}\nlemma Strains(P/1):\n  prove: all v in {{n in Nonneg: P(n)}}: 0 < v || 0 = v\n  proof:\n    1. all v in {{n in Nonneg: P(n)}}: 0 < v || 0 = v by {cited}\n"
            ),
        );
        let out = scratch.join(stem);
        let failure = emit(&[file], &out).expect_err("the citation is refused");
        let Failure::Refused(refusals) = &failure else {
            panic!("a refusal, not {}", failure.message());
        };
        assert!(
            refusals
                .iter()
                .any(|refusal| refusal.to_string().contains(reason)),
            "{stem} must say `{reason}`: {refusals:?}"
        );
    }
}

/// A citation the writer cannot apply is refused there rather than written as a theorem application
/// that names a declaration Lean does not have, an argument of the wrong kind, or a lambda it cannot
/// build.
#[test]
fn a_citation_the_writer_cannot_apply_is_refused() {
    let scratch = Scratch::new("citation-apply");
    const BASE: &str = "lemma Base(a, b):\n  given 1: a = b\n  prove: a = b\n  proof:\n    2. a = b by hypothesis(1)\n";
    const PREDICATE: &str = "lemma Base(P/1):\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n";
    const BINARY: &str = "lemma Base(R/2):\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n";
    for (stem, prefix, cited, reason) in [
        ("no-lemma", "", "NotALemma()", "NotALemma is not a lemma"),
        (
            "value-kind",
            BASE,
            "Base(1, a = (0 = 0))",
            "a value parameter takes a term, and `0 = 0` is a statement",
        ),
        (
            "predicate-kind",
            PREDICATE,
            "Base(P = 0)",
            "a predicate parameter takes a statement, not",
        ),
        (
            "two-holes",
            PREDICATE,
            "Base(P = (a = b))",
            "the argument for P must have one free variable the scope does not bind, and this one \
             has 2: `a`, `b`",
        ),
        (
            "two-arguments",
            BINARY,
            "Base(R = (0 = 0))",
            "the argument for R names 0 holes, and the parameter takes 2",
        ),
    ] {
        let file = scratch.write(
            &format!("{stem}.ledger"),
            &format!("{prefix}\nlemma Uses(a, b):\n  given 1: a = b\n  prove: a = b\n  proof:\n    2. a = b by {cited}\n"),
        );
        let out = scratch.join(stem);
        let failure = emit(&[file], &out).expect_err("the citation is refused");
        assert!(
            failure.message().contains(reason),
            "{stem} must say `{reason}`: {}",
            failure.message()
        );
    }
}

#[test]
fn two_runs_write_identical_bytes() {
    let scratch = Scratch::new("identical");
    let file = scratch.write("forward.ledger", FORWARD);
    let first = scratch.join("first");
    let second = scratch.join("second");
    emit(std::slice::from_ref(&file), &first).expect("the first run");
    emit(&[file], &second).expect("the second run");
    assert_eq!(tree(&first), tree(&second));
}

#[test]
fn core_is_refused_rather_than_printed_as_lean_text() {
    let scratch = Scratch::new("core");
    let file = scratch.write("forward.ledger", FORWARD);
    let out = scratch.join("lean");
    let failure = run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: None,
        audit: false,
        core: true,
        run: false,
    })
    .expect_err("version one refuses --core");
    assert!(
        matches!(failure, Failure::Unsupported(ref message) if message.contains("--core")),
        "the refusal names the flag"
    );
}

#[test]
fn without_an_emit_directory_the_run_asks_for_one() {
    let scratch = Scratch::new("no-out");
    let file = scratch.write("forward.ledger", FORWARD);
    let failure = run(&Request {
        roots: std::slice::from_ref(&file),
        out: None,
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
    .expect_err("source needs a directory to write");
    assert!(
        matches!(failure, Failure::Unsupported(ref message) if message.contains("--emit-lean")),
        "the refusal names the flag"
    );
}

#[test]
fn a_primitive_step_at_an_unresolved_sort_is_refused() {
    let scratch = Scratch::new("primitive");
    let file = scratch.write(
        "primitive.ledger",
        "lemma L(x):\n  prove: x = x\n  proof:\n    1. x = x by arith\n",
    );
    let failure = emit(&[file], &scratch.join("lean")).expect_err("no sort is fixed");
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    assert!(
        refusals[0].reason.contains("arith reads one sort"),
        "{}",
        refusals[0].reason
    );
}

#[test]
fn the_opaque_sort_is_one_type_for_the_whole_tree() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/machinery/std/trusted/opaque_sort.ledger");
    let scratch = Scratch::new("any");
    let out = scratch.join("lean");
    emit(&[fixture], &out).expect("Any is a sort the translation emits");
    let text = read(&out.join("opaque_sort.lean"));
    // A signature at `Any` is the opaque prelude type, and the set of everything is `Set Any`.
    for line in [
        "axiom Opaque : Any → Prop",
        "axiom identity : Any → Any",
        "axiom size : Any → ℤ",
        "(Set.univ : Set Any)",
    ] {
        assert!(text.contains(line), "{line} is missing from:\n{text}");
    }
}

#[test]
fn a_directory_module_is_a_lean_module_of_its_own() {
    let scratch = Scratch::new("modules");
    let root = scratch.write(
        "main.ledger",
        "mod lean;\nlemma Root:\n  prove: false => false\n  proof:\n    1. false => false by imply_intro\n      2. false by suppose\n      end\n",
    );
    scratch.write(
        "lean/mod.ledger",
        "mod Statements;\nlemma Wire:\n  prove: false => false\n  proof:\n    1. false => false by imply_intro\n      2. false by suppose\n      end\n",
    );
    scratch.write(
        "lean/Statements.ledger",
        "lemma Named:\n  prove: false => false\n  proof:\n    1. false => false by imply_intro\n      2. false by suppose\n      end\n",
    );
    let out = scratch.join("lean-out");
    emit(&[root], &out).expect("the tree emits");
    for path in ["main.lean", "lean.lean", "lean/Statements.lean"] {
        assert!(out.join(path).is_file(), "{path} is written");
    }
    assert!(
        read(&out.join("main.lean")).contains("import lean"),
        "the root imports the child's module"
    );
    assert!(
        read(&out.join("lean.lean")).contains("import lean.Statements"),
        "a child imports its own child by the parent's name"
    );
    assert!(
        read(&out.join("lean/Statements.lean")).contains("namespace lean.Statements"),
        "a child is its own namespace"
    );
}

#[test]
fn one_emit_directory_holds_one_file_of_a_module_name() {
    let scratch = Scratch::new("clash");
    let first = scratch.write(
        "a/order.ledger",
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let second = scratch.write(
        "b/order.ledger",
        "lemma Two:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let failure =
        emit(&[first, second], &scratch.join("lean")).expect_err("two roots name one module");
    assert!(
        matches!(failure, Failure::Refused(_)),
        "the clash is a refusal"
    );
}

#[test]
fn no_line_names_a_sort_a_later_statement_fixes() {
    let scratch = Scratch::new("late-sort");
    let late = scratch.write(
        "late.ledger",
        "lemma Late(a):\n  given 1: a in {}\n  given 2: a = 1\n  prove: a = 1\n  proof:\n    3. a = 1 by hypothesis(2)\n",
    );
    let out = scratch.join("lean");
    emit(&[late], &out).expect("the file emits");
    let text = read(&out.join("late.lean"));
    assert!(
        !text.contains('α'),
        "no type parameter is left over:\n{text}"
    );
    assert!(text.contains("(a : ℤ)"), "{text}");
    assert!(text.contains("Set ℤ)"), "{text}");

    let applied = scratch.write(
        "applied.ledger",
        "lemma Applied(P/1):\n  given 1: P({})\n  given 2: P(Z)\n  prove: P({})\n  proof:\n    3. P({}) by hypothesis(1)\n",
    );
    emit(&[applied], &out).expect("the file emits");
    let text = read(&out.join("applied.lean"));
    assert!(
        !text.contains('α'),
        "no type parameter is left over:\n{text}"
    );
    assert!(text.contains("{P : Set ℤ → Prop}"), "{text}");
}

#[test]
fn a_set_difference_is_written_as_lean_set_difference() {
    let scratch = Scratch::new("difference");
    let file = scratch.write(
        "difference.ledger",
        "lemma Subset(x, y):\n  given 1: all n in x: n in y\n  prove: x - y = {} => false\n  proof:\n    2. x - y = {} => false by imply_intro\n      3. x - y = {} by suppose\n      end\n",
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("difference.lean"));
    assert!(text.contains("x \\ y"), "{text}");
}

#[test]
fn a_module_that_declares_nothing_writes_no_file() {
    let scratch = Scratch::new("empty-module");
    let root = scratch.write("main.ledger", "mod empty;\nmod full;\n");
    scratch.write(
        "empty.ledger",
        "# A module that declares nothing exports nothing.\n",
    );
    scratch.write(
        "full.ledger",
        "lemma One:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let out = scratch.join("lean");
    let report = emit(&[root], &out).expect("the tree emits");
    assert!(
        !out.join("empty.lean").exists(),
        "an empty module writes no file"
    );
    assert!(
        out.join("full.lean").is_file(),
        "a module that declares a lemma is written"
    );
    let main = read(&out.join("main.lean"));
    assert!(main.contains("import full"), "{main}");
    assert!(!main.contains("import empty"), "{main}");
    assert!(
        !report
            .modules
            .iter()
            .any(|module| module.ends_with("empty.lean")),
        "the report holds no empty module: {report:?}"
    );
}

/// A `use` names a declaration another module writes: the citing file imports that module, spells
/// the cited lemma by its namespace, and reads the parameter sorts the declaring module fixed.
#[test]
fn a_used_lemma_is_imported_and_qualified() {
    let scratch = Scratch::new("used-lemma");
    let root = scratch.write("main.ledger", "mod order;\nmod uses;\n");
    scratch.write(
        "order.ledger",
        "lemma Positive(a):\n  given 1: 0 < a\n  prove: 0 < a\n  proof:\n    2. 0 < a by hypothesis(1)\n",
    );
    scratch.write(
        "uses.ledger",
        "use crate::order::Positive;\n\nlemma Cites:\n  prove: 0 < 1\n  proof:\n    1. 0 < 1 by arith\n    2. 0 < 1 by Positive(1, a = 1)\n",
    );
    let out = scratch.join("lean");
    emit(&[root], &out).expect("the tree emits");
    let uses = read(&out.join("uses.lean"));
    assert!(uses.contains("import order"), "{uses}");
    assert!(
        uses.contains("exact order.Positive (a := (1 : ℤ)) h1"),
        "{uses}"
    );
}

/// A `use` that names a `def` or a `predicate` binds it the same way: the definition is a macro the
/// citing statement unfolds, and the predicate is a name the citing file spells by its namespace.
#[test]
fn a_used_def_and_predicate_are_bound() {
    let scratch = Scratch::new("used-def");
    // A predicate declaration is trusted, so it stands under `std/mathlib` or `assumptions`.
    let root = scratch.write("std/mathlib/main.ledger", "mod lib;\nmod uses;\n");
    scratch.write(
        "std/mathlib/lib.ledger",
        "def Divides(a, b) = some k in Z: b = a * k\n\npredicate Short : Int\n",
    );
    scratch.write(
        "std/mathlib/uses.ledger",
        "use crate::lib::Divides;\nuse crate::lib::Short;\n\nlemma Uses(a):\n  given 1: Divides(3, a)\n  given 2: Short(a)\n  prove: Short(a)\n  proof:\n    3. Short(a) by hypothesis(2)\n",
    );
    let out = scratch.join("lean");
    emit(&[root], &out).expect("the tree emits");
    let uses = read(&out.join("uses.lean"));
    assert!(uses.contains("import lib"), "{uses}");
    assert!(uses.contains("lib.Short a"), "{uses}");
}

/// A predicate parameter no statement applies still becomes a binder: its one hole is a type
/// parameter, written once and used by the parameter's type, not an unparenthesised `T_P_0` binder
/// Lean refuses.
#[test]
fn an_unapplied_predicate_parameter_is_a_type_parameter() {
    let scratch = Scratch::new("unapplied");
    let file = scratch.write(
        "unapplied.ledger",
        "lemma Never(P/1):\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n",
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("unapplied.lean"));
    assert!(
        text.contains("theorem Never {α0 : Type} {P : α0 → Prop}"),
        "{text}"
    );
    assert!(!text.contains("T_P"), "{text}");
}

/// The cross-module tree through Lean: the citing file's import and qualified name are what Lean
/// needs to read the used declaration. Ignored because Lean is a 5 GB build; run with
/// `LEDGER_LEAN=<pin> cargo nextest run --run-ignored only -E 'test(cross_module)'`.
#[test]
#[ignore = "Lean is a 5 GB build; run with LEDGER_LEAN=<pin> and --run-ignored only"]
fn a_cross_module_tree_is_accepted_by_lean() {
    let scratch = Scratch::new("cross-module-lean");
    let root = scratch.write("main.ledger", "mod order;\nmod uses;\n");
    scratch.write(
        "order.ledger",
        "lemma Positive(a):\n  given 1: 0 < a\n  prove: 0 < a\n  proof:\n    2. 0 < a by hypothesis(1)\n",
    );
    scratch.write(
        "uses.ledger",
        "use crate::order::Positive;\n\nlemma Cites:\n  prove: 0 < 1\n  proof:\n    1. 0 < 1 by arith\n    2. 0 < 1 by Positive(1, a = 1)\n",
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: std::slice::from_ref(&root),
        out: Some(&out),
        lean_root: None,
        audit: false,
        core: false,
        run: true,
    })
    .expect("Lean accepts the cross-module tree");
}

/// A `from:` clause abbreviates the constant it names: the file imports the module and writes an
/// `abbrev` of the translated signature, so a step that states the predicate is checked against the
/// definition. `--lean-root` is a Lake package whose build directory holds the module's `.olean`.
#[test]
fn a_backed_name_abbreviates_the_constant_and_imports_its_module() {
    let scratch = Scratch::new("backed");
    let root = scratch.join("root");
    std::fs::create_dir_all(root.join(".lake/build/lib/lean/New")).expect("a build directory");
    std::fs::write(root.join(".lake/build/lib/lean/New/Endgame.olean"), b"")
        .expect("a built module");
    std::fs::write(root.join(".lake/build/lib/lean/New.olean"), b"").expect("a built module");
    let file = scratch.write(
        "std/trusted/backed.ledger",
        "predicate Short : Complex from: lean:New.Endgame.Short\n\nsymbol zeta : Complex -> Complex from: lean:New.zeta\n",
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: Some(&root),
        audit: false,
        core: false,
        run: false,
    })
    .expect("the backed declarations emit");
    let text = read(&out.join("backed.lean"));
    assert!(text.contains("import New.Endgame"), "{text}");
    assert!(
        text.contains("abbrev Short : ℂ → Prop := New.Endgame.Short"),
        "{text}"
    );
    assert!(text.contains("abbrev zeta : ℂ → ℂ := New.zeta"), "{text}");
}

/// A `source:` clause is emitted as the theorem it names, never as an axiom: the file writes
/// `theorem Name: <statement> := by exact Module.Name` and imports that module, so the pinned
/// declaration's own type is the statement.
#[test]
fn an_import_is_the_theorem_the_source_names() {
    let scratch = Scratch::new("imported-theorem");
    let root = scratch.join("root");
    std::fs::create_dir_all(root.join(".lake/build/lib/lean/Trusted")).expect("a build directory");
    std::fs::write(root.join(".lake/build/lib/lean/Trusted/Seq.olean"), b"")
        .expect("a built module");
    let file = scratch.write(
        "std/trusted/imported.ledger",
        concat!(
            "predicate Perm : Seq Int -> Seq Int\n",
            "\n",
            "lemma Perm_refl:\n",
            "  prove: all xs in Seq Int: Perm(xs, xs)\n",
            "  source: lean:Trusted.Seq.Perm_refl\n",
        ),
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: Some(&root),
        audit: false,
        core: false,
        run: false,
    })
    .expect("the import emits");
    let text = read(&out.join("imported.lean"));
    assert!(text.contains("import Trusted.Seq"), "{text}");
    assert!(
        text.contains(
            "theorem Perm_refl: ∀ xs : List ℤ, List.Perm xs xs := by\n  exact Trusted.Seq.Perm_refl"
        ),
        "{text}"
    );
    assert!(!text.contains("axiom Perm_refl"), "{text}");
}

/// A narrower argument is read at the cited parameter's declared sort, so the proof writes the
/// coercion the step needs: `Complex`'s declaration takes `(↑n : ℂ)`, and the same citation at an
/// `Int` step is refused (`tests/refusals/citation_narrower_sort.ledger`).
#[test]
fn a_narrower_argument_is_read_at_the_declared_sort() {
    let scratch = Scratch::new("narrower-argument");
    let file = scratch.write(
        "std/broaden.ledger",
        concat!(
            "axiom C_sum(a : Complex, b : Complex): a + b = b + a\n",
            "\n",
            "lemma From_int(n : Int, z : Complex):\n",
            "  prove: n + z = z + n\n",
            "  proof:\n",
            "    1. n + z = z + n by C_sum(a = n, b = z)\n",
        ),
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
    .expect("the citation emits");
    let text = read(&out.join("broaden.lean"));
    assert!(
        text.contains("theorem From_int (n : ℤ) (z : ℂ) : ((↑n : ℂ) + z) = (z + (↑n : ℂ))"),
        "{text}"
    );
    assert!(
        text.contains("exact C_sum (a := (↑n : ℂ)) (b := z)"),
        "{text}"
    );
}

/// A `source: lean:` clause whose module the root has not built names no declaration the Lean tree
/// holds, so the file writes its statement as an axiom and imports nothing for it: only a module the
/// root has built gives the `exact` a term, which is `Trusted.Seq` beside it here and not `New.Endgame`.
#[test]
fn a_citation_the_root_has_not_built_stays_an_axiom() {
    let scratch = Scratch::new("unbuilt-citation");
    let root = scratch.join("root");
    std::fs::create_dir_all(root.join(".lake/build/lib/lean/Trusted")).expect("a build directory");
    std::fs::write(root.join(".lake/build/lib/lean/Trusted/Seq.olean"), b"")
        .expect("a built module");
    let file = scratch.write(
        "std/trusted/cited.ledger",
        concat!(
            "predicate Short\n",
            "\n",
            "lemma Read_in_the_root:\n",
            "  prove: Short\n",
            "  source: lean:Trusted.Seq.Perm_refl\n",
            "\n",
            "lemma Absent_from_the_root:\n",
            "  prove: Short\n",
            "  source: lean:New.Endgame.short_forms\n",
        ),
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: Some(&root),
        audit: false,
        core: false,
        run: false,
    })
    .expect("the citations emit");
    let text = read(&out.join("cited.lean"));
    assert!(text.contains("import Trusted.Seq"), "{text}");
    assert!(!text.contains("import New.Endgame"), "{text}");
    assert!(
        text.contains("theorem Read_in_the_root: Short := by\n  exact Trusted.Seq.Perm_refl"),
        "{text}"
    );
    assert!(text.contains("axiom Absent_from_the_root: Short"), "{text}");
    assert!(!text.contains("New.Endgame.short_forms"), "{text}");
}

/// A clause naming another system names no Lean term, so its statement stays an attributed axiom:
/// a `paper:` attribution is a claim this tree neither proves nor reads a Lean proof of.
#[test]
fn an_import_of_another_system_stays_an_axiom() {
    let scratch = Scratch::new("imported-axiom");
    let file = scratch.write(
        "std/trusted/attributed.ledger",
        concat!(
            "predicate Short\n",
            "\n",
            "lemma Main_inequality:\n",
            "  prove: Short\n",
            "  source: paper:Rubinstein2026.9\n",
        ),
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
    .expect("the attributed import emits");
    let text = read(&out.join("attributed.lean"));
    assert!(text.contains("axiom Main_inequality: Short"), "{text}");
    assert!(!text.contains("Rubinstein2026"), "{text}");
}

/// A `from:` clause the run cannot resolve is refused before any file is written: another system,
/// an identifier with no module, and a module that root has not built.
#[test]
fn a_from_clause_is_refused_when_it_resolves_nothing() {
    let scratch = Scratch::new("from-refusals");
    let root = scratch.join("empty-root");
    std::fs::create_dir_all(root.join(".lake/build/lib/lean")).expect("a build directory");
    for (stem, clause, with_root, reason) in [
        (
            "system",
            "from: mathlib:New.Endgame.Short",
            false,
            "names another system",
        ),
        ("no-module", "from: lean:Short", false, "names no module"),
        (
            "unbuilt",
            "from: lean:New.Endgame.Short",
            true,
            "has not built it",
        ),
    ] {
        let file = scratch.write(
            &format!("std/trusted/{stem}.ledger"),
            &format!("predicate Short : Complex {clause}\n"),
        );
        let out = scratch.join(&format!("lean-{stem}"));
        let failure = run(&Request {
            roots: std::slice::from_ref(&file),
            out: Some(&out),
            lean_root: with_root.then_some(root.as_path()),
            audit: false,
            core: false,
            run: false,
        })
        .expect_err("the clause resolves nothing");
        let Failure::Refused(refusals) = &failure else {
            panic!("{stem}: a refusal, not {}", failure.message());
        };
        assert!(
            refusals
                .iter()
                .any(|refusal| refusal.reason.contains(reason) && refusal.site.unit == "Short"),
            "{stem} must say `{reason}`: {refusals:?}"
        );
    }
}

/// A carrier's `from:` clause is resolved by the same mechanism as a symbol's: a root that has not
/// built the module is refused, and the refusal names the declaration.
#[test]
fn an_opaque_from_clause_is_refused_when_the_root_has_not_built_it() {
    let scratch = Scratch::new("opaque-from");
    let root = scratch.join("root");
    std::fs::create_dir_all(root.join(".lake/build/lib/lean")).expect("a build directory");
    let file = scratch.write(
        "std/trusted/opaque.ledger",
        "opaque Group : Type from: lean:Algebra.Group\n",
    );
    let out = scratch.join("lean");
    let failure = run(&Request {
        roots: std::slice::from_ref(&file),
        out: Some(&out),
        lean_root: Some(&root),
        audit: false,
        core: false,
        run: false,
    })
    .expect_err("the clause resolves nothing");
    let Failure::Refused(refusals) = &failure else {
        panic!("a refusal, not {}", failure.message());
    };
    assert!(
        refusals
            .iter()
            .any(|refusal| refusal.reason.contains("has not built it")
                && refusal.site.unit == "Group"),
        "{refusals:?}"
    );
}

#[test]
fn a_sort_the_callee_left_free_is_one_instantiation_per_citation() {
    let scratch = Scratch::new("free-parameter");
    let file = scratch.write(
        "free.ledger",
        concat!(
            "lemma Transitive(a, b, c):\n",
            "  given 1: a = b\n",
            "  given 2: b = c\n",
            "  prove: a = c\n",
            "  proof:\n",
            "    3. a = c by eq_subst(2, 1)\n",
            "\n",
            "lemma Numbers(a : Int, b : Int, c : Int):\n",
            "  given 1: a = b\n",
            "  given 2: b = c\n",
            "  prove: a = c\n",
            "  proof:\n",
            "    3. a = c by Transitive(a = a, b = b, c = c, 1, 2)\n",
            "\n",
            "lemma Sets(A : Set (Set Int), C : Set (Set Int)):\n",
            "  given 1: A = {}\n",
            "  given 2: {} = C\n",
            "  prove: A = C\n",
            "  proof:\n",
            "    3. A = C by Transitive(a = nth([A], 0), b = {}, c = C, 1, 2)\n",
        ),
    );
    let out = scratch.join("lean");
    // `Transitive` declares no sort, so each citation is its own instantiation: the set one reads a
    // sort the integer one did not, and a file that cites at two sorts emits both.
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("free.lean"));
    for theorem in ["theorem Numbers", "theorem Sets"] {
        assert!(text.contains(theorem), "{theorem} is missing: {text}");
    }
}

#[test]
fn a_nth_at_an_open_element_sort_declares_the_type_it_asks_inhabited_of() {
    let scratch = Scratch::new("nth-open-sort");
    let file = scratch.write(
        "open.ledger",
        concat!(
            "lemma Reads(xs, k : Int):\n",
            "  prove: nth(xs, k) = nth(xs, k)\n",
            "  proof:\n",
            "    1. nth(xs, k) = nth(xs, k) by eq_refl\n",
        ),
    );
    let out = scratch.join("lean");
    emit(&[file], &out).expect("the file emits");
    let text = read(&out.join("open.lean"));
    let declaration = text
        .lines()
        .find(|line| line.starts_with("theorem Reads"))
        .expect("the theorem");
    // `nth` asks `Inhabited` of the element sort, and a sort the statement leaves open is a type
    // parameter: an `Inhabited` of a type the declaration does not bind is an unbound name.
    for asked in declaration.split("[Inhabited ").skip(1) {
        let name = asked.split(']').next().expect("an instance's type");
        assert!(
            declaration.contains(&format!("{{{name} : Type}}")),
            "{name} is asked to be inhabited and never bound: {declaration}"
        );
    }
}
