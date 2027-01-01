//! The Lean tree `--emit-lean` writes: one file per module, at the module's path, in the order the
//! replay checks a file's declarations, because Lean has no forward reference.

mod arith;
mod blocks;
mod connectives;
mod equality;
mod quantifiers;
mod relation;
mod sets;
mod structure;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use ast::{Decl, NONPOSITIVE, Name, Predicate, SUCCESSOR, SortName, Symbol};
use kernel::check;
use kernel::env::{Env, Quiet, Recorded, bind_params};
use kernel::quotient::{CANON_HOLE, CanonInfo, QuotientInfo};
use kernel::schedule;
use kernel::sort::{Scope, Sort, Sorts};
use kernel::{Refusal, Site};

use crate::translate::{self, Collected, Ctx};
use crate::{Failure, Report, Request};

use structure::Signatures;

/// The prelude every emitted file imports: the pin holds `Any`, `Ledger.length`, `Ledger.seq_nth` and
/// the two formers `gfold` and `powSeq`, and the filter and the range facts below follow with the reading
/// the rules state. A copy of `Any` per file would be a second type.
const PRELUDE: &str = "\
/-
  The prelude every emitted file imports. The definitions stand in the pin's module `Ledger`, so a
  `from:` clause and this import name one constant, and every fact below is a statement about them.
-/
import Mathlib
import Ledger

namespace Ledger

/-- The fold of an empty sequence is its identity. -/
@[simp] theorem gfold_nil (A : Set (Set Int)) (O : Set (List (Set Int))) (e : Set Int) :
    gfold A O e [] = e := by
  simp [gfold]

/-- The entries of a list its predicate accepts, in the order the list reads them. The decidability is
the classical one and no argument of the definition, so two applications at one predicate are one
term whatever form the predicate is written in: a statement that carries a `filter` unifies with the
same statement at another reading of the predicate. -/
noncomputable def filter (xs : List α) (p : α → Prop) : List α :=
  letI : DecidablePred p := Classical.decPred p
  xs.filter (fun x => decide (p x))

/-- A range bound is non-negative. -/
theorem range_nonneg {n j : Int} (h : j ∈ Range n) : 0 ≤ j := by
  simp only [Range, Set.mem_ofPred_eq, Set.mem_univ, true_and] at h
  omega

/-- A range bound is below its bound. -/
theorem range_lt {n j : Int} (h : j ∈ Range n) : (j : Int) < n := by
  simp only [Range, Set.mem_ofPred_eq, Set.mem_univ, true_and] at h
  exact h.2

/-- An index in a range is below the list's length. -/
theorem lt_length_of_range {α : Type} (xs : List α) {k : Int} (h : k ∈ Range (length xs)) :
    k.toNat < xs.length := by
  have hnonneg := range_nonneg h
  have hlt := range_lt h
  rw [length_eq, Int.ofNat_eq_natCast] at hlt
  have hk : (k.toNat : Int) = k := Int.toNat_of_nonneg hnonneg
  rw [← hk] at hlt
  exact_mod_cast hlt

/-- A `Nat` index below the length is a range index. -/
theorem ofNat_mem_range {α : Type} (xs : List α) {k : Nat} (h : k < xs.length) :
    (Int.ofNat k) ∈ Range (length xs) := by
  simp only [Range, Set.mem_ofPred_eq, Set.mem_univ, true_and, Int.ofNat_eq_natCast]
  constructor
  · omega
  · rw [length_eq, Int.ofNat_eq_natCast]
    exact_mod_cast h

/-- `seq_nth` at a `Nat` index inside the list is the list's element there. -/
theorem nth_ofNat_eq_get {α : Type} (xs : List α) (k : Nat) (d : α) (h : k < xs.length) :
    seq_nth xs (Int.ofNat k) d = xs.get ⟨k, h⟩ := by
  induction xs generalizing k d with
  | nil => simp at h
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hne : ¬ (0 : ℤ) = Int.ofNat (k + 1) := by
        rw [Int.ofNat_eq_natCast]
        exact_mod_cast Nat.succ_ne_zero k
      have hsub : Int.ofNat (k + 1) - (1 : ℤ) = Int.ofNat k := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
        push_cast
        ring
      simp only [seq_nth, hne, ite_false, hsub]
      rw [ih k d (by simpa using h)]
      rfl

/-- `seq_nth` at an index in the range is the list's element there. -/
theorem nth_eq_get {α : Type} (xs : List α) (d : α) {k : Int}
    (h : k ∈ Range (length xs)) : seq_nth xs k d = xs.get ⟨k.toNat, lt_length_of_range xs h⟩ := by
  conv_lhs => rw [← Int.toNat_of_nonneg (range_nonneg h)]
  exact nth_ofNat_eq_get xs k.toNat d (lt_length_of_range xs h)

/-- An index in the range reads an element of the list. -/
theorem nth_mem {α : Type} (d : α) {xs : List α} {k : Int}
    (h : k ∈ Range (length xs)) : seq_nth xs k d ∈ xs := by
  rw [nth_eq_get xs d h]
  exact List.get_mem xs ⟨k.toNat, lt_length_of_range xs h⟩

/-- A non-negative index is the `Nat` it came from, in the `Int.ofNat` form every emitted statement
writes. -/
theorem ofNat_toNat {j : Int} (h : 0 ≤ j) : Int.ofNat j.toNat = j := by
  rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg h]

/-- The first length plus an index is the `Nat` sum apart from the index's own `toNat`: a read at
`length xs + j` is a read at the appended `Nat` index `j.toNat + xs.length`. -/
theorem length_add_ofNat {α : Type} (xs : List α) {j : Int} (h : 0 ≤ j) :
    length xs + j = Int.ofNat (j.toNat + xs.length) := by
  have hlen : length xs = Int.ofNat xs.length := length_eq
  have hcast : Int.ofNat j.toNat = j := ofNat_toNat h
  have hsum : Int.ofNat (j.toNat + xs.length) = Int.ofNat j.toNat + Int.ofNat xs.length :=
    Int.natCast_add _ _
  rw [hlen, hsum, hcast]
  ring

/-- The non-negative count `0 < k ∨ 0 = k`: the premise every successor, length and product law
carries, applied rather than searched for, so a step citing another premise fails to elaborate. -/
theorem nonneg_of_guard {k : Int} (h : (0 : ℤ) < k ∨ (0 : ℤ) = k) : 0 ≤ k := by
  omega

/-- A count no positive integer is reads as zero: the premise `repeat_nonpos` carries. -/
theorem toNat_eq_zero_of_not_pos {k : Int} (h : ¬ (0 : ℤ) < k) : k.toNat = 0 := by
  omega

/-- A count at most zero repeats nothing. -/
@[simp] theorem replicate_eq_nil_of_not_pos {α : Type} {k : Int} (a : α)
    (h : ¬ (0 : ℤ) < k) : List.replicate k.toNat a = [] := by
  rw [toNat_eq_zero_of_not_pos h]
  rfl

/-- One more copy conses the entry onto the count before it. -/
@[simp] theorem replicate_succ_of_nonneg {α : Type} {k : Int} (a : α)
    (h : (0 : ℤ) < k ∨ (0 : ℤ) = k) :
    List.replicate (k + 1).toNat a = a :: List.replicate k.toNat a := by
  have hk : 0 ≤ k := nonneg_of_guard h
  have hcast : (k + (1 : ℤ)).toNat = k.toNat + 1 := by omega
  rw [hcast, List.replicate_succ]

/-
  The sequence's four laws. The ledger's `nil` and `cons` are Lean's `List`'s, so the laws a
  declaration's sort is decided by are `List`'s own: the recursor, the injectivity, the apartness and
  the cases. They stand here rather than in a module's `Datatype` block, because the sort Lean
  declares is the one the ledger's declaration writes: a module that emitted them would emit a second
  `inductive List` and a second statement of the same four facts.
-/
/-- `cons` is injective: the two halves of a spine read back out of it, which is `List.cons.injEq`. -/
theorem seq_cons_injective {α : Type} (f0 : α) (f1 : List α) (g0 : α) (g1 : List α)
    (h : f0 :: f1 = g0 :: g1) : f0 = g0 ∧ f1 = g1 := by
  exact (List.cons.injEq f0 f1 g0 g1).mp h

/-- `nil` is apart from `cons`: no spine is the empty sequence. -/
theorem seq_nil_cons_apart {α : Type} (g0 : α) (g1 : List α) (h : ([] : List α) = g0 :: g1) :
    False := by
  cases h

/-- Every sequence is `nil` or a `cons` of a head and a tail. -/
theorem seq_cases {α : Type} (u : List α) :
    u = [] ∨ ∃ (f0 : α) (f1 : List α), u = f0 :: f1 := by
  cases u with
    | nil => exact Or.inl rfl
    | cons f0 f1 => exact Or.inr ⟨f0, f1, rfl⟩

/-- The sequence's principle is `List.rec`: one given per clause, the recursive field's motive
    assumed. -/
theorem seq_principle {α : Type} {P : List α → Prop} (h_nil : P [])
    (h_cons : ∀ (x0 : α) (x1 : List α), P x1 → P (x0 :: x1)) : ∀ u, P u := by
  exact List.rec h_nil (fun x0 x1 ih1 => h_cons x0 x1 ih1)

/-- A member of a list is read at an index in its range. -/
theorem exists_nth_of_mem {α : Type} (d : α) {xs : List α} {t : α} (h : t ∈ xs) :
    ∃ k, k ∈ Range (length xs) ∧ seq_nth xs k d = t := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  refine ⟨Int.ofNat i, ofNat_mem_range xs hi, ?_⟩
  rw [nth_ofNat_eq_get xs i d hi]
  exact hget

/-- An entry sits at an index of a filtered list exactly where the list reads it at an index and its
predicate accepts it. -/
theorem filter_iff {α : Type} (d : α) {xs : List α} {p : α → Prop} {t : α} :
    (∃ k, k ∈ Range (length (filter xs p)) ∧ seq_nth (filter xs p) k d = t) ↔
      (∃ j, j ∈ Range (length xs) ∧ seq_nth xs j d = t ∧ p t) := by
  classical
  constructor
  · rintro ⟨k, hk, hread⟩
    have hmem : t ∈ filter xs p := hread ▸ nth_mem d hk
    obtain ⟨hmem', hdec⟩ := List.mem_filter.mp hmem
    obtain ⟨j, hj, hreadj⟩ := exists_nth_of_mem d hmem'
    exact ⟨j, hj, hreadj, of_decide_eq_true hdec⟩
  · rintro ⟨j, hj, hread, hp⟩
    have hmemxs : t ∈ xs := hread ▸ nth_mem d hj
    have hmem : t ∈ filter xs p := List.mem_filter.mpr ⟨hmemxs, decide_eq_true hp⟩
    exact exists_nth_of_mem d hmem

/-- A list that reads no entry twice reads no entry of its filter twice. -/
theorem distinct_filter {α : Type} (d : α) {xs : List α} {p : α → Prop}
    (h : ∀ k, k ∈ Range (length xs) → ∀ j, j ∈ Range (length xs) → seq_nth xs k d = seq_nth xs j d → k = j) :
    ∀ k, k ∈ Range (length (filter xs p)) → ∀ j, j ∈ Range (length (filter xs p)) →
      seq_nth (filter xs p) k d = seq_nth (filter xs p) j d → k = j := by
  classical
  have hnd : xs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : (Int.ofNat (i : Nat)) ∈ Range (length xs) := ofNat_mem_range xs i.2
    have hj : (Int.ofNat (j : Nat)) ∈ Range (length xs) := ofNat_mem_range xs j.2
    have hread : seq_nth xs (Int.ofNat (i : Nat)) d = seq_nth xs (Int.ofNat (j : Nat)) d := by
      rw [nth_ofNat_eq_get xs i.1 d i.2, nth_ofNat_eq_get xs j.1 d j.2]
      exact hij
    exact Fin.ext (Int.ofNat.inj (h _ hi _ hj hread))
  have hndf : (filter xs p).Nodup := List.Sublist.nodup List.filter_sublist hnd
  intro k hk j hj heq
  have hkt : k.toNat < (filter xs p).length := lt_length_of_range (filter xs p) hk
  have hjt : j.toNat < (filter xs p).length := lt_length_of_range (filter xs p) hj
  have hget : (filter xs p).get ⟨k.toNat, hkt⟩ = (filter xs p).get ⟨j.toNat, hjt⟩ := by
    rw [← nth_eq_get (filter xs p) d hk, ← nth_eq_get (filter xs p) d hj]
    exact heq
  have hinj : k.toNat = j.toNat := (hndf.getElem_inj_iff (hi := hkt) (hj := hjt)).mp hget
  rw [← Int.toNat_of_nonneg (range_nonneg hk), ← Int.toNat_of_nonneg (range_nonneg hj), hinj]

/-- A relation whose every non-empty subset has a least element is well-founded: the first-order
    minimal-element form a ledger well-foundedness lemma states is Lean's `WellFounded`.
-/
theorem wellFounded_of_minimal {α : Type} {R : α → α → Prop}
    (h : ∀ A : Set α, A ∈ (𝒫 (Set.univ : Set α)) →
      (∃ x, x ∈ (Set.univ : Set α) ∧ x ∈ A) →
      ∃ m, m ∈ (Set.univ : Set α) ∧ m ∈ A ∧
        ∀ y, y ∈ (Set.univ : Set α) → y ∈ A → ¬ R y m) :
    WellFounded R := by
  apply WellFounded.intro
  intro a
  by_contra hna
  have hne : ∃ x, x ∈ (Set.univ : Set α) ∧ x ∈ {x | ¬ Acc R x} :=
    ⟨a, by simp, hna⟩
  obtain ⟨m, _, hm, hmin⟩ := h {x | ¬ Acc R x} (by simp) hne
  have hcontra : Acc R m := Acc.intro m (fun y hy => by
    by_contra hny
    exact hmin y (by simp) hny hy)
  exact hm hcontra

/-- The same principle when the set formers are definitions, whose constant is the comprehension
    body rather than `𝒫`. -/
theorem wellFounded_of_minimal_set {α : Type} {R : α → α → Prop}
    (h : ∀ A : Set α,
      A ∈ {S ∈ (Set.univ : Set (Set α)) | ∀ x, x ∈ S → (x ∈ (Set.univ : Set α))} →
      (∃ x, x ∈ (Set.univ : Set α) ∧ x ∈ A) →
      ∃ m, m ∈ (Set.univ : Set α) ∧ m ∈ A ∧
        ∀ y, y ∈ (Set.univ : Set α) → y ∈ A → ¬ R y m) :
    WellFounded R := by
  apply WellFounded.intro
  intro a
  by_contra hna
  have hne : ∃ x, x ∈ (Set.univ : Set α) ∧ x ∈ {x | ¬ Acc R x} :=
    ⟨a, by simp, hna⟩
  obtain ⟨m, _, hm, hmin⟩ := h {x | ¬ Acc R x} (by simp) hne
  have hcontra : Acc R m := Acc.intro m (fun y hy => by
    by_contra hny
    exact hmin y (by simp) hny hy)
  exact hm hcontra

/-! ## The measure a definition of a declared sort states

The decrease a `decreasing Size(t)` line states is proved by the kernel over the `ℤ` positions
`Size`'s equations leave. Lean's termination needs a `Nat` measure, and `ℤ` has no well-founded
order of its own: what makes the two agree is that every value of a size definition is
nonnegative, which is the `<Size>_nonneg` theorem the emitter writes beside the definition's
equations. `ledger_sizes` states that fact for every size its goal reads, and hands the goal to
`omega`. -/

open Lean Meta in
/-- Every subterm of a term, so a tactic can look for the ones a lemma applies at. -/
private partial def ledger_subterms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := acc.push e
  match e with
  | .app f a => ledger_subterms f (ledger_subterms a acc)
  | .lam _ t b _ => ledger_subterms t (ledger_subterms b acc)
  | .forallE _ t b _ => ledger_subterms t (ledger_subterms b acc)
  | .mdata _ b => ledger_subterms b acc
  | .letE _ t v b _ => ledger_subterms t (ledger_subterms v (ledger_subterms b acc))
  | _ => acc

open Lean Elab Tactic Meta in
/-- `ledger_sizes Size_nonneg` closes a decrease obligation measured by a definition of a declared
    sort: it states the nonnegativity of every size its goal mentions, so that `omega` reads each
    `(Size t).toNat` as `Size t`, and closes the arithmetic. -/
elab \"ledger_sizes\" nn:ident : tactic => do
  let nnName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo nn
  let goal ← getMainGoal
  let stated ← goal.withContext do
    let target ← goal.getType
    let mut goal := goal
    for arg in ledger_subterms target do
      if let some proof ← try? (Meta.mkAppM nnName #[arg]) then
        let proposition ← Meta.inferType proof
        let name ← Lean.mkFreshUserName `size_nonneg
        goal ← goal.assert name proposition proof
    pure goal
  setGoals [stated]
  evalTactic (← `(tactic| omega))

end Ledger
";

/// The module name of the emitted prelude. It is `Prelude` and not `Ledger.Prelude`: Lean resolves an
/// import that is a prefix of the importing module's own name against the tree's root alone, so a
/// prelude under `Ledger/` could not reach the pin's module `Ledger`.
const PRELUDE_MODULE: &str = "Prelude";

/// The scope a conditional's `if` needs: its condition is a proposition, and the classical
/// `Decidable` instance for one is scoped.
const CLASSICAL: &str = "\nopen scoped Classical\n\n";

/// Where a `from:` clause resolves: the Lean module the identifier names, and the constant there.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Resolution {
    module: String,
    constant: String,
}

impl Resolution {
    /// Resolve a `from:` clause: `lean`, a module and a constant. A root, when given, must have
    /// built that module's `.olean`; an emit-only run writes the `abbrev` and leaves the artefact
    /// to the Lean run.
    fn read(source: &ast::Source, root: Option<&Path>) -> Result<Resolution, String> {
        if source.system != "lean" {
            return Err(format!(
                "`from: {source}` names another system, and only `lean` is resolved"
            ));
        }
        let Some((module, constant)) = placed(&source.identifier) else {
            return Err(format!(
                "`from: {source}` names no module, so no artefact resolves it"
            ));
        };
        if let Some(root) = root
            && !olean(root, module).is_file()
        {
            return Err(format!(
                "`from: {source}` names module {module}, and {} has not built it",
                artefacts(root).display()
            ));
        }
        Ok(Resolution {
            module: module.to_owned(),
            constant: constant.to_owned(),
        })
    }
}

/// A Lean identifier as the module that declares it and the constant read there: `A.B.c` is `A.B`
/// and `A.B.c`, the one reading a `from:` clause and a `source: lean:` clause both make of the field
/// they spell.
fn placed(identifier: &str) -> Option<(&str, &str)> {
    let (module, constant) = identifier.rsplit_once('.')?;
    (!module.is_empty() && !constant.is_empty()).then_some((module, identifier))
}

/// The build directory a root's Lean modules stand in, under the package's own root.
fn artefacts(root: &Path) -> PathBuf {
    root.join(crate::lean::ARTEFACTS)
}

/// The `.olean` a module is read from: the artefact the root that builds it writes, and the one path
/// a `from:` clause and a `source: lean:` clause resolve through.
fn olean(root: &Path, module: &str) -> PathBuf {
    artefacts(root)
        .join(module.replace('.', "/"))
        .with_extension("olean")
}

/// The `from:` clauses a file's declarations carry, resolved, by name.
type Backings = BTreeMap<Name, Resolution>;

/// Resolve every `from:` clause a file writes before any of it is emitted, so a backed name is an
/// abbreviation of a constant Lean can read, or a refusal that names the declaration.
fn backings(read: &Read, root: Option<&Path>) -> Result<Backings, Failure> {
    let mut found = BTreeMap::new();
    for declaration in &read.declarations {
        // A datatype's `from:` names the inductive this emission writes, so it is read before the block.
        if let Decl::Data(data) = declaration
            && data.from.is_some()
            && let Err(reason) = datatype_text(data)
        {
            return Err(Failure::Refused(vec![refusal(&data.name, &reason)]));
        }
        let (name, source) = match declaration {
            Decl::Symbol(symbol) => (&symbol.name, &symbol.from),
            Decl::Predicate(predicate) => (&predicate.name, &predicate.from),
            Decl::Opaque(opaque) => (&opaque.name, &opaque.from),
            _ => continue,
        };
        let Some(source) = source else {
            continue;
        };
        match Resolution::read(source, root) {
            Ok(resolution) => {
                found.insert(name.clone(), resolution);
            }
            Err(reason) => return Err(Failure::Refused(vec![refusal(name, &reason)])),
        }
    }
    Ok(found)
}

/// A `source: lean:` clause the Lean tree holds: the module its declaration is read from, and the
/// identifier the emitted `exact` spells.
pub(super) struct Citation {
    module: Option<String>,
    pub(super) constant: String,
}

/// The `source: lean:` clauses a file's lemmas cite, by lemma: a clause whose module the root has not
/// built names no declaration the Lean tree holds, so it cites none and its statement keeps the axiom
/// another system's attribution writes; with no root, the identifier is read as it stands.
fn citations(read: &Read, root: Option<&Path>) -> BTreeMap<Name, Citation> {
    let mut found = BTreeMap::new();
    for declaration in &read.declarations {
        let Decl::Lemma(lemma) = declaration else {
            continue;
        };
        let Some(source) = lemma.body.source() else {
            continue;
        };
        if source.system != "lean" {
            continue;
        }
        let module = placed(&source.identifier).map(|(module, _)| module);
        if let (Some(module), Some(root)) = (module, root)
            && !olean(root, module).is_file()
        {
            continue;
        }
        found.insert(
            lemma.name.clone(),
            Citation {
                module: module.map(ToOwned::to_owned),
                constant: source.identifier.clone(),
            },
        );
    }
    found
}

/// What a file reads from Lean: the constants its `from:` clauses abbreviate, and the declarations
/// its `source: lean:` clauses cite.
struct References {
    backings: Backings,
    citations: BTreeMap<Name, Citation>,
}

impl References {
    fn read(read: &Read, root: Option<&Path>) -> Result<References, Failure> {
        Ok(References {
            backings: backings(read, root)?,
            citations: citations(read, root),
        })
    }
}

/// One file of a read tree: where it is, what it says, and the source lines its declarations open
/// at, so a Lean message names the `.ledger` line and step rather than the emitted position.
struct Read {
    path: PathBuf,
    declarations: Vec<Decl>,
    lines: SourceLines,
}

/// A crate root and every file its `mod` lines reach.
struct Rooted {
    layout: modules::Layout,
    root: String,
    files: BTreeMap<String, Read>,
}

/// One declaration a file's `use` line names, and the Lean name it is read by there.
struct Used<'a> {
    short: String,
    qualified: String,
    declaration: &'a Decl,
    module: modules::Module,
}

impl Rooted {
    /// Resolve every qualified sort name the tree writes, each file against the modules this tree lays
    /// out: a sort whose name is also a keyword (`Seq`) is written `data::seq::Seq` where it is used,
    /// and the kernel and the emission both read the name the declaration took.
    fn qualify(&mut self) -> Result<(), Failure> {
        let mut by_file: BTreeMap<String, modules::Module> = BTreeMap::new();
        for (module, path) in self.layout.modules() {
            by_file.insert(path.to_owned(), module.clone());
        }
        let mut files = Vec::new();
        for (path, read) in self.files.iter_mut() {
            if let Some(module) = by_file.get(path) {
                files.push((module.clone(), &mut read.declarations));
            }
        }
        parse::qualify::resolve(&mut files, &self.layout)
            .map_err(|reason| Failure::Refused(vec![refusal(&self.root, &reason)]))
    }

    /// The Lean module a module is named by.
    fn lean(&self, module: &modules::Module) -> String {
        let path = self
            .layout
            .file_of(module)
            .and_then(|file| self.files.get(file))
            .map(|read| &read.path);
        lean_name(module, &self.root, path)
    }

    /// The declarations a file's `use` lines name, with the Lean name each is read by: the target
    /// module's namespace qualifies it, because the file that declares it wraps its declarations in
    /// that namespace.
    fn used(&self, path: &str) -> Result<Vec<Used<'_>>, Failure> {
        let mut used = Vec::new();
        for (short, resolved) in self.layout.imports(path) {
            let file = self.layout.file_of(&resolved.module).ok_or_else(|| {
                Failure::Refused(vec![refusal(
                    short,
                    &format!(
                        "{} names no file, so `use` reaches no declaration",
                        resolved.module
                    ),
                )])
            })?;
            let read = self.files.get(file).ok_or_else(|| {
                Failure::Refused(vec![refusal(
                    short,
                    &format!("{} names a file the walk did not read", resolved.module),
                )])
            })?;
            let declaration = read
                .declarations
                .iter()
                .find(|declaration| declaration.name() == Some(resolved.symbol.as_str()))
                .ok_or_else(|| {
                    Failure::Refused(vec![refusal(
                        short,
                        &format!(
                            "`use` names {short}, and {} declares no such name",
                            resolved.module
                        ),
                    )])
                })?;
            used.push(Used {
                short: short.clone(),
                qualified: format!("{}.{}", self.lean(&resolved.module), resolved.symbol),
                declaration,
                module: resolved.module.clone(),
            });
        }
        Ok(used)
    }

    /// Whether a module writes a file: one that declares nothing exports nothing.
    fn emits(&self, module: &modules::Module) -> bool {
        self.layout
            .file_of(module)
            .and_then(|file| self.files.get(file))
            .is_some_and(|read| !read.declarations.is_empty())
    }

    /// Whether the declaration a `use` names is written as a Lean name in the citing file. A `def`
    /// is a macro the kernel unfolds, so the citing statement spells none of its module's names: no
    /// import, and no edge in the import graph, where two `def`s would otherwise be a cycle.
    fn written(&self, resolved: &modules::Resolved) -> bool {
        let Some(read) = self
            .layout
            .file_of(&resolved.module)
            .and_then(|file| self.files.get(file))
        else {
            return true;
        };
        !read
            .declarations
            .iter()
            .any(|declaration| matches!(declaration, Decl::Def(def) if def.name == resolved.symbol))
    }

    /// Every module, a module a file `use`s before the file that uses it, so the citing file reads
    /// the signature the declaring module wrote. A `use` cycle has no such order.
    fn order(&self) -> Result<Vec<modules::Module>, Failure> {
        let mut state: BTreeMap<modules::Module, u8> = BTreeMap::new();
        let mut order = Vec::new();
        for (module, _) in self.layout.modules() {
            self.visit(module, &mut state, &mut order)?;
        }
        Ok(order)
    }

    fn visit(
        &self,
        module: &modules::Module,
        state: &mut BTreeMap<modules::Module, u8>,
        order: &mut Vec<modules::Module>,
    ) -> Result<(), Failure> {
        match state.get(module).copied() {
            Some(1) => {
                return Err(Failure::Refused(vec![refusal(
                    &self.lean(module),
                    "the `use` lines reach this module again, so no file is written before the one \
                     that cites it",
                )]));
            }
            Some(_) => return Ok(()),
            None => {}
        }
        state.insert(module.clone(), 1);
        let path = self
            .layout
            .file_of(module)
            .expect("a module of the layout names a file");
        for (_short, resolved) in self.layout.imports(path) {
            if &resolved.module != module && self.written(resolved) {
                self.visit(&resolved.module, state, order)?;
            }
        }
        state.insert(module.clone(), 2);
        order.push(module.clone());
        Ok(())
    }
}

/// Where each declaration and each numbered step starts in a `.ledger` file.
#[derive(Default)]
pub(super) struct SourceLines {
    headers: BTreeMap<Name, usize>,
    steps: BTreeMap<Name, BTreeMap<u32, usize>>,
}

impl SourceLines {
    pub(super) fn header(&self, name: &str) -> Option<usize> {
        self.headers.get(name).copied()
    }

    pub(super) fn step(&self, name: &str, number: u32) -> Option<usize> {
        self.steps
            .get(name)
            .and_then(|steps| steps.get(&number))
            .copied()
    }
}

/// Every declaration the tree at `root` reaches, with the Lean module each is emitted in: the walk
/// `tree` writes from, so a test that reads the declarations reads the files the emission reads, in
/// the order the emission writes them.
pub fn declared(root: &Path) -> Result<Vec<(String, Decl)>, Failure> {
    let rooted = read_tree(root)?;
    let mut all = Vec::new();
    for module in rooted.order()? {
        let lean = rooted.lean(&module);
        let Some(path) = rooted.layout.file_of(&module) else {
            continue;
        };
        let Some(read) = rooted.files.get(path) else {
            continue;
        };
        for declaration in &read.declarations {
            all.push((lean.clone(), declaration.clone()));
        }
    }
    Ok(all)
}

/// Write the Lean tree a certify request names.
pub fn tree(request: &Request, out: &Path) -> Result<Report, Failure> {
    let mut total: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut texts: Vec<(PathBuf, String)> = Vec::new();
    let mut read_roots = Vec::with_capacity(request.roots.len());
    for root in request.roots {
        read_roots.push(read_tree(root)?);
    }
    let mut cited: std::collections::BTreeSet<Name> = std::collections::BTreeSet::new();
    for rooted in &read_roots {
        for file in rooted.files.values() {
            for declaration in &file.declarations {
                let Decl::Function(function) = declaration else {
                    continue;
                };
                let Some(ast::Decreasing::Measure(measure)) = &function.decreasing else {
                    continue;
                };
                for component in &measure.components {
                    let ast::Term::Call(name, args) = component else {
                        continue;
                    };
                    if args.len() == 1 {
                        cited.insert(name.clone());
                    }
                }
            }
        }
    }
    for rooted in &read_roots {
        let mut written: BTreeMap<modules::Module, Signatures> = BTreeMap::new();
        for module in rooted.order()? {
            let path = rooted
                .layout
                .file_of(&module)
                .expect("a module the layout built names a file");
            let lean = rooted.lean(&module);
            let target = out.join(lean.replace('.', "/")).with_extension("lean");
            if let Some(held) = total.insert(target.clone(), lean.clone()) {
                return Err(Failure::Refused(vec![refusal(
                    &held,
                    &format!(
                        "{} names module {lean} a second time, and one emit directory holds one file \
                         of that name",
                        target.display()
                    ),
                )]));
            }
            let read = rooted
                .files
                .get(path)
                .expect("the layout names a file the walk read");
            if !rooted.emits(&module) {
                continue;
            }
            let used = rooted.used(path)?;
            let direct: std::collections::BTreeSet<Name> = used
                .iter()
                .filter_map(|entry| entry.declaration.name().map(str::to_owned))
                .collect();
            // A tree's set formers are in scope for every module, even one that reaches them only
            // through an imported definition.
            let mut extra: Vec<&Decl> = Vec::new();
            let mut held: std::collections::BTreeSet<Name> = std::collections::BTreeSet::new();
            for file in rooted.files.values() {
                if file.path == read.path {
                    continue;
                }
                for declaration in &file.declarations {
                    let Decl::Def(def) = declaration else {
                        continue;
                    };
                    if kernel::env::SET_FORMERS.contains(&def.name.as_str())
                        && !direct.contains(&def.name)
                        && held.insert(def.name.clone())
                    {
                        extra.push(declaration);
                    }
                }
            }
            let imported: Vec<&Signatures> = used
                .iter()
                .filter_map(|entry| written.get(&entry.module))
                .collect();
            let references = References::read(read, request.lean_root)?;
            let imports = imports(rooted, &module, path, read, &references);
            let (text, own) = module_text(
                read,
                &lean,
                &imports,
                &used,
                &extra,
                imported,
                &references,
                &cited,
            )?;
            written.insert(module, own);
            texts.push((target, text));
        }
    }
    let prelude = out
        .join(PRELUDE_MODULE.replace('.', "/"))
        .with_extension("lean");
    write(&prelude, PRELUDE)?;
    let mut modules = vec![prelude];
    for (target, text) in texts {
        write(&target, &text)?;
        modules.push(target);
    }
    modules.sort();
    modules.dedup();
    Ok(Report {
        modules,
        root: out.to_path_buf(),
    })
}

fn write(target: &Path, text: &str) -> Result<(), Failure> {
    if let Some(parent) = target.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", parent.display())))?;
    }
    std::fs::write(target, text)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", target.display())))
}

/// The imports a module's file writes: the prelude, the module of every `mod` it declares, the module
/// every `use` line names as a Lean name, the module of every `from:` clause, and the module of every
/// `source: lean:` clause the root has built, so the file can read every name it spells.
fn imports(
    rooted: &Rooted,
    module: &modules::Module,
    path: &str,
    read: &Read,
    references: &References,
) -> Vec<String> {
    let mut imports = vec![format!("import {PRELUDE_MODULE}")];
    for declaration in &read.declarations {
        let Decl::Module(child) = declaration else {
            continue;
        };
        let child = module.child(child);
        if rooted.emits(&child) {
            imports.push(format!("import {}", rooted.lean(&child)));
        }
    }
    for (_short, resolved) in rooted.layout.imports(path) {
        if rooted.emits(&resolved.module) && rooted.written(resolved) {
            imports.push(format!("import {}", rooted.lean(&resolved.module)));
        }
    }
    for resolution in references.backings.values() {
        imports.push(format!("import {}", resolution.module));
    }
    for declaration in &read.declarations {
        let Decl::Lemma(lemma) = declaration else {
            continue;
        };
        if let Some(module) = references
            .citations
            .get(&lemma.name)
            .and_then(|citation| citation.module.as_deref())
        {
            imports.push(format!("import {module}"));
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    imports.retain(|line| seen.insert(line.clone()));
    imports
}

/// A child module's Lean name: the layout's path with `crate` dropped and `::` written `.`.
fn lean_path(module: &modules::Module) -> String {
    module
        .to_string()
        .trim_start_matches("crate::")
        .replace("::", ".")
}

/// The Lean module name of a module: its path, except that the root is named by its file's stem, or
/// by its directory's name when the file is a directory module.
fn lean_name(module: &modules::Module, root: &str, path: Option<&PathBuf>) -> String {
    if !module.is_root() {
        return lean_path(module);
    }
    let file = path
        .and_then(|path| path.file_name())
        .and_then(|name| name.to_str())
        .unwrap_or(root);
    if file == modules::WIRING {
        return path
            .and_then(|path| path.parent())
            .and_then(|parent| parent.file_name())
            .and_then(|name| name.to_str())
            .unwrap_or(root)
            .to_owned();
    }
    Path::new(file)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or(root)
        .to_owned()
}

/// Read a root file and every file its `mod` lines reach. A root that declares no `mod` is a module
/// of its own and nothing beside it is read, because the files beside a library root belong to
/// another tree.
fn read_tree(root: &Path) -> Result<Rooted, Failure> {
    let root = if root.is_dir() {
        root.join(modules::ROOT)
    } else {
        root.to_path_buf()
    };
    let directory = root
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let read = read_file(&root)?;
    let mut files = BTreeMap::new();
    let mut sources = Vec::new();
    let mut paths = Vec::new();
    if read
        .declarations
        .iter()
        .any(|declaration| matches!(declaration, Decl::Module(_)))
    {
        walk(&directory, &mut paths).map_err(Failure::Unreadable)?;
    } else {
        paths.push(root.clone());
    }
    for path in paths {
        let key = key(&path, &directory);
        let read = read_file(&path)?;
        sources.push(source(&key, &read.declarations));
        files.insert(key, read);
    }
    let root_key = key(&root, &directory);
    let layout = modules::Layout::build(&root_key, sources).map_err(|errors| {
        Failure::Unreadable(
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })?;
    let mut rooted = Rooted {
        layout,
        root: root_key,
        files,
    };
    rooted.qualify()?;
    Ok(rooted)
}

fn key(path: &Path, directory: &Path) -> String {
    path.strip_prefix(directory)
        .unwrap_or(path)
        .to_string_lossy()
        .trim_start_matches('/')
        .to_owned()
}

fn read_file(path: &Path) -> Result<Read, Failure> {
    let text = std::fs::read_to_string(path)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", path.display())))?;
    let declarations = parse::parse_file(&text)
        .map_err(|error| Failure::Unreadable(format!("{}: {}", path.display(), error.message)))?;
    Ok(Read {
        path: path.to_path_buf(),
        declarations,
        lines: scan_lines(&text),
    })
}

/// The declaration and step lines of a `.ledger` file, for the marker each emitted step carries.
fn scan_lines(text: &str) -> SourceLines {
    let mut lines = SourceLines::default();
    let mut lemma: Option<Name> = None;
    for (index, line) in text.lines().enumerate() {
        let number = index + 1;
        let trimmed = line.trim_start();
        let header = |keyword: &str| -> Option<Name> {
            let rest = trimmed.strip_prefix(keyword)?.strip_prefix(' ')?;
            Some(
                rest.chars()
                    .take_while(|character| character.is_alphanumeric() || *character == '_')
                    .collect(),
            )
        };
        if let Some(name) = header("lemma").or_else(|| header("axiom")) {
            lines.headers.insert(name.clone(), number);
            lines.steps.insert(name.clone(), BTreeMap::new());
            lemma = Some(name);
            continue;
        }
        if let Some(name) = header("symbol")
            .or_else(|| header("predicate"))
            .or_else(|| header("opaque"))
        {
            lines.headers.insert(name, number);
            continue;
        }
        let Some(name) = &lemma else {
            continue;
        };
        let Some((digits, _)) = trimmed.split_once('.') else {
            continue;
        };
        if digits.is_empty() || !digits.chars().all(|character| character.is_ascii_digit()) {
            continue;
        }
        let Ok(step) = digits.parse::<u32>() else {
            continue;
        };
        lines
            .steps
            .get_mut(name)
            .expect("a step follows its lemma")
            .insert(step, number);
    }
    lines
}

fn source(path: &str, declarations: &[Decl]) -> modules::Source {
    let mut provides = Vec::new();
    let mut declares = Vec::new();
    let mut uses = Vec::new();
    for declaration in declarations {
        match declaration {
            Decl::Def(def) => provides.push(def.name.clone()),
            Decl::Lemma(lemma) => provides.push(lemma.name.clone()),
            Decl::Symbol(symbol) => provides.push(symbol.name.clone()),
            Decl::Predicate(predicate) => provides.push(predicate.name.clone()),
            Decl::Opaque(opaque) => provides.push(opaque.name.clone()),
            Decl::Carrier(carrier) => provides.push(carrier.name.clone()),
            Decl::Alias(alias) => provides.push(alias.name.clone()),
            Decl::Data(data) => provides.push(data.name.clone()),
            Decl::Function(function) => provides.push(function.name.clone()),
            Decl::Relation(relation) => provides.push(relation.name.clone()),
            Decl::Quotient(quotient) => provides.push(quotient.name.clone()),
            Decl::Module(name) => declares.push(name.clone()),
            Decl::Use(path) => uses.push(modules::Named {
                start: match path.start {
                    ast::Start::Crate => modules::Start::Crate,
                    ast::Start::This => modules::Start::This,
                    ast::Start::Up(times) => modules::Start::Up(times),
                },
                segments: path.segments.clone(),
            }),
        }
    }
    modules::Source {
        path: path.to_owned(),
        provides,
        declares,
        uses,
    }
}

fn walk(directory: &Path, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|error| format!("{}: {error}", directory.display()))?
            .path();
        if path.is_dir() {
            walk(&path, found)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            found.push(path);
        }
    }
    found.sort();
    Ok(())
}

/// Whether any declaration writes a fold term, read from the canonical rendering so no keyword
/// inside another word (`gfold`) is mistaken for one.
fn has_fold(declarations: &[Decl]) -> bool {
    let text = ast::render(declarations);
    let mut rest = text.as_str();
    while let Some(at) = rest.find("fold(") {
        let boundary = rest[..at]
            .chars()
            .next_back()
            .is_none_or(|character| !(character.is_alphanumeric() || character == '_'));
        if boundary {
            return true;
        }
        rest = &rest[at + 5..];
    }
    false
}

/// One module's text and the sorts its own lemmas fixed.
#[allow(clippy::too_many_arguments)]
fn module_text(
    read: &Read,
    lean: &str,
    imports: &[String],
    used: &[Used],
    extra: &[&Decl],
    imported: Vec<&Signatures>,
    references: &References,
    cited: &std::collections::BTreeSet<Name>,
) -> Result<(String, Signatures), Failure> {
    let mut env = Env::default();
    let mut sorts = Sorts::default();
    let declarations: Vec<&Decl> = used.iter().map(|entry| entry.declaration).collect();
    check::import(&mut env, &mut sorts, &declarations)
        .map_err(|reason| Failure::Refused(vec![refusal(&read.path.to_string_lossy(), &reason)]))?;
    for declaration in extra {
        if let Decl::Def(def) = declaration {
            env.define(def, &[]).map_err(|reason| {
                Failure::Refused(vec![refusal(&read.path.to_string_lossy(), &reason)])
            })?;
        }
    }
    env.stable();
    let ordered = schedule::build_with(&read.declarations, &declarations);
    let mut all_containers = env.datatypes().all().clone();
    for data in &ordered.datatypes {
        all_containers.insert(data.name.clone(), data.clone());
    }
    let mut declared_carriers = env.declared_carriers().clone();
    for declaration in &ordered.declarations {
        match declaration {
            Decl::Carrier(carrier) => {
                declared_carriers.insert(carrier.name.clone());
            }
            Decl::Opaque(opaque) => {
                declared_carriers.insert(opaque.name.clone());
            }
            Decl::Quotient(quotient) => {
                declared_carriers.insert(quotient.name.clone());
            }
            _ => {}
        }
    }
    let accepted: Vec<ast::Data> = ordered
        .datatypes
        .iter()
        .filter(|data| {
            data.refusal_with(&all_containers, &declared_carriers)
                .is_ok()
        })
        .cloned()
        .collect();
    for name in &declared_carriers {
        env.reserve_carrier_sort(name);
    }
    env.declare_datatypes(&accepted)
        .map_err(|reason| Failure::Refused(vec![refusal(&read.path.to_string_lossy(), &reason)]))?;
    let gated = kernel::check::gate(&ordered.declarations, &mut env);
    let refused = refusals(&ordered, &gated);

    let mut body = String::new();
    let mut refusals = Vec::new();
    let mut signatures = Signatures::default();
    for held in &imported {
        signatures.absorb(held, &mut sorts, &env);
    }
    let named: BTreeMap<Name, String> = used
        .iter()
        .map(|entry| (entry.short.clone(), entry.qualified.clone()))
        .collect();
    let folds = has_fold(&read.declarations);
    let declared_map = env.datatypes().all().clone();
    let containers_map = container_instantiations(&env);
    sorts.set_containers(containers_map);
    let mut measured: Vec<String> = env
        .measured()
        .iter()
        .map(|name| named.get(name).cloned().unwrap_or_else(|| name.clone()))
        .collect();
    let mut on_integer: Vec<String> = env
        .measured_on_integer()
        .iter()
        .map(|name| named.get(name).cloned().unwrap_or_else(|| name.clone()))
        .collect();
    for declaration in &read.declarations {
        if let Decl::Function(function) = declaration
            && function.decreasing.is_some()
            && !measured.contains(&function.name)
        {
            let integer = function.matched_position().is_some_and(|position| {
                matches!(
                    function.params.get(position),
                    Some(ast::Param::Value {
                        sort: Some(ast::SortName::Int),
                        ..
                    })
                )
            });
            measured.push(function.name.clone());
            if integer {
                on_integer.push(function.name.clone());
            }
        }
    }
    let mut equations: Vec<String> = measured
        .iter()
        .filter(|name| !on_integer.contains(name))
        .cloned()
        .chain(on_integer.iter().flat_map(|name| {
            [NONPOSITIVE, "succ_pos", SUCCESSOR, "zero"]
                .iter()
                .map(move |clause| format!("{name}_eq_{clause}"))
        }))
        .collect();
    let declares_length = read.declarations.iter().any(
        |declaration| matches!(declaration, Decl::Function(function) if function.name == "Length"),
    );
    if env.function("Length").is_some() || declares_length {
        let length = named
            .get("Length")
            .cloned()
            .unwrap_or_else(|| "Length".to_owned());
        if !equations.contains(&length) {
            equations.push(length);
        }
    }
    let file = structure::File {
        path: &read.path,
        lines: &read.lines,
        named: &named,
        citations: &references.citations,
        equations: &equations,
    };
    // A declaration the schedule dropped sits at no sequence position, so its reason is reported here.
    for (position, reason) in refused.iter().enumerate() {
        if let Some(reason) = reason
            && !ordered.sequence.contains(&position)
        {
            refusals.push(refusal(&ordered.names[position], reason));
        }
    }
    let mut handled: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    let data_group_of = |position: usize| -> Option<&Vec<usize>> {
        ordered
            .data_groups
            .iter()
            .find(|group| group.contains(&position))
    };
    let function_group_of = |position: usize| -> Option<&Vec<usize>> {
        ordered
            .function_groups
            .iter()
            .find(|group| group.contains(&position))
    };
    let relation_group_of = |position: usize| -> Option<&Vec<usize>> {
        ordered
            .relation_groups
            .iter()
            .find(|group| group.contains(&position))
    };
    for position in &ordered.sequence {
        if handled.contains(position) {
            continue;
        }
        env.unpresume();
        if let Some(reason) = &refused[*position] {
            refusals.push(refusal(&ordered.names[*position], reason));
            continue;
        }
        // A declaration writes its sort at the head of its block.
        let mut head = String::new();
        if let Decl::Data(data) = &ordered.declarations[*position] {
            if let Some(group) = data_group_of(*position) {
                let datas: Vec<&ast::Data> = group
                    .iter()
                    .filter_map(|member| match &ordered.declarations[*member] {
                        Decl::Data(data) => Some(data),
                        _ => None,
                    })
                    .collect();
                match mutual_datatype_text(
                    &datas,
                    &declared_map,
                    &named,
                    env.declared_carriers(),
                    env.defines("Power_set"),
                    folds,
                ) {
                    Ok(text) => {
                        head.push_str(&text);
                        head.push('\n');
                        for member in group {
                            handled.insert(*member);
                        }
                    }
                    Err(reason) => {
                        for member in group {
                            refusals.push(refusal(&ordered.names[*member], &reason));
                            handled.insert(*member);
                        }
                        continue;
                    }
                }
            } else {
                head.push_str(&header_marker(read, &data.name));
                match datatype_text_in(
                    data,
                    &declared_map,
                    &named,
                    env.declared_carriers(),
                    env.defines("Power_set"),
                    folds,
                ) {
                    Ok(text) => head.push_str(&text),
                    Err(reason) => {
                        refusals.push(refusal(&ordered.names[*position], &reason));
                        continue;
                    }
                }
                head.push('\n');
            }
        }
        if let Decl::Function(_) = &ordered.declarations[*position]
            && let Some(group) = function_group_of(*position)
        {
            let functions: Vec<ast::Function> = group
                .iter()
                .filter_map(|member| match &ordered.declarations[*member] {
                    Decl::Function(function) => Some(function.clone()),
                    _ => None,
                })
                .collect();
            match check::declare_function_group(&mut env, &functions, &mut sorts, &mut Quiet) {
                Ok(normalized) => {
                    match mutual_function_text(&mut env, &mut sorts, &normalized, &named, cited) {
                        Ok(text) => {
                            body.push_str(&head);
                            body.push_str(&text);
                        }
                        Err(reason) => {
                            refusals.push(refusal(&ordered.names[*position], &reason));
                        }
                    }
                    for member in group {
                        handled.insert(*member);
                    }
                    continue;
                }
                Err(reason) => {
                    for member in group {
                        refusals.push(refusal(&ordered.names[*member], &reason));
                        handled.insert(*member);
                    }
                    continue;
                }
            }
        }
        if let Decl::Relation(_) = &ordered.declarations[*position]
            && let Some(group) = relation_group_of(*position)
        {
            let relations: Vec<ast::Relation> = group
                .iter()
                .filter_map(|member| match &ordered.declarations[*member] {
                    Decl::Relation(relation) => Some(relation.clone()),
                    _ => None,
                })
                .collect();
            match relation::mutual_relation_text(
                &mut env,
                &mut sorts,
                &relations,
                &named,
                &mut signatures,
            ) {
                Ok(text) => {
                    body.push_str(&head);
                    body.push_str(&text);
                }
                Err(reason) => refusals.push(refusal(&ordered.names[*position], &reason)),
            }
            for member in group {
                handled.insert(*member);
            }
            continue;
        }
        let emitted = match &ordered.declarations[*position] {
            Decl::Def(def) => {
                kernel::check::define(&mut env, def, &Scope::default(), &mut sorts, &mut Quiet)
                    .map(|()| String::new())
            }
            Decl::Lemma(lemma) => {
                let emitted =
                    structure::lemma_text(&mut env, &mut sorts, lemma, file, &mut signatures);
                if emitted.is_ok() && matches!(lemma.body, ast::LemmaBody::Proof(_)) {
                    env.mark_proved(&lemma.name);
                }
                emitted
            }
            Decl::Symbol(symbol) => symbol_text(
                &env,
                &mut sorts,
                symbol,
                read,
                references.backings.get(&symbol.name),
            ),
            Decl::Predicate(predicate) => predicate_declaration(
                &env,
                &mut sorts,
                predicate,
                read,
                references.backings.get(&predicate.name),
            ),
            Decl::Opaque(opaque) => Ok(declaration_text(
                read,
                &opaque.name,
                "Type",
                references.backings.get(&opaque.name),
            )),
            Decl::Carrier(_) | Decl::Alias(_) => Ok(String::new()),
            Decl::Function(function) => {
                match kernel::check::declare_function(&mut env, function, &mut sorts, &mut Quiet) {
                    Ok(held) => function_text(&mut env, &mut sorts, &held, &named, cited),
                    Err(reason) => Err(reason),
                }
            }
            Decl::Relation(relation) => {
                relation::relation_text(&mut env, &mut sorts, relation, &named, &mut signatures)
            }
            Decl::Quotient(quotient) => {
                quotient_declaration(&mut env, &mut sorts, quotient, &named, &mut signatures)
            }
            Decl::Module(_) | Decl::Use(_) => Ok(String::new()),
            Decl::Data(_) => Ok(String::new()),
        };
        match emitted {
            Ok(text) => {
                body.push_str(&head);
                body.push_str(&text);
            }
            Err(reason) => refusals.push(refusal(&ordered.names[*position], &reason)),
        }
    }
    if !refusals.is_empty() {
        return Err(Failure::Refused(refusals));
    }
    let mut text = String::new();
    for line in imports {
        text.push_str(line);
        text.push('\n');
    }
    text.push_str(CLASSICAL);
    if !body.is_empty() {
        text.push_str(&format!("namespace {lean}\n\n"));
        text.push_str(&body);
        text.push_str(&format!("\nend {lean}\n"));
    }
    let own = signatures.only(read.declarations.iter().filter_map(
        |declaration| match declaration {
            Decl::Lemma(lemma) => Some(lemma.name.as_str()),
            _ => None,
        },
    ));
    Ok((text, own))
}

/// Each declaration's refusal, by the position the schedule gave it: its own, or the gate's.
fn refusals(ordered: &schedule::Order, gated: &[Option<String>]) -> Vec<Option<String>> {
    (0..ordered.declarations.len())
        .map(|position| {
            ordered.refused[position]
                .clone()
                .or_else(|| gated[position].clone())
        })
        .collect()
}

/// A quotient: Lean`s `Quot`/`Setoid` from the checked obligations, the class map, and a
/// representative that is `Quot.out` or, with a canonical form, the canonical choice pinned by
/// the declaration`s two canonical-form laws.
struct QuotientShape<'a> {
    base_type: &'a str,
    relation: &'a str,
    param_binders: &'a [String],
    value_binders: &'a [(String, String, bool)],
    binders: &'a [String],
    typed_base: bool,
}

fn quotient_text(
    quotient: &ast::Quotient,
    info: &QuotientInfo,
    canon: Option<&CanonInfo>,
    predicate: Option<&str>,
    named: &BTreeMap<Name, String>,
    shape: &QuotientShape,
) -> String {
    let base_type = shape.base_type;
    let relation = shape.relation;
    let param_binders = shape.param_binders;
    let value_binders = shape.value_binders;
    let binders = shape.binders;
    let typed_base = shape.typed_base;
    let lemma = |name: &str| named.get(name).cloned().unwrap_or_else(|| name.to_owned());
    let name = &quotient.name;
    let q = &quotient.map;
    let refl = lemma(&quotient.refl.lemma);
    let symm = lemma(&quotient.symm.lemma);
    let trans = lemma(&quotient.trans.lemma);
    let bind_names: Vec<String> = binders
        .iter()
        .map(|held| held.split(':').next().unwrap_or(held).trim().to_owned())
        .collect();
    let implicit = if binders.is_empty() {
        String::new()
    } else {
        format!(" {{{}}}", binders.join("} {"))
    };
    let value_explicit: String = value_binders
        .iter()
        .map(|(held, sort, _)| format!(" ({held} : {sort})"))
        .collect();
    let value_implicit: String = value_binders
        .iter()
        .map(|(held, sort, _)| format!(" {{{held} : {sort}}}"))
        .collect();
    let implicit_all = format!("{implicit}{value_implicit}");
    let explicit = if param_binders.is_empty() && value_binders.is_empty() {
        String::new()
    } else {
        let mut text = String::new();
        for held in param_binders {
            text.push_str(&format!(" ({held} : Type)"));
        }
        for (held, sort, _) in value_binders {
            text.push_str(&format!(" ({held} : {sort})"));
        }
        text
    };
    let value_names: Vec<String> = value_binders
        .iter()
        .map(|(held, _, _)| held.clone())
        .collect();
    let value_prefix = if value_names.is_empty() {
        String::new()
    } else {
        format!(" {}", value_names.join(" "))
    };
    let value_member_args: String = value_binders
        .iter()
        .map(|(held, _, typed)| {
            if *typed {
                format!(" {held}")
            } else {
                format!(" {held} (by simp)")
            }
        })
        .collect();
    let type_application = if param_binders.is_empty() && value_names.is_empty() {
        String::new()
    } else {
        let mut parts: Vec<String> = param_binders.to_vec();
        parts.extend(value_names.iter().cloned());
        format!(" {}", parts.join(" "))
    };
    let setoid_args: Vec<String> = bind_names
        .iter()
        .cloned()
        .chain(value_names.iter().cloned())
        .collect();
    let setoid_r = if setoid_args.is_empty() {
        format!("{name}_setoid.r")
    } else {
        format!("(@{name}_setoid {}).r", setoid_args.join(" "))
    };
    let member = if typed_base { "" } else { " (by simp)" };
    let base_atom = if base_type.contains(' ') {
        format!("({base_type})")
    } else {
        base_type.to_owned()
    };
    let relation_call = format!("{relation}{value_prefix} a b");
    let common = format!(
        "def {name}_setoid{implicit}{value_explicit} : Setoid {base_atom} where\n  \
         r := fun a b => {relation_call}\n  \
         iseqv := {{\n    \
         refl := fun a => {refl}{value_member_args} a{member}\n    \
         symm := fun {{a b}} h => {symm}{value_member_args} a{member} b{member} h\n    \
         trans := fun {{a b c}} h1 h2 => {trans}{value_member_args} a{member} b{member} c{member} (And.intro h1 h2)\n  \
         }}\n\n\
         abbrev {name}{explicit} : Type := Quot {setoid_r}\n\n\
         def {q}{implicit_all} (a : {base_type}) : {name}{type_application} := Quot.mk {setoid_r} a\n\n\
         theorem {law}{implicit_all} (a b : {base_type}) :\n    \
         ({q} a = {q} b → {relation}{value_prefix} a b) ∧ ({relation}{value_prefix} a b → {q} a = {q} b) :=\n  \
         And.intro (fun h => Quotient.exact h) (fun h => Quot.sound h)\n\n",
        law = info.law_name(),
    );
    let rep = info.rep_name();
    let rep_law = info.rep_law_name();
    let canon_name = format!("{name}_canon");
    let predicate_def = match predicate {
        Some(body) => {
            format!(
                "def {canon_name}{implicit_all} ({CANON_HOLE} : {base_type}) : Prop := {body}\n\n"
            )
        }
        None => String::new(),
    };
    let representative = match canon {
        Some(canon) => {
            let exist = lemma(&canon.exists);
            let unique = lemma(&canon.unique);
            let found = format!("{name}_rep_class_canon");
            let rep_canon = info.rep_canon_name();
            let canon_rep = info.canon_rep_name();
            format!(
                "theorem {found}{implicit_all} (c : {name}{type_application}) : ∃ b, {canon_name} b ∧ {q} b = c := by\n  \
                 obtain ⟨b, _, hb, hR⟩ := {exist}{value_member_args} (Quot.out c){member}\n  \
                 exact ⟨b, hb, (Quot.sound (r := {setoid_r}) hR).symm.trans (Quot.out_eq c)⟩\n\n\
                 noncomputable def {rep}{implicit_all} (c : {name}{type_application}) : {base_type} := Classical.choose ({found} c)\n\n\
                 theorem {rep_law}{implicit_all} (c : {name}{type_application}) : {q} ({rep} c) = c :=\n  \
                 (Classical.choose_spec ({found} c)).2\n\n\
                 theorem {rep_canon}{implicit_all} (c : {name}{type_application}) : {canon_name} ({rep} c) :=\n  \
                 (Classical.choose_spec ({found} c)).1\n\n\
                 theorem {canon_rep}{implicit_all} (a : {base_type}) (h : {canon_name} a) : {rep} ({q} a) = a :=\n  \
                 {unique}{value_member_args} ({rep} ({q} a)){member} a{member} (And.intro (And.intro ({rep_canon} ({q} a)) h) (Quotient.exact ({rep_law} ({q} a))))\n\n",
            )
        }
        None => format!(
            "noncomputable def {rep}{implicit_all} (c : {name}{type_application}) : {base_type} := Quot.out c\n\n\
             theorem {rep_law}{implicit_all} (c : {name}{type_application}) : {q} ({rep} c) = c := Quot.out_eq c\n\n",
        ),
    };
    format!("{common}{predicate_def}{representative}")
}

/// A quotient declaration's Lean, its signatures recorded: the facts the declaration generates are
/// citable like a lemma's, so the emitter records them where it records a declaration's own.
fn quotient_declaration(
    env: &mut Env,
    sorts: &mut Sorts,
    quotient: &ast::Quotient,
    named: &BTreeMap<Name, String>,
    signatures: &mut Signatures,
) -> Result<String, String> {
    let info = QuotientInfo {
        name: quotient.name.clone(),
        params: quotient.params.clone(),
        value_params: quotient.value_params.clone(),
        base: quotient.base.clone(),
        relation: quotient.relation.clone(),
        map: quotient.map.clone(),
    };
    let canon = quotient.canon.as_ref().map(|stated| CanonInfo {
        predicate: stated.predicate.clone(),
        exists: stated.exists.lemma.clone(),
        unique: stated.unique.lemma.clone(),
        value_params: quotient
            .value_params
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect(),
    });
    env.declare_quotient(&info, canon.as_ref())?;
    let mut facts = vec![
        (info.law_name(), info.law_params()),
        (info.rep_law_name(), info.rep_params()),
    ];
    if canon.is_some() {
        facts.push((info.rep_canon_name(), info.rep_canon_params()));
        facts.push((info.canon_rep_name(), info.canon_rep_params()));
    }
    for (name, params) in facts {
        let mut scope = Scope::default();
        bind_params(&mut scope, &params, env, sorts);
        let collected = Collected::default();
        signatures.record(&name, &params, &scope, &collected, sorts);
    }
    let typed_base = translate::typed_binder(&env.sort_of_name(&quotient.base));
    let mut collected = Collected::default();
    let mut param_binders = Vec::new();
    let mut value_binders = Vec::new();
    let empty = Recorded::default();
    let (base_type, relation_name) = {
        let mut ctx = Ctx::new(env, sorts, &empty, &mut collected);
        ctx.qualify(named);
        for parameter in &quotient.params {
            param_binders.push(ctx.sort(&Sort::Opaque(parameter.clone()))?);
        }
        for parameter in &quotient.value_params {
            let sort = env.sort_of_name(&parameter.sort);
            let text = ctx.sort(&sort)?;
            let typed = translate::typed_binder(&sort);
            value_binders.push((parameter.name.clone(), text, typed));
        }
        let base_sort = env.sort_of_name(&quotient.base);
        let base_type = ctx.sort(&base_sort)?;
        let relation_name = format!(
            "{}.{}",
            datatype_block(named, &quotient.relation),
            quotient.relation
        );
        (base_type, relation_name)
    };
    let binders: Vec<String> = collected
        .types()
        .iter()
        .map(|index| format!("α{index} : Type"))
        .collect();
    let predicate = match &canon {
        Some(canon) => Some(canon_text(
            env,
            sorts,
            quotient,
            canon,
            named,
            &mut collected,
        )?),
        None => None,
    };
    Ok(quotient_text(
        quotient,
        &info,
        canon.as_ref(),
        predicate.as_deref(),
        named,
        &QuotientShape {
            base_type: &base_type,
            relation: &relation_name,
            param_binders: &param_binders,
            value_binders: &value_binders,
            binders: &binders,
            typed_base,
        },
    ))
}

/// The predicate a canonical-form obligation names, as a Lean definition of one variable at the base
/// sort: the declaration's own statement of it is a macro, so the emitted form is the one its two
/// laws and the two generated theorems are written over.
fn canon_text(
    env: &Env,
    sorts: &mut Sorts,
    quotient: &ast::Quotient,
    canon: &CanonInfo,
    named: &BTreeMap<Name, String>,
    collected: &mut Collected,
) -> Result<String, String> {
    let body = env.normalize(&canon.at_hole())?;
    let mut scope = Scope::default();
    scope.bind(CANON_HOLE.to_owned(), translate::sort_name(&quotient.base)?);
    let mut recorded = Recorded::default();
    kernel::env::well_sorted(&body, &scope, env, sorts, &mut recorded)?;
    let mut ctx = Ctx::new(env, sorts, &recorded, collected);
    ctx.qualify(named);
    let text = ctx.formula(&body)?;
    Ok(text)
}

/// The declared containers in scope and the arguments each is applied to when it sits under a
/// field: the single instantiation a statement writes when it names that container.
fn collect_container_instantiations(
    node: &ast::decl::Nest,
    held: &mut BTreeMap<Name, ast::SortName>,
) {
    use ast::decl::Nest;
    match node {
        Nest::Leaf { .. } => {}
        Nest::Seq { inner, .. } => collect_container_instantiations(inner, held),
        Nest::Container { sort, positions } => {
            if let ast::SortName::Applied(name, _) = sort {
                held.entry(name.clone()).or_insert_with(|| sort.clone());
            }
            for (_, child) in positions {
                collect_container_instantiations(child, held);
            }
        }
    }
}

fn container_instantiations(env: &Env) -> BTreeMap<Name, ast::SortName> {
    let mut held = BTreeMap::new();
    let declared = env.datatypes().all();
    for data in declared.values() {
        if data.builtin() {
            continue;
        }
        for constructor in &data.constructors {
            for field in &constructor.fields {
                let Some(nesting) = field.recursion_with(data, declared) else {
                    continue;
                };
                collect_container_instantiations(&nesting.root, &mut held);
            }
        }
    }
    held
}

/// The declaration's Lean: the `inductive` its sort is, then the four laws, at the name a `from:` clause
/// writes and at the declaration's own otherwise, a field's sort read as the kernel reads it.
fn datatype_text(data: &ast::Data) -> Result<String, String> {
    datatype_text_in(
        data,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        false,
        false,
    )
}

/// The fold helper a declared container emits: one base case and one payload-and-tail step, so a
/// fold term over the container is Lean's own structural recursion on its constructors.
fn fold_helper_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let Some(shape) = data.fold_shape() else {
        return String::new();
    };
    let parameter = &data.params[0];
    let result = if parameter == "R" { "R0" } else { "R" };
    let base = &data.constructors[shape.base];
    let step = &data.constructors[shape.step];
    let fields: Vec<String> = (0..step.fields.len())
        .map(|position| format!("x{position}"))
        .collect();
    let payload = fields[shape.payload].clone();
    let recursive = fields[shape.recursive].clone();
    let base_pattern = format!("{name}.{}", base.name);
    if data.indexed() {
        let index_type = index_sort_text_for(data, containers, named);
        return format!(
            "def {name}_fold {{{parameter} : Type}} {{{result} : Type}} (e : {result}) \
             (f : {parameter} → {result} → {result}) : \
             {{n : {index_type}}} → {name} {parameter} n → {result}\n  | _, {base_pattern} => e\n  | _, {name}.{} {} => \
             f {payload} ({name}_fold e f {recursive})\n\n",
            step.name,
            fields.join(" "),
        );
    }
    format!(
        "def {name}_fold {{{parameter} : Type}} {{{result} : Type}} (e : {result}) \
         (f : {parameter} → {result} → {result}) : \
         {name} {parameter} → {result}\n  | {base_pattern} => e\n  | {name}.{} {} => \
         f {payload} ({name}_fold e f {recursive})\n\n",
        step.name,
        fields.join(" "),
    )
}

fn datatype_text_in(
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    carriers: &BTreeSet<Name>,
    power_set: bool,
    folds: bool,
) -> Result<String, String> {
    let shadowed = kernel::datatype::shadowed(data);
    let materialized = if shadowed.indexed() {
        ast::materialize_data(&shadowed, containers, carriers)?
    } else {
        shadowed
    };
    let data = &materialized;
    // The sequence's sort is Lean's `List`: neither the `inductive` nor the four laws are written here.
    if data.builtin() {
        return Ok(String::new());
    }
    let name = match &data.from {
        Some(source) => {
            if source.system != "lean" {
                return Err(format!(
                    "`from: {source}` names another system, and only `lean` is written"
                ));
            }
            source.identifier.clone()
        }
        None => data.name.clone(),
    };
    let mut text = format!("namespace {DATATYPES}\n\n");
    text.push_str(&inductive_text(data, &name, containers, named));
    text.push('\n');
    text.push_str(&laws_text(data, &name, containers, named, power_set));
    if folds {
        text.push_str(&fold_helper_text(data, &name, containers, named));
    }
    text.push_str(&format!("end {DATATYPES}\n"));
    Ok(text)
}

/// A mutual block of `data` declarations: one Lean `mutual inductive … end`, then each sort's
/// injectivity, apartness and cases laws, each sort's principle at its own motive with the other
/// motives constant, and one joint principle carrying every sort's motive.
pub(crate) fn lift_value_parameters(data: &mut ast::Data) {
    let lifted = std::mem::take(&mut data.value_params);
    for parameter in lifted.into_iter().rev() {
        let name = parameter.name.clone();
        data.indices.insert(0, parameter);
        for constructor in &mut data.constructors {
            constructor.constraints.insert(
                0,
                ast::IndexConstraint::new(name.clone(), ast::Term::Var(name.clone())),
            );
        }
    }
}

pub(crate) fn lifted_data(data: &ast::Data) -> ast::Data {
    let mut held = data.clone();
    lift_value_parameters(&mut held);
    held
}

fn mutual_datatype_text(
    datas: &[&ast::Data],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    carriers: &BTreeSet<Name>,
    power_set: bool,
    folds: bool,
) -> Result<String, String> {
    let mut shadowed: Vec<ast::Data> = Vec::with_capacity(datas.len());
    let mut names: Vec<String> = Vec::with_capacity(datas.len());
    for data in datas {
        let held = kernel::datatype::shadowed(data);
        let held = if held.indexed() {
            ast::materialize_data(&held, containers, carriers)?
        } else {
            held
        };
        if held.builtin() {
            return Err(format!(
                "{} is the built-in sequence, and a mutual block declares no built-in sort",
                held.name
            ));
        }
        let name = match &held.from {
            Some(source) => {
                if source.system != "lean" {
                    return Err(format!(
                        "`from: {source}` names another system, and only `lean` is written"
                    ));
                }
                source.identifier.clone()
            }
            None => held.name.clone(),
        };
        shadowed.push(held);
        names.push(name);
    }
    let differing_values = shadowed
        .iter()
        .map(|data| &data.value_params)
        .collect::<Vec<_>>();
    if differing_values.windows(2).any(|pair| pair[0] != pair[1]) {
        for data in &mut shadowed {
            lift_value_parameters(data);
        }
    }
    if shadowed.iter().any(ast::Data::indexed) {
        return mutual_indexed_datatype_text(&shadowed, &names, containers, named, folds);
    }
    let mut text = format!("namespace {DATATYPES}\n\nmutual\n");
    for (data, name) in shadowed.iter().zip(&names) {
        text.push_str(&inductive_text(data, name, containers, named));
    }
    text.push_str("end\n\n");
    let sort_names: Vec<Name> = shadowed.iter().map(|data| data.name.clone()).collect();
    for (data, name) in shadowed.iter().zip(&names) {
        text.push_str(&laws_without_principle(data, name, containers, named));
        text.push_str(&mutual_sort_principle(
            &shadowed,
            &names,
            &sort_names,
            data,
            containers,
            named,
        ));
    }
    text.push_str(&joint_principle(
        &shadowed,
        &names,
        &sort_names,
        containers,
        named,
    ));
    if folds {
        for (data, name) in shadowed.iter().zip(&names) {
            text.push_str(&fold_helper_text(data, name, containers, named));
        }
    }
    text.push_str(&format!("end {DATATYPES}\n"));
    let _ = power_set;
    Ok(text)
}

/// The per-sort and joint principles of a mutual block of indexed families: each constructor's
/// index constraint is a function of the block's local index variables, so each principle binds the
/// index tuple and the joint principle carries both sorts' indexed motives over Lean's mutual recursor.
fn mutual_indexed_datatype_text(
    shadowed: &[ast::Data],
    names: &[String],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    folds: bool,
) -> Result<String, String> {
    let sort_names: Vec<Name> = shadowed.iter().map(|data| data.name.clone()).collect();
    let helpers: Vec<usize> = shadowed
        .iter()
        .enumerate()
        .filter_map(|(index, data)| data.seq_contained_in(containers).then_some(index))
        .collect();
    let mut text = format!("namespace {DATATYPES}\n\nmutual\n");
    for (data, name) in shadowed.iter().zip(names) {
        text.push_str(&indexed_inductive_only_text(data, name, containers, named));
    }
    for &index in &helpers {
        text.push_str(&seq_helper_inductive_text(
            &shadowed[index],
            &names[index],
            containers,
            named,
        ));
    }
    text.push_str("end\n\n");
    for &index in &helpers {
        text.push_str(&seq_helper_defs_text(
            &shadowed[index],
            &names[index],
            containers,
            named,
        ));
    }
    for (data, name) in shadowed.iter().zip(names) {
        text.push_str(&indexed_laws_without_principle(
            data, name, containers, named,
        ));
        text.push_str(&mutual_indexed_sort_principle(
            shadowed,
            names,
            &sort_names,
            &helpers,
            data,
            containers,
            named,
        ));
    }
    text.push_str(&mutual_indexed_joint_principle(
        shadowed,
        names,
        &sort_names,
        &helpers,
        containers,
        named,
    ));
    if folds {
        for (data, name) in shadowed.iter().zip(names) {
            text.push_str(&fold_helper_text(data, name, containers, named));
        }
    }
    text.push_str(&format!("end {DATATYPES}\n"));
    Ok(text)
}

/// The main indexed inductive of a mutual block, without a container helper of its own: the helper
/// is emitted beside the block's sorts when a field carries it under `Seq`.
fn indexed_inductive_only_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let mut binders: String = data
        .params
        .iter()
        .map(|param| format!(" ({param} : Type)"))
        .collect();
    for parameter in &data.value_params {
        binders.push_str(&format!(
            " ({} : {})",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    let index_types = index_sort_texts(data, containers, named);
    let arrows: String = index_types
        .iter()
        .map(|index_type| format!("{index_type} → "))
        .collect();
    let mut text = format!("inductive {name}{binders} : {arrows}Type where\n");
    for constructor in &data.constructors {
        let var_types = constructor_index_var_types(data, constructor, containers, named);
        let index_binders: String = var_types
            .iter()
            .map(|(variable, index_type)| format!("{{{variable} : {index_type}}} → "))
            .collect();
        let result = indexed_applied_text(data, name, constructor, containers, named);
        let mut fields: Vec<String> = constructor
            .fields
            .iter()
            .map(|field| {
                let field_type = field_type(data, name, field, containers, named);
                match &field.name {
                    Some(binder) => format!("({binder} : {field_type})"),
                    None => field_type,
                }
            })
            .collect();
        fields.push(result);
        text.push_str(&format!(
            "  | {} : {index_binders}{}\n",
            constructor.name,
            fields.join(" → ")
        ));
    }
    text
}

/// The mutual auxiliary Lean inductive for one block sort's `Seq` container field: its `nil` and
/// `cons` carry the sort at the index variable the enclosing constructor binds.
fn seq_helper_inductive_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let helper = format!("{name}_Seq");
    let mut binders: String = data
        .params
        .iter()
        .map(|param| format!(" ({param} : Type)"))
        .collect();
    for parameter in &data.value_params {
        binders.push_str(&format!(
            " ({} : {})",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    let index_types = index_sort_texts(data, containers, named);
    let arrows: String = index_types
        .iter()
        .map(|index_type| format!("{index_type} → "))
        .collect();
    let cs: Vec<String> = (0..data.indices.len())
        .map(|component| format!("«c{component}»"))
        .collect();
    let index_binders: String = cs
        .iter()
        .zip(&index_types)
        .map(|(c, index_type)| format!("{{{c} : {index_type}}} → "))
        .collect();
    let mut family_args: Vec<String> = data.params.clone();
    family_args.extend(
        data.value_params
            .iter()
            .map(|parameter| parameter.name.clone()),
    );
    let args = family_args.join(" ");
    let at_indices = if cs.is_empty() {
        String::new()
    } else {
        format!(" {}", cs.join(" "))
    };
    let family = if args.is_empty() {
        format!("{name}{at_indices}")
    } else {
        format!("{name} {args}{at_indices}")
    };
    let container = if args.is_empty() {
        format!("{helper}{at_indices}")
    } else {
        format!("{helper} {args}{at_indices}")
    };
    if let Some((container, occurrence)) = declared_field_occurrence(data, containers)
        && container_helper_depth(data, containers) == 1
    {
        return declared_helper_inductive_text(
            data,
            name,
            container,
            occurrence,
            &helper,
            &binders,
            &arrows,
            &index_types,
            &cs,
            containers,
            named,
        );
    }
    format!(
        "inductive {helper}{binders} : {arrows}Type where\n  \
         | nil : {index_binders}{container}\n  \
         | cons : {index_binders}{family} → {container} → {container}\n"
    )
}

/// The fold and filter definitions over one block sort's auxiliary `Seq` inductive.
fn seq_helper_defs_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let helper = format!("{name}_Seq");
    let index_types = index_sort_texts(data, containers, named);
    let cs: Vec<String> = (0..data.indices.len())
        .map(|component| format!("«c{component}»"))
        .collect();
    let mut family_args: Vec<String> = data.params.clone();
    family_args.extend(
        data.value_params
            .iter()
            .map(|parameter| parameter.name.clone()),
    );
    let args = family_args.join(" ");
    let at_indices = if cs.is_empty() {
        String::new()
    } else {
        format!(" {}", cs.join(" "))
    };
    let family = if args.is_empty() {
        format!("{name}{at_indices}")
    } else {
        format!("{name} {args}{at_indices}")
    };
    let container = if args.is_empty() {
        format!("{helper}{at_indices}")
    } else {
        format!("{helper} {args}{at_indices}")
    };
    let index_binders: String = cs
        .iter()
        .zip(&index_types)
        .map(|(c, index_type)| format!("{{{c} : {index_type}}} → "))
        .collect();
    let def_params = indexed_type_params(data, containers, named);
    let cs_typed: String = cs
        .iter()
        .zip(&index_types)
        .map(|(c, index_type)| format!("({c} : {index_type})"))
        .collect::<Vec<_>>()
        .join(" ");
    let f_binders: String = cs
        .iter()
        .zip(&index_types)
        .map(|(c, index_type)| format!("({c} : {index_type}) → "))
        .collect();
    let cs_pattern = cs.join(" ");
    let cs_pattern = if cs_pattern.is_empty() {
        "_".to_owned()
    } else {
        cs_pattern
    };
    let fold_call = if cs.is_empty() {
        format!("{helper}_fold e f xs")
    } else {
        format!("f {cs_pattern} x ({helper}_fold e f xs)")
    };
    let fold_def = format!(
        "def {helper}_fold {def_params}{{R : Type}} (e : R) \
         (f : {f_binders}{family} → R → R) : \
         {index_binders}{container} → R\n  \
         | _, {helper}.nil => e\n  \
         | {cs_pattern}, {helper}.cons x xs => {fold_call}\n\n"
    );
    let index_params: String = cs
        .iter()
        .zip(&index_types)
        .map(|(c, index_type)| format!("{{{c} : {index_type}}} "))
        .collect();
    let filter_def = format!(
        "noncomputable def {helper}_filter {def_params}{index_params} \
         (p : {family} → Prop) : {container} → {container}\n  \
         | {helper}.nil => {helper}.nil\n  \
         | {helper}.cons x xs => if p x then {helper}.cons x ({helper}_filter p xs) \
         else {helper}_filter p xs\n\n"
    );
    let filter_nil = format!(
        "theorem {helper}_filter_nil {def_params}{cs_typed} \
         (p : {family} → Prop) : \
         {helper}_filter p ({helper}.nil : {container}) = {helper}.nil := rfl\n\n"
    );
    let filter_cons = format!(
        "theorem {helper}_filter_cons_of_pos {def_params}{cs_typed} \
         (p : {family} → Prop) (x : {family}) (xs : {container}) (h : p x) : \
         {helper}_filter p ({helper}.cons x xs) = \
         {helper}.cons x ({helper}_filter p xs) := by\n  \
         simp [{helper}_filter, h]\n\n"
    );
    if let Some((container, occurrence)) = declared_field_occurrence(data, containers)
        && container_helper_depth(data, containers) == 1
    {
        return declared_helper_defs_text(
            data,
            name,
            container,
            occurrence,
            &helper,
            &index_types,
            &cs,
            containers,
            named,
        );
    }
    format!("{fold_def}{filter_def}{filter_nil}{filter_cons}")
}

/// The index argument names a principle uses in its motive and conclusion.
fn mutual_index_names(data: &ast::Data) -> Vec<String> {
    (0..data.indices.len())
        .map(|component| format!("«idx{component}»"))
        .collect()
}

/// A family applied at the named index arguments.
fn mutual_indexed_family(data: &ast::Data, name: &str, index_names: &[String]) -> String {
    let mut applied = if data.params.is_empty() {
        name.to_owned()
    } else {
        format!("{name} {}", data.params.join(" "))
    };
    for parameter in &data.value_params {
        applied.push(' ');
        applied.push_str(&parameter.name);
    }
    for index_name in index_names {
        applied.push(' ');
        applied.push_str(&index_argument(index_name));
    }
    applied
}

/// The block inductive a constructor field writes: the sort of the block and whether the field
/// carries it under a `Seq` helper step.
fn indexed_field_target(
    field: &ast::Field,
    sort_names: &[Name],
    helpers: &[usize],
    containers: &BTreeMap<Name, ast::Data>,
) -> Option<(usize, bool)> {
    fn walk(
        sort: &SortName,
        sort_names: &[Name],
        containers: &BTreeMap<Name, ast::Data>,
    ) -> Option<(usize, bool)> {
        match sort {
            SortName::Opaque(name) | SortName::Indexed(name, _, _) => sort_names
                .iter()
                .position(|held| held == name)
                .map(|index| (index, false)),
            SortName::Seq(inner) => {
                walk(inner, sort_names, containers).map(|(index, _)| (index, true))
            }
            SortName::Applied(name, arguments) => {
                if let Some(index) = sort_names.iter().position(|held| held == name) {
                    return Some((index, false));
                }
                if arguments.len() == 1
                    && containers
                        .get(name)
                        .and_then(ast::Data::fold_shape)
                        .is_some()
                {
                    return walk(&arguments[0], sort_names, containers)
                        .map(|(index, _)| (index, true));
                }
                None
            }
            _ => None,
        }
    }
    let (index, container) = walk(&field.sort, sort_names, containers)?;
    if container {
        helpers.contains(&index).then_some((index, true))
    } else {
        Some((index, false))
    }
}

/// Every block field of a constructor with the block sort it carries, whether under a `Seq` helper,
/// and its induction hypothesis name.
fn mutual_indexed_ihs(
    constructor: &ast::Constructor,
    sort_names: &[Name],
    helpers: &[usize],
    containers: &BTreeMap<Name, ast::Data>,
) -> Vec<(usize, usize, bool, String)> {
    let mut out = Vec::new();
    let mut at = 0usize;
    for (position, field) in constructor.fields.iter().enumerate() {
        if let Some((other, container)) =
            indexed_field_target(field, sort_names, helpers, containers)
        {
            out.push((position, other, container, format!("ih{at}")));
            at += 1;
        }
    }
    out
}

fn indexed_constant_motive(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let index_types = index_sort_texts(data, containers, named);
    let index_names = mutual_index_names(data);
    let mut binders: Vec<String> = index_names
        .iter()
        .zip(&index_types)
        .map(|(index_name, index_type)| format!("({index_name} : {index_type})"))
        .collect();
    let applied = mutual_indexed_family(data, name, &index_names);
    binders.push(format!("(_ : {applied})"));
    format!("fun {} => True", binders.join(" "))
}

fn indexed_helper_cases_text(
    datas: &[ast::Data],
    names: &[String],
    helpers: &[usize],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    joint: bool,
) -> Vec<String> {
    let mut cases = Vec::new();
    for &sort_index in helpers {
        let data = &datas[sort_index];
        let helper = format!("{}_Seq", names[sort_index]);
        let index_types = index_sort_texts(data, containers, named);
        let index_names: Vec<String> = (0..data.indices.len())
            .map(|component| format!("«c{component}»"))
            .collect();
        let implicit: Vec<String> = index_names
            .iter()
            .zip(&index_types)
            .map(|(name, sort)| format!("{{{name} : {sort}}}"))
            .collect();
        let body = if joint {
            format!("by simp [{helper}_filter]")
        } else {
            "True.intro".to_owned()
        };
        cases.push(if implicit.is_empty() {
            body
        } else {
            format!("(fun {} => {body})", implicit.join(" "))
        });
        let mut params = implicit;
        params.push("a0".to_owned());
        params.push("a1".to_owned());
        params.push("ih0".to_owned());
        params.push("ih1".to_owned());
        let body = if joint {
            format!("by simp [{helper}_filter, ih0, ih1]")
        } else {
            "True.intro".to_owned()
        };
        cases.push(format!("(fun {} => {body})", params.join(" ")));
    }
    cases
}

fn mutual_indexed_sort_principle(
    datas: &[ast::Data],
    names: &[String],
    sort_names: &[Name],
    helpers: &[usize],
    target: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let target_index = sort_names
        .iter()
        .position(|name| name == &target.name)
        .unwrap_or(0);
    let target_name = &names[target_index];
    let index_names = mutual_index_names(target);
    let index_types = index_sort_texts(target, containers, named);
    let mut text = format!("theorem {}_principle ", target.name);
    if !target.params.is_empty() {
        text.push_str(&format!("{{{} : Type}} ", target.params.join(" ")));
    }
    for parameter in &target.value_params {
        text.push_str(&format!(
            "{{{} : {}}} ",
            parameter.name,
            value_param_sort_text(target, parameter, containers, named)
        ));
    }
    let mut motive_type = String::from("{P : ");
    for (index_name, index_type) in index_names.iter().zip(&index_types) {
        motive_type.push_str(&format!("({index_name} : {index_type}) → "));
    }
    motive_type.push_str(&format!(
        "{} → Prop}}",
        mutual_indexed_family(target, target_name, &index_names)
    ));
    text.push_str(&motive_type);
    let mut givens = Vec::new();
    for constructor in &target.constructors {
        let var_types = constructor_index_var_types(target, constructor, containers, named);
        let built = indexed_arguments(target, target_name, constructor, "x", containers, named);
        let mut index_args = Vec::new();
        for component in 0..target.indices.len() {
            index_args.push(rendered_constraint_at(
                target,
                component,
                constructor,
                "x",
                containers,
                named,
            ));
        }
        let mut conclusion = "P".to_owned();
        for arg in &index_args {
            conclusion.push(' ');
            conclusion.push_str(&index_argument(arg));
        }
        conclusion.push_str(&format!(
            " ({} : {})",
            built.call,
            indexed_applied_text_with_prefix(
                target,
                target_name,
                constructor,
                "x",
                containers,
                named
            )
        ));
        for (position, field) in constructor.fields.iter().enumerate().rev() {
            if indexed_field_target(field, sort_names, helpers, containers)
                == Some((target_index, false))
            {
                let mut premise = "P".to_owned();
                for component in 0..target.indices.len() {
                    let rendered = rendered_field_index_at(
                        target,
                        component,
                        constructor,
                        field,
                        "x",
                        containers,
                        named,
                    )
                    .unwrap_or_else(|| "0".to_owned());
                    premise.push(' ');
                    premise.push_str(&index_argument(&rendered));
                }
                premise.push(' ');
                premise.push_str(&built.names[position]);
                conclusion = format!("{premise} → {conclusion}");
            }
        }
        let mut binders = Vec::new();
        for (variable, index_type) in &var_types {
            binders.push(format!("{{{variable} : {index_type}}}"));
        }
        binders.extend(built.binders.clone());
        let given = if binders.is_empty() {
            conclusion
        } else {
            format!("∀ {}, {conclusion}", binders.join(" "))
        };
        givens.push(format!("(h_{} : {given})", constructor.name));
    }
    let mut cases = Vec::new();
    for (sort_index, data) in datas.iter().enumerate() {
        let name = &names[sort_index];
        for constructor in &data.constructors {
            let var_types = constructor_index_var_types(data, constructor, containers, named);
            let built = indexed_arguments(data, name, constructor, "x", containers, named);
            let ihs = mutual_indexed_ihs(constructor, sort_names, helpers, containers);
            let mut params: Vec<String> = var_types
                .iter()
                .map(|(variable, index_type)| format!("{{{variable} : {index_type}}}"))
                .collect();
            params.extend(built.names.iter().cloned());
            params.extend(ihs.iter().map(|(_, _, _, ih)| ih.clone()));
            let body = if sort_index == target_index {
                let mut used = built.names.clone();
                for (_, other, container, ih) in &ihs {
                    if !container && *other == target_index {
                        used.push(ih.clone());
                    }
                }
                let call = format!("h_{} {}", constructor.name, used.join(" "));
                call.trim_end().to_owned()
            } else {
                "True.intro".to_owned()
            };
            cases.push(if params.is_empty() {
                body
            } else {
                format!("(fun {} => {body})", params.join(" "))
            });
        }
    }
    cases.extend(indexed_helper_cases_text(
        datas, names, helpers, containers, named, false,
    ));
    let mut motives = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        if index == target_index {
            motives.push(format!("(motive_{} := P)", index + 1));
        } else {
            let true_motive = indexed_constant_motive(data, &names[index], containers, named);
            motives.push(format!("(motive_{} := {true_motive})", index + 1));
        }
    }
    for (position, &sort_index) in helpers.iter().enumerate() {
        let data = &datas[sort_index];
        let helper = format!("{}_Seq", names[sort_index]);
        let true_motive = indexed_constant_motive(data, &helper, containers, named);
        motives.push(format!(
            "(motive_{} := {true_motive})",
            datas.len() + position + 1
        ));
    }
    let mut conclusion = String::new();
    for (index_name, index_type) in index_names.iter().zip(&index_types) {
        conclusion.push_str(&format!("({index_name} : {index_type}) "));
    }
    let applied = mutual_indexed_family(target, target_name, &index_names);
    conclusion.push_str(&format!("(u : {applied}), P"));
    for index_name in &index_names {
        conclusion.push(' ');
        conclusion.push_str(&index_argument(index_name));
    }
    conclusion.push_str(" u");
    let intros = index_names.join(" ");
    text.push_str(&format!(
        " {} : ∀ {conclusion} := by\n  intro {}u\n  exact {target_name}.rec {} {} u\n\n",
        givens.join(" "),
        if intros.is_empty() {
            String::new()
        } else {
            format!("{intros} ")
        },
        motives.join(" "),
        cases.join(" ")
    ));
    text
}

fn mutual_indexed_joint_principle(
    datas: &[ast::Data],
    names: &[String],
    sort_names: &[Name],
    helpers: &[usize],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let first = &datas[0];
    let joint_name: String = sort_names
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join("_");
    let mut text = format!("theorem {joint_name}_principle ");
    if !first.params.is_empty() {
        text.push_str(&format!("{{{} : Type}} ", first.params.join(" ")));
    }
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        let index_names = mutual_index_names(data);
        let index_types = index_sort_texts(data, containers, named);
        text.push_str(&format!("{{P{index} : "));
        for (index_name, index_type) in index_names.iter().zip(&index_types) {
            text.push_str(&format!("({index_name} : {index_type}) → "));
        }
        text.push_str(&format!(
            "{} → Prop}} ",
            mutual_indexed_family(data, name, &index_names)
        ));
    }
    let mut givens = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        for constructor in &data.constructors {
            let var_types = constructor_index_var_types(data, constructor, containers, named);
            let built = indexed_arguments(data, name, constructor, "x", containers, named);
            let mut index_args = Vec::new();
            for component in 0..data.indices.len() {
                index_args.push(rendered_constraint_at(
                    data,
                    component,
                    constructor,
                    "x",
                    containers,
                    named,
                ));
            }
            let mut conclusion = format!("P{index}");
            for arg in &index_args {
                conclusion.push(' ');
                conclusion.push_str(&index_argument(arg));
            }
            conclusion.push_str(&format!(
                " ({} : {})",
                built.call,
                indexed_applied_text_with_prefix(data, name, constructor, "x", containers, named)
            ));
            for (position, field) in constructor.fields.iter().enumerate().rev() {
                if let Some((other, container)) =
                    indexed_field_target(field, sort_names, helpers, containers)
                {
                    let target_data = &datas[other];
                    if container {
                        let Some(terms) = indexed_seq_terms(&field.sort, target_data, containers)
                        else {
                            continue;
                        };
                        let terms = terms.to_vec();
                        let leading = target_data.value_params.len();
                        let mut premise = format!("P{other}");
                        for component in 0..target_data.indices.len() {
                            let rendered = terms
                                .get(leading + component)
                                .map(|term| substitute_field_vars(constructor, "x", term))
                                .map(|term| {
                                    index_term_text_at(
                                        target_data,
                                        component,
                                        &term,
                                        containers,
                                        named,
                                    )
                                })
                                .unwrap_or_else(|| "0".to_owned());
                            premise.push(' ');
                            premise.push_str(&index_argument(&rendered));
                        }
                        let entry = format!("e{position}");
                        let filter = format!("{}_Seq_filter", names[other]);
                        let value = &built.names[position];
                        let predicate = format!("fun {entry} => {premise} {entry}");
                        conclusion =
                            format!("({filter} ({predicate}) {value} = {value}) → {conclusion}");
                    } else {
                        let mut premise = format!("P{other}");
                        for component in 0..target_data.indices.len() {
                            let rendered = rendered_field_index_at(
                                target_data,
                                component,
                                constructor,
                                field,
                                "x",
                                containers,
                                named,
                            )
                            .unwrap_or_else(|| "0".to_owned());
                            premise.push(' ');
                            premise.push_str(&index_argument(&rendered));
                        }
                        premise.push(' ');
                        premise.push_str(&built.names[position]);
                        conclusion = format!("{premise} → {conclusion}");
                    }
                }
            }
            let mut binders = Vec::new();
            for (variable, index_type) in &var_types {
                binders.push(format!("{{{variable} : {index_type}}}"));
            }
            binders.extend(built.binders.clone());
            let given = if binders.is_empty() {
                conclusion
            } else {
                format!("∀ {}, {conclusion}", binders.join(" "))
            };
            givens.push(format!("(h_{}_{} : {given})", data.name, constructor.name));
        }
    }
    let mut conjuncts = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        let index_names = mutual_index_names(data);
        let index_types = index_sort_texts(data, containers, named);
        let mut conjunct = String::from("(∀ ");
        for (index_name, index_type) in index_names.iter().zip(&index_types) {
            conjunct.push_str(&format!("({index_name} : {index_type}) "));
        }
        let applied = mutual_indexed_family(data, name, &index_names);
        conjunct.push_str(&format!("(u : {applied}), P{index}"));
        for index_name in &index_names {
            conjunct.push(' ');
            conjunct.push_str(&index_argument(index_name));
        }
        conjunct.push_str(" u)");
        conjuncts.push(conjunct);
    }
    text.push_str(&format!(
        " {} : {} := by\n  constructor\n",
        givens.join(" "),
        conjuncts.join(" ∧ ")
    ));
    let mut cases = Vec::new();
    for (sort_index, data) in datas.iter().enumerate() {
        let name = &names[sort_index];
        for constructor in &data.constructors {
            let var_types = constructor_index_var_types(data, constructor, containers, named);
            let built = indexed_arguments(data, name, constructor, "x", containers, named);
            let ihs = mutual_indexed_ihs(constructor, sort_names, helpers, containers);
            let mut params: Vec<String> = var_types
                .iter()
                .map(|(variable, index_type)| format!("{{{variable} : {index_type}}}"))
                .collect();
            params.extend(built.names.iter().cloned());
            params.extend(ihs.iter().map(|(_, _, _, ih)| ih.clone()));
            let mut args = built.names.clone();
            args.extend(ihs.iter().map(|(_, _, _, ih)| ih.clone()));
            let body = format!("h_{}_{} {}", data.name, constructor.name, args.join(" "));
            cases.push(if params.is_empty() {
                body
            } else {
                format!("(fun {} => {body})", params.join(" "))
            });
        }
    }
    cases.extend(indexed_helper_cases_text(
        datas, names, helpers, containers, named, true,
    ));
    let mut motives = Vec::new();
    for (index, _data) in datas.iter().enumerate() {
        motives.push(format!("(motive_{} := P{index})", index + 1));
    }
    for (position, &sort_index) in helpers.iter().enumerate() {
        let data = &datas[sort_index];
        let helper = format!("{}_Seq", names[sort_index]);
        let index_names = mutual_index_names(data);
        let index_types = index_sort_texts(data, containers, named);
        let binder_text: String = index_names
            .iter()
            .zip(&index_types)
            .map(|(index_name, index_type)| format!("({index_name} : {index_type}) "))
            .collect();
        let helper_applied = mutual_indexed_family(data, &helper, &index_names);
        let p_at: String = index_names
            .iter()
            .map(|index_name| format!(" {}", index_argument(index_name)))
            .collect();
        motives.push(format!(
            "(motive_{} := fun {binder_text}(v : {helper_applied}) => \
             {helper}_filter (fun e => P{sort_index}{p_at} e) v = v)",
            datas.len() + position + 1
        ));
    }
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        let index_names = mutual_index_names(data);
        let intros = if index_names.is_empty() {
            "u".to_owned()
        } else {
            format!("{} u", index_names.join(" "))
        };
        text.push_str(&format!(
            "  · intro {intros}\n    exact {name}.rec {} {} u\n",
            motives.join(" "),
            cases.join(" ")
        ));
    }
    text.push('\n');
    text
}
/// Whether a field names one of the sorts in a mutual block, and which one.
fn mutual_field_index(data: &ast::Data, field: &ast::Field, sort_names: &[Name]) -> Option<usize> {
    let (head, args) = match &field.sort {
        SortName::Opaque(name) => (name, Vec::new()),
        SortName::Applied(name, args) => (name, args.clone()),
        SortName::Indexed(name, args, _) => (name, args.clone()),
        _ => return None,
    };
    let position = sort_names.iter().position(|name| name == head)?;
    let _ = data;
    let _ = args;
    Some(position)
}

/// One constructor's binders in a mutual block, with an induction hypothesis name for every field
/// that carries a sort in the block.
fn mutual_binders(
    data: &ast::Data,
    name: &str,
    constructor: &ast::Constructor,
    sort_names: &[Name],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> (Vec<String>, Vec<String>, Vec<String>) {
    let mut binders = Vec::new();
    let mut ihs = Vec::new();
    let mut names = Vec::new();
    for (position, field) in constructor.fields.iter().enumerate() {
        let variable = format!("x{position}");
        binders.push(format!(
            "({variable} : {})",
            field_type(data, name, field, containers, named)
        ));
        names.push(variable);
        if mutual_field_index(data, field, sort_names).is_some() {
            ihs.push(format!("ih{position}"));
        }
    }
    (binders, names, ihs)
}

/// The constructor applied at its binders, as Lean writes it in the mutual block's namespace.
fn mutual_applied(
    _data: &ast::Data,
    sort: &str,
    constructor: &ast::Constructor,
    names: &[String],
) -> String {
    if names.is_empty() {
        format!("{sort}.{}", constructor.name)
    } else {
        format!("{sort}.{} {}", constructor.name, names.join(" "))
    }
}

/// A sort's own principle inside a mutual block: its motive, the other block sorts' motives constant
/// at `True`, proved by the sort's own recursor.
fn mutual_sort_principle(
    datas: &[ast::Data],
    names: &[String],
    sort_names: &[Name],
    target: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let target_index = sort_names
        .iter()
        .position(|name| name == &target.name)
        .unwrap_or(0);
    let target_name = &names[target_index];
    let applied = applied_text(target_name, target);
    let mut text = format!("theorem {}_principle ", target.name);
    if !target.params.is_empty() {
        text.push_str(&format!("{{{} : Type}} ", target.params.join(" ")));
    }
    text.push_str(&format!("{{P : {applied} → Prop}}"));
    let mut givens = Vec::new();
    for constructor in &target.constructors {
        let (binders, field_names, _) = mutual_binders(
            target,
            target_name,
            constructor,
            sort_names,
            containers,
            named,
        );
        let call = mutual_applied(target, target_name, constructor, &field_names);
        let mut conclusion = format!("P ({call})");
        for (position, field) in constructor.fields.iter().enumerate().rev() {
            if mutual_field_index(target, field, sort_names) == Some(target_index) {
                conclusion = format!("P {} → {conclusion}", field_names[position]);
            }
        }
        givens.push(format!(
            "(h_{} : {})",
            constructor.name,
            if binders.is_empty() {
                conclusion
            } else {
                format!("∀ {}, {conclusion}", binders.join(" "))
            }
        ));
    }
    let mut cases = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        for constructor in &data.constructors {
            let (binders, field_names, ihs) =
                mutual_binders(data, name, constructor, sort_names, containers, named);
            let _ = binders;
            let mut all = field_names.clone();
            all.extend(ihs.iter().cloned());
            let body = if index == target_index {
                let mut used = Vec::new();
                let mut ih_iter = ihs.iter();
                let mut own_ih = Vec::new();
                for field in &constructor.fields {
                    if mutual_field_index(data, field, sort_names).is_some() {
                        let ih = ih_iter.next().unwrap();
                        if index == target_index
                            && mutual_field_index(data, field, sort_names) == Some(target_index)
                        {
                            own_ih.push(ih.clone());
                        }
                        let _ = ih;
                    }
                }
                used.extend(field_names.iter().cloned());
                let mut own = Vec::new();
                let mut position_ih = 0;
                for field in &constructor.fields {
                    if mutual_field_index(data, field, sort_names).is_some() {
                        if mutual_field_index(data, field, sort_names) == Some(target_index) {
                            own.push(ihs[position_ih].clone());
                        }
                        position_ih += 1;
                    }
                }
                let _ = own_ih;
                used.extend(own);
                format!("h_{} {}", constructor.name, used.join(" "))
            } else {
                "True.intro".to_owned()
            };
            cases.push(if all.is_empty() {
                body
            } else {
                format!("(fun {} => {body})", all.join(" "))
            });
        }
    }
    let mut motives = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        let applied = applied_text(name, data);
        if index == target_index {
            motives.push(format!("(motive_{} := P)", index + 1));
        } else {
            motives.push(format!(
                "(motive_{} := fun _ : {applied} => True)",
                index + 1
            ));
        }
    }
    text.push_str(&format!(
        " {} : ∀ u, P u := by\n  intro u\n  exact {target_name}.rec {} {} u\n\n",
        givens.join(" "),
        motives.join(" "),
        cases.join(" ")
    ));
    text
}

/// The joint principle of a mutual block: one theorem carrying every sort's motive and every
/// constructor's given, over Lean's mutual recursor.
fn joint_principle(
    datas: &[ast::Data],
    names: &[String],
    sort_names: &[Name],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let first = &datas[0];
    let joint_name: String = sort_names
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join("_");
    let mut text = format!("theorem {joint_name}_principle ");
    if !first.params.is_empty() {
        text.push_str(&format!("{{{} : Type}} ", first.params.join(" ")));
    }
    for (index, data) in datas.iter().enumerate() {
        let applied = applied_text(&names[index], data);
        text.push_str(&format!("{{P{index} : {applied} → Prop}} "));
    }
    let mut givens = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        let name = &names[index];
        for constructor in &data.constructors {
            let (binders, field_names, _) =
                mutual_binders(data, name, constructor, sort_names, containers, named);
            let call = mutual_applied(data, name, constructor, &field_names);
            let mut conclusion = format!("P{index} ({call})");
            for (position, field) in constructor.fields.iter().enumerate().rev() {
                if let Some(other) = mutual_field_index(data, field, sort_names) {
                    conclusion = format!("P{other} {} → {conclusion}", field_names[position]);
                }
            }
            givens.push(format!(
                "(h_{}_{} : {})",
                data.name,
                constructor.name,
                if binders.is_empty() {
                    conclusion
                } else {
                    format!("∀ {}, {conclusion}", binders.join(" "))
                }
            ));
        }
    }
    let conclusion: Vec<String> = datas
        .iter()
        .enumerate()
        .map(|(index, _data)| format!("(∀ u, P{index} u)"))
        .collect();
    text.push_str(&format!(
        " {} : {} := by\n  constructor\n",
        givens.join(" "),
        conclusion.join(" ∧ ")
    ));
    // Each conjunct is the sort's recursor at all the block's motives.
    let mut cases = Vec::new();
    for (index, data) in datas.iter().enumerate() {
        let _ = index;
        let name = &names[index];
        for constructor in &data.constructors {
            let (binders, field_names, ihs) =
                mutual_binders(data, name, constructor, sort_names, containers, named);
            let _ = binders;
            let mut all = field_names.clone();
            all.extend(ihs.iter().cloned());
            let args: Vec<String> = field_names
                .iter()
                .cloned()
                .chain(ihs.iter().cloned())
                .collect();
            let body = format!("h_{}_{} {}", data.name, constructor.name, args.join(" "));
            cases.push(if all.is_empty() {
                body
            } else {
                format!("(fun {} => {body})", all.join(" "))
            });
        }
    }
    let mut motives = Vec::new();
    for (index, _data) in datas.iter().enumerate() {
        motives.push(format!("(motive_{} := P{index})", index + 1));
    }
    for name in names.iter().take(datas.len()) {
        text.push_str(&format!(
            "  · intro u\n    exact {name}.rec {} {} u\n",
            motives.join(" "),
            cases.join(" ")
        ));
    }
    text.push('\n');
    text
}

/// The namespace a declaration's Lean stands in: `data List(A) = nil | cons(A, List(A))` writes an
/// `inductive List` whose constructors are Lean's own `List`'s names, and the namespace keeps the
/// sort and every theorem beside it from shadowing Lean's for the rest of the module.
pub(crate) const DATATYPES: &str = "Datatype";

/// The Lean inductive a declaration writes: `data Tree(A) = leaf | node(Tree(A), A, Tree(A))` writes
/// `inductive Tree (A : Type)`, a recursive field the type at that parameter and a payload field the
/// parameter itself. Every field is typed by the sort its clause names.
fn inductive_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let mut binders: String = data
        .params
        .iter()
        .map(|param| format!(" ({param} : Type)"))
        .collect();
    for parameter in &data.value_params {
        binders.push_str(&format!(
            " ({} : {})",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    if data.indexed() {
        let index_types = index_sort_texts(data, containers, named);
        let arrows: String = index_types
            .iter()
            .map(|index_type| format!("{index_type} → "))
            .collect();
        let mut text = if has_indexed_seq_field(data, containers) {
            "mutual\n".to_owned()
        } else {
            String::new()
        };
        text.push_str(&format!("inductive {name}{binders} : {arrows}Type where\n"));
        for constructor in &data.constructors {
            let var_types = constructor_index_var_types(data, constructor, containers, named);
            let index_binders: String = var_types
                .iter()
                .map(|(variable, index_type)| format!("{{{variable} : {index_type}}} → "))
                .collect();
            let result = indexed_applied_text(data, name, constructor, containers, named);
            if constructor
                .fields
                .iter()
                .any(|field| field.index_var.is_some())
            {
                let mut binders: Vec<String> = Vec::new();
                for (position, field) in constructor.fields.iter().enumerate() {
                    let binder = field
                        .index_var
                        .clone()
                        .unwrap_or_else(|| format!("x{position}"));
                    binders.push(format!(
                        "({binder} : {})",
                        field_type(data, name, field, containers, named)
                    ));
                }
                binders.push(result);
                text.push_str(&format!(
                    "  | {} : {index_binders}{}\n",
                    constructor.name,
                    binders.join(" → ")
                ));
            } else {
                let mut fields: Vec<String> = constructor
                    .fields
                    .iter()
                    .map(|field| {
                        let field_type = field_type(data, name, field, containers, named);
                        match &field.name {
                            Some(binder) => format!("({binder} : {field_type})"),
                            None => field_type,
                        }
                    })
                    .collect();
                fields.push(result);
                text.push_str(&format!(
                    "  | {} : {index_binders}{}\n",
                    constructor.name,
                    fields.join(" → ")
                ));
            }
        }
        if has_indexed_seq_field(data, containers) {
            let depth = container_helper_depth(data, containers);
            let cs: Vec<String> = (0..data.indices.len())
                .map(|component| format!("«c{component}»"))
                .collect();
            let index_binders: String = cs
                .iter()
                .zip(&index_types)
                .map(|(c, index_type)| format!("{{{c} : {index_type}}} → "))
                .collect();
            let mut family_args: Vec<String> = data.params.clone();
            family_args.extend(
                data.value_params
                    .iter()
                    .map(|parameter| parameter.name.clone()),
            );
            let args = family_args.join(" ");
            let at_indices = if cs.is_empty() {
                String::new()
            } else {
                format!(" {}", cs.join(" "))
            };
            let family = if args.is_empty() {
                format!("{name}{at_indices}")
            } else {
                format!("{name} {args}{at_indices}")
            };
            let def_params = indexed_type_params(data, containers, named);
            let cs_typed: String = cs
                .iter()
                .zip(&index_types)
                .map(|(c, index_type)| format!("({c} : {index_type})"))
                .collect::<Vec<_>>()
                .join(" ");
            let f_binders: String = cs
                .iter()
                .zip(&index_types)
                .map(|(c, index_type)| format!("({c} : {index_type}) → "))
                .collect();
            let cs_pattern = cs.join(" ");
            let cs_pattern = if cs_pattern.is_empty() {
                "_".to_owned()
            } else {
                cs_pattern
            };
            let index_params: String = cs
                .iter()
                .zip(&index_types)
                .map(|(c, index_type)| format!("{{{c} : {index_type}}} "))
                .collect();
            let mut declarations = String::new();
            let mut definitions = String::new();
            if depth == 1
                && let Some((container, occurrence)) = declared_field_occurrence(data, containers)
            {
                let helper = format!("{name}_Seq");
                declarations.push_str(&declared_helper_inductive_text(
                    data,
                    name,
                    container,
                    occurrence,
                    &helper,
                    &binders,
                    &arrows,
                    &index_types,
                    &cs,
                    containers,
                    named,
                ));
                definitions.push_str(&declared_helper_defs_text(
                    data,
                    name,
                    container,
                    occurrence,
                    &helper,
                    &index_types,
                    &cs,
                    containers,
                    named,
                ));
            } else {
                for level in 1..=depth {
                    let helper = format!("{name}{}", helper_suffix(level));
                    let payload = if level == 1 {
                        family.clone()
                    } else {
                        let previous = format!("{name}{}", helper_suffix(level - 1));
                        if args.is_empty() {
                            format!("{previous}{at_indices}")
                        } else {
                            format!("{previous} {args}{at_indices}")
                        }
                    };
                    let container = if args.is_empty() {
                        format!("{helper}{at_indices}")
                    } else {
                        format!("{helper} {args}{at_indices}")
                    };
                    declarations.push_str(&format!(
                        "inductive {helper}{binders} : {arrows}Type where\n  \
                     | nil : {index_binders}{container}\n  \
                     | cons : {index_binders}{payload} → {container} → {container}\n"
                    ));
                    let fold_call = if cs.is_empty() {
                        format!("{helper}_fold e f xs")
                    } else {
                        format!("f {cs_pattern} x ({helper}_fold e f xs)")
                    };
                    definitions.push_str(&format!(
                        "def {helper}_fold {def_params}{{R : Type}} (e : R) \
                     (f : {f_binders}{payload} → R → R) : \
                     {index_binders}{container} → R\n  \
                     | _, {helper}.nil => e\n  \
                     | {cs_pattern}, {helper}.cons x xs => {fold_call}\n\n"
                    ));
                    definitions.push_str(&format!(
                        "noncomputable def {helper}_filter {def_params}{index_params} \
                     (p : {payload} → Prop) : {container} → {container}\n  \
                     | {helper}.nil => {helper}.nil\n  \
                     | {helper}.cons x xs => if p x then {helper}.cons x ({helper}_filter p xs) \
                     else {helper}_filter p xs\n\n"
                    ));
                    definitions.push_str(&format!(
                        "theorem {helper}_filter_nil {def_params}{cs_typed} \
                     (p : {payload} → Prop) : \
                     {helper}_filter p ({helper}.nil : {container}) = {helper}.nil := rfl\n\n"
                    ));
                    definitions.push_str(&format!(
                        "theorem {helper}_filter_cons_of_pos {def_params}{cs_typed} \
                     (p : {payload} → Prop) (x : {payload}) (xs : {container}) (h : p x) : \
                     {helper}_filter p ({helper}.cons x xs) = \
                     {helper}.cons x ({helper}_filter p xs) := by\n  \
                     simp [{helper}_filter, h]\n\n"
                    ));
                }
            }
            text.push_str(&declarations);
            text.push_str("end\n");
            text.push_str(&definitions);
        }

        return text;
    }
    let applied = applied_text(name, data);
    let mut text = format!("inductive {name}{binders} where\n");
    for constructor in &data.constructors {
        let mut fields: Vec<String> = constructor
            .fields
            .iter()
            .map(|field| field_type(data, name, field, containers, named))
            .collect();
        fields.push(applied.clone());
        text.push_str(&format!(
            "  | {} : {}\n",
            constructor.name,
            fields.join(" → ")
        ));
    }
    text
}

/// The Lean type of a value parameter's sort: `ℤ`, a declared sort at the declaration's own
/// parameters, or a sort former.
fn value_param_sort_text(
    data: &ast::Data,
    parameter: &ast::IndexParam,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    value_sort_text(data, &parameter.sort, containers, named)
}

fn value_sort_text(
    data: &ast::Data,
    sort: &ast::SortName,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    match sort {
        ast::SortName::Opaque(name) if data.params.contains(name) => name.clone(),
        ast::SortName::Opaque(name) => type_head(name, containers, named),
        ast::SortName::Applied(name, arguments) => {
            let head = type_head(name, containers, named);
            let rendered: Vec<String> = arguments
                .iter()
                .map(|argument| {
                    let text = value_sort_text(data, argument, containers, named);
                    if text.contains(' ') {
                        format!("({text})")
                    } else {
                        text
                    }
                })
                .collect();
            format!("{head} {}", rendered.join(" "))
        }
        other => sort_name(other),
    }
}

/// The declaration of a declared-sort index component, when the index is written at a declared
/// parameterless data sort rather than an `Int`.
fn index_sort_data_at<'a>(
    data: &ast::Data,
    component: usize,
    containers: &'a BTreeMap<Name, ast::Data>,
) -> Option<&'a ast::Data> {
    data.indices
        .get(component)
        .and_then(|index| data.index_data(index, containers))
}

/// The Lean type of one index component, from the declaration's own index sort.
fn index_sort_text_at(
    data: &ast::Data,
    component: usize,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    match data.indices.get(component).map(|index| &index.sort) {
        Some(ast::SortName::Int) | None => "ℤ".to_owned(),
        Some(ast::SortName::Opaque(name)) => type_head(name, containers, named),
        Some(ast::SortName::Applied(name, arguments)) => {
            let head = type_head(name, containers, named);
            let rendered: Vec<String> = arguments
                .iter()
                .map(|argument| {
                    let text = sort_name(argument);
                    if text.contains(' ') {
                        format!("({text})")
                    } else {
                        text
                    }
                })
                .collect();
            format!("{head} {}", rendered.join(" "))
        }
        Some(other) => sort_name(other),
    }
}

/// The Lean types of an indexed family's index tuple, one per component.
fn index_sort_texts(
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> Vec<String> {
    (0..data.indices.len())
        .map(|component| index_sort_text_at(data, component, containers, named))
        .collect()
}

fn index_sort_text_for(
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    index_sort_text_at(data, 0, containers, named)
}

/// The terms of a container field's occurrence of the declared index family, under any
/// sequence or declared foldable-container path.
fn indexed_seq_terms<'a>(
    sort: &'a ast::SortName,
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
) -> Option<&'a [ast::Term]> {
    ast::decl::wrapped_indexed_terms(sort, &data.name, containers)
}

/// The innermost indexed leaf of a sort, and whether it sits under a container.
pub(crate) fn wrapped_indexed_leaf<'a>(
    sort: &'a ast::SortName,
    _containers: &BTreeMap<Name, ast::Data>,
) -> Option<(&'a Name, &'a [ast::Term], usize)> {
    match sort {
        ast::SortName::Indexed(name, _, terms) => Some((name, terms.as_slice(), 0)),
        ast::SortName::Seq(inner) => {
            let (name, terms, depth) = wrapped_indexed_leaf(inner, _containers)?;
            Some((name, terms, depth + 1))
        }
        ast::SortName::Applied(_, arguments) => {
            for argument in arguments {
                if let Some((name, terms, depth)) = wrapped_indexed_leaf(argument, _containers) {
                    return Some((name, terms, depth + 1));
                }
            }
            None
        }
        _ => None,
    }
}

fn helper_suffix(depth: usize) -> String {
    "_Seq".repeat(depth)
}

pub(crate) fn declared_container_occurrence<'a>(
    sort: &'a ast::SortName,
    target: &Name,
    containers: &'a BTreeMap<Name, ast::Data>,
) -> Option<(&'a ast::Data, &'a [ast::SortName])> {
    let ast::SortName::Applied(name, arguments) = sort else {
        return None;
    };
    let container = containers.get(name)?;
    if arguments.iter().any(|argument| {
        wrapped_indexed_leaf(argument, containers).is_some_and(|(leaf, _, _)| leaf == target)
    }) {
        Some((container, arguments.as_slice()))
    } else {
        None
    }
}

fn declared_field_occurrence<'a>(
    data: &'a ast::Data,
    containers: &'a BTreeMap<Name, ast::Data>,
) -> Option<(&'a ast::Data, &'a [ast::SortName])> {
    containers
        .values()
        .flat_map(|owner| owner.constructors.iter())
        .flat_map(|constructor| constructor.fields.iter())
        .find_map(|field| declared_container_occurrence(&field.sort, &data.name, containers))
}

fn helper_family_at(data: &ast::Data, head: &str, index_names: &[String]) -> String {
    let mut applied = if data.params.is_empty() {
        head.to_owned()
    } else {
        format!("{head} {}", data.params.join(" "))
    };
    for parameter in &data.value_params {
        applied.push(' ');
        applied.push_str(&parameter.name);
    }
    for index_name in index_names {
        applied.push(' ');
        applied.push_str(&index_argument(index_name));
    }
    applied
}

#[allow(clippy::too_many_arguments)]
fn container_arg_text(
    data: &ast::Data,
    name: &str,
    container: &ast::Data,
    occurrence: &[ast::SortName],
    helper: &str,
    index_names: &[String],
    sort: &ast::SortName,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    use ast::SortName;
    match sort {
        SortName::Opaque(parameter) => {
            if let Some(position) = container.params.iter().position(|held| held == parameter) {
                let argument = occurrence.get(position);
                if let Some(argument) = argument {
                    if let Some((leaf, _, _)) = wrapped_indexed_leaf(argument, containers)
                        && leaf == &data.name
                    {
                        return helper_family_at(data, name, index_names);
                    }
                    return nested_type(data, name, argument, containers, named);
                }
            }
            nested_type(data, name, sort, containers, named)
        }
        SortName::Applied(held, arguments) if held == &container.name => {
            helper_family_at(data, helper, index_names)
        }
        SortName::Seq(inner) => {
            let inner = container_arg_text(
                data,
                name,
                container,
                occurrence,
                helper,
                index_names,
                inner,
                containers,
                named,
            );
            if inner.contains(' ') {
                format!("_root_.List ({inner})")
            } else {
                format!("_root_.List {inner}")
            }
        }
        SortName::Set(inner) => {
            let inner = container_arg_text(
                data,
                name,
                container,
                occurrence,
                helper,
                index_names,
                inner,
                containers,
                named,
            );
            if inner.contains(' ') {
                format!("_root_.Set ({inner})")
            } else {
                format!("_root_.Set {inner}")
            }
        }
        SortName::Product(left, right) => {
            let left = container_arg_text(
                data,
                name,
                container,
                occurrence,
                helper,
                index_names,
                left,
                containers,
                named,
            );
            let right = container_arg_text(
                data,
                name,
                container,
                occurrence,
                helper,
                index_names,
                right,
                containers,
                named,
            );
            format!("{left} × {right}")
        }
        SortName::Applied(held, arguments) => {
            let head = type_head(held, containers, named);
            let mut text = head;
            for argument in arguments {
                let rendered = container_arg_text(
                    data,
                    name,
                    container,
                    occurrence,
                    helper,
                    index_names,
                    argument,
                    containers,
                    named,
                );
                text.push(' ');
                text.push_str(&index_argument(&rendered));
            }
            text
        }
        other => nested_type(data, name, other, containers, named),
    }
}

#[allow(clippy::too_many_arguments)]
fn container_field_type(
    data: &ast::Data,
    name: &str,
    container: &ast::Data,
    occurrence: &[ast::SortName],
    helper: &str,
    index_names: &[String],
    field: &ast::Field,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    if field.recurs(container) {
        return helper_family_at(data, helper, index_names);
    }
    container_arg_text(
        data,
        name,
        container,
        occurrence,
        helper,
        index_names,
        &field.sort,
        containers,
        named,
    )
}

#[allow(clippy::too_many_arguments)]
fn declared_helper_inductive_text(
    data: &ast::Data,
    name: &str,
    container: &ast::Data,
    occurrence: &[ast::SortName],
    helper: &str,
    binders: &str,
    arrows: &str,
    index_types: &[String],
    index_names: &[String],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let index_binders: String = index_names
        .iter()
        .zip(index_types)
        .map(|(c, index_type)| format!("{{{c} : {index_type}}} → "))
        .collect();
    let applied = helper_family_at(data, helper, index_names);
    let mut text = format!("inductive {helper}{binders} : {arrows}Type where\n");
    for constructor in &container.constructors {
        let mut fields: Vec<String> = constructor
            .fields
            .iter()
            .map(|field| {
                container_field_type(
                    data,
                    name,
                    container,
                    occurrence,
                    helper,
                    index_names,
                    field,
                    containers,
                    named,
                )
            })
            .collect();
        fields.push(applied.clone());
        text.push_str(&format!(
            "  | {} : {index_binders}{}\n",
            constructor.name,
            fields.join(" → ")
        ));
    }
    text
}

#[allow(clippy::too_many_arguments)]
fn declared_helper_defs_text(
    data: &ast::Data,
    name: &str,
    container: &ast::Data,
    occurrence: &[ast::SortName],
    helper: &str,
    index_types: &[String],
    index_names: &[String],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let cs = index_names.to_vec();
    let at_indices = if cs.is_empty() {
        String::new()
    } else {
        format!(" {}", cs.join(" "))
    };
    let family = helper_family_at(data, name, index_names);
    let container_at = helper_family_at(data, helper, index_names);
    let index_binders: String = cs
        .iter()
        .zip(index_types)
        .map(|(c, index_type)| format!("{{{c} : {index_type}}} → "))
        .collect();
    let def_params = indexed_type_params(data, containers, named);
    let cs_typed: String = cs
        .iter()
        .zip(index_types)
        .map(|(c, index_type)| format!("({c} : {index_type})"))
        .collect::<Vec<_>>()
        .join(" ");
    let f_binders: String = cs
        .iter()
        .zip(index_types)
        .map(|(c, index_type)| format!("({c} : {index_type}) → "))
        .collect();
    let cs_pattern = if cs.is_empty() {
        "_".to_owned()
    } else {
        cs.join(" ")
    };
    let index_params: String = cs
        .iter()
        .zip(index_types)
        .map(|(c, index_type)| format!("{{{c} : {index_type}}} "))
        .collect();
    let mut definitions = String::new();
    if let Some(shape) = container.fold_shape() {
        let base = &container.constructors[shape.base];
        let step = &container.constructors[shape.step];
        let names: Vec<String> = (0..step.fields.len())
            .map(|position| format!("x{position}"))
            .collect();
        let payload = &names[shape.payload];
        let recursive = &names[shape.recursive];
        let base_pattern = if base.fields.is_empty() {
            format!("{helper}.{}", base.name)
        } else {
            let wilds: Vec<&str> = base.fields.iter().map(|_| "_").collect();
            format!("{helper}.{} {}", base.name, wilds.join(" "))
        };
        let step_pattern = format!("{helper}.{} {}", step.name, names.join(" "));
        definitions.push_str(&format!(
            "def {helper}_fold {def_params}{{R : Type}} (e : R) \
             (f : {f_binders}{family} → R → R) : \
             {index_binders}{container_at} → R\n  \
             | _, {base_pattern} => e\n  \
             | {cs_pattern}, {step_pattern} => \
             f {cs_pattern} {payload} ({helper}_fold e f {recursive})\n\n"
        ));
        let mut filtered_args = names.clone();
        filtered_args[shape.recursive] = format!("({helper}_filter p {recursive})");
        let filtered_step = format!("{helper}.{} {}", step.name, filtered_args.join(" "));
        definitions.push_str(&format!(
            "noncomputable def {helper}_filter {def_params}{index_params} \
             (p : {family} → Prop) : {container_at} → {container_at}\n  \
             | {base_pattern} => {base_pattern}\n  \
             | {step_pattern} => if p {payload} then {filtered_step} \
             else {helper}_filter p {recursive}\n\n"
        ));
    } else {
        definitions.push_str(&format!(
            "noncomputable def {helper}_filter {def_params}{index_params} \
             (p : {family} → Prop) : {container_at} → {container_at}\n  \
             | v => v\n\n"
        ));
    }
    let _ = cs_typed;
    let _ = (container, occurrence, at_indices, cs_typed, containers);
    definitions
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContainerFieldRole {
    Target,
    Helper,
    Other,
}

fn container_field_role(
    container: &ast::Data,
    occurrence: &[ast::SortName],
    target: &Name,
    field: &ast::Field,
    containers: &BTreeMap<Name, ast::Data>,
) -> ContainerFieldRole {
    if field.recurs(container) {
        return ContainerFieldRole::Helper;
    }
    if let ast::SortName::Opaque(parameter) = &field.sort
        && let Some(position) = container.params.iter().position(|held| held == parameter)
        && let Some(argument) = occurrence.get(position)
        && wrapped_indexed_leaf(argument, containers).is_some_and(|(leaf, _, _)| leaf == target)
    {
        return ContainerFieldRole::Target;
    }
    ContainerFieldRole::Other
}

#[allow(clippy::too_many_arguments)]
fn declared_entries_formula(
    data: &ast::Data,
    name: &str,
    container: &ast::Data,
    occurrence: &[ast::SortName],
    helper: &str,
    field_indexes: &[String],
    p_field: &str,
    value: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let helper_at = helper_family_at(data, helper, field_indexes);
    let mut clauses = Vec::new();
    for constructor in &container.constructors {
        let binders: Vec<String> = (0..constructor.fields.len())
            .map(|position| format!("b{position}"))
            .collect();
        let mut conditions = Vec::new();
        let mut field_types = Vec::new();
        for (position, field) in constructor.fields.iter().enumerate() {
            let role = container_field_role(container, occurrence, &data.name, field, containers);
            let field_type = match role {
                ContainerFieldRole::Target => helper_family_at(data, name, field_indexes),
                ContainerFieldRole::Helper => helper_family_at(data, helper, field_indexes),
                ContainerFieldRole::Other => container_field_type(
                    data,
                    name,
                    container,
                    occurrence,
                    helper,
                    field_indexes,
                    field,
                    containers,
                    named,
                ),
            };
            field_types.push(field_type);
            match role {
                ContainerFieldRole::Target => {
                    conditions.push(format!("({p_field} {})", binders[position]));
                }
                ContainerFieldRole::Helper => {
                    conditions.push(format!("({} ∈ «S»)", binders[position]));
                }
                ContainerFieldRole::Other => {}
            }
        }
        let applied = if binders.is_empty() {
            format!("{helper}.{}", constructor.name)
        } else {
            format!("{helper}.{} {}", constructor.name, binders.join(" "))
        };
        let conclusion = format!("(({applied} : {helper_at}) ∈ «S»)");
        let mut body = conclusion;
        for condition in conditions.iter().rev() {
            body = format!("({condition}) → ({body})");
        }
        for ((binder, field_type), _) in binders
            .iter()
            .zip(&field_types)
            .zip(&constructor.fields)
            .rev()
        {
            body = format!("∀ {binder}, {binder} ∈ (Set.univ : Set ({field_type})) → ({body})");
        }
        clauses.push(body);
    }
    let closed = match clauses.as_slice() {
        [] => "True".to_owned(),
        [only] => only.clone(),
        many => {
            let mut held = many.last().unwrap().clone();
            for clause in many[..many.len() - 1].iter().rev() {
                held = format!("({clause}) ∧ ({held})");
            }
            held
        }
    };
    format!("∀ «S», «S» ∈ 𝒫 (Set.univ : Set ({helper_at})) → (({closed}) → (({value} ∈ «S»)))")
}

#[allow(clippy::too_many_arguments)]
fn declared_helper_least_cases(
    data: &ast::Data,
    name: &str,
    container: &ast::Data,
    occurrence: &[ast::SortName],
    helper: &str,
    index_types: &[String],
    index_names: &[String],
    containers: &BTreeMap<Name, ast::Data>,
) -> Vec<String> {
    let implicit: Vec<String> = index_names
        .iter()
        .zip(index_types)
        .map(|(name, sort)| format!("{{{name} : {sort}}}"))
        .collect();
    let count = container.constructors.len();
    let mut cases = Vec::new();
    for (constructor_index, constructor) in container.constructors.iter().enumerate() {
        let roles: Vec<ContainerFieldRole> = constructor
            .fields
            .iter()
            .map(|field| container_field_role(container, occurrence, &data.name, field, containers))
            .collect();
        let field_names: Vec<String> = (0..constructor.fields.len())
            .map(|position| format!("a{position}"))
            .collect();
        let mut ih_names: Vec<Option<String>> = vec![None; constructor.fields.len()];
        let mut next_ih = 0usize;
        for (position, role) in roles.iter().enumerate() {
            if matches!(
                role,
                ContainerFieldRole::Target | ContainerFieldRole::Helper
            ) {
                ih_names[position] = Some(format!("ih{next_ih}"));
                next_ih += 1;
            }
        }
        let mut params = implicit.clone();
        params.extend(field_names.iter().cloned());
        params.extend(ih_names.iter().flatten().cloned());
        let accessor = {
            let mut path = String::from("h");
            if count > 1 {
                if constructor_index == 0 {
                    path.push_str(".1");
                } else {
                    for _ in 0..constructor_index {
                        path.push_str(".2");
                    }
                    if constructor_index + 1 < count {
                        path.push_str(".1");
                    }
                }
            }
            path
        };
        let mut call = accessor;
        for field_name in &field_names {
            call.push(' ');
            call.push_str(field_name);
            call.push_str(" (by simp)");
        }
        for (position, role) in roles.iter().enumerate() {
            match role {
                ContainerFieldRole::Target => {
                    if let Some(ih) = &ih_names[position] {
                        call.push(' ');
                        call.push_str(ih);
                    }
                }
                ContainerFieldRole::Helper => {
                    if let Some(ih) = &ih_names[position] {
                        call.push(' ');
                        call.push_str(&format!("({ih} «S» (by simp) h)"));
                    }
                }
                ContainerFieldRole::Other => {}
            }
        }
        let body = format!("by intro «S» _ h; exact {call}");
        cases.push(if params.is_empty() {
            body
        } else {
            format!("(fun {} => {body})", params.join(" "))
        });
    }
    let _ = (helper, name);
    cases
}

fn container_helper_depth(data: &ast::Data, containers: &BTreeMap<Name, ast::Data>) -> usize {
    data.constructors
        .iter()
        .flat_map(|constructor| constructor.fields.iter())
        .filter_map(|field| {
            let (target, _, depth) = wrapped_indexed_leaf(&field.sort, containers)?;
            (target == &data.name && depth > 1).then_some(depth)
        })
        .max()
        .unwrap_or(1)
}

/// Whether a constructor field carries this indexed family, or a mutual sibling of it, under a `Seq`
/// step.
fn has_indexed_seq_field(data: &ast::Data, containers: &BTreeMap<Name, ast::Data>) -> bool {
    data.seq_contained_in(containers)
}

/// Every indexed application in a sort tree, outermost first.
fn for_each_indexed(
    sort: &ast::SortName,
    visit: &mut impl FnMut(&Name, &[ast::SortName], &[ast::Term]),
) {
    match sort {
        ast::SortName::Indexed(name, arguments, terms) => {
            visit(name, arguments, terms);
            for argument in arguments {
                for_each_indexed(argument, visit);
            }
        }
        ast::SortName::Seq(inner) | ast::SortName::Set(inner) => for_each_indexed(inner, visit),
        ast::SortName::Product(left, right) => {
            for_each_indexed(left, visit);
            for_each_indexed(right, visit);
        }
        ast::SortName::Applied(_, arguments) => {
            for argument in arguments {
                for_each_indexed(argument, visit);
            }
        }
        _ => {}
    }
}

/// One constructor of the index sort by its term spelling.
fn index_constructor<'a>(index_data: &'a ast::Data, name: &str) -> Option<&'a ast::Constructor> {
    index_data
        .constructors
        .iter()
        .find(|constructor| index_data.term_name(constructor) == name)
}

/// The local index variables a constructor mentions with their Lean index types; a synthesized
/// index field's variable is not implicit because the field itself binds it.
fn constructor_index_var_types(
    data: &ast::Data,
    constructor: &ast::Constructor,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> Vec<(Name, String)> {
    let excluded: std::collections::BTreeSet<Name> = constructor
        .fields
        .iter()
        .flat_map(|field| {
            field
                .index_var
                .clone()
                .into_iter()
                .chain(field.name.clone())
        })
        .chain(
            data.value_params
                .iter()
                .map(|parameter| parameter.name.clone()),
        )
        .collect();
    let mut vars: Vec<(Name, String)> = Vec::new();
    let mut push = |name: Name, index_type: &str, vars: &mut Vec<(Name, String)>| {
        if !vars.iter().any(|(held, _)| held == &name) {
            vars.push((name, index_type.to_owned()));
        }
    };
    for (component, constraint) in constructor.constraints.iter().enumerate() {
        let index_data = index_sort_data_at(data, component, containers);
        let index_type = index_sort_text_at(data, component, containers, named);
        collect_index_vars_typed(
            &constraint.value,
            &data.params,
            index_data,
            &excluded,
            &index_type,
            &mut vars,
            &mut push,
        );
    }
    for field in &constructor.fields {
        for_each_indexed(&field.sort, &mut |_, _, terms| {
            let leading = data.value_params.len();
            for (position, term) in terms.iter().enumerate().skip(leading) {
                let component = position - leading;
                let index_data = index_sort_data_at(data, component, containers);
                let index_type = index_sort_text_at(data, component, containers, named);
                collect_index_vars_typed(
                    term,
                    &data.params,
                    index_data,
                    &excluded,
                    &index_type,
                    &mut vars,
                    &mut push,
                );
            }
        });
    }
    vars
}

fn constructor_index_vars(
    data: &ast::Data,
    constructor: &ast::Constructor,
    containers: &BTreeMap<Name, ast::Data>,
) -> Vec<Name> {
    constructor_index_var_types(data, constructor, containers, &BTreeMap::new())
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

fn collect_index_vars_typed<F>(
    term: &ast::Term,
    params: &[Name],
    index_data: Option<&ast::Data>,
    excluded: &std::collections::BTreeSet<Name>,
    index_type: &str,
    into: &mut Vec<(Name, String)>,
    push: &mut F,
) where
    F: FnMut(Name, &str, &mut Vec<(Name, String)>),
{
    match term {
        ast::Term::Var(name) => {
            let constructor =
                index_data.is_some_and(|sort| index_constructor(sort, name).is_some());
            if !params.contains(name) && !constructor && !excluded.contains(name) {
                push(name.clone(), index_type, into);
            }
        }
        ast::Term::Add(a, b) | ast::Term::Sub(a, b) | ast::Term::Mul(a, b) => {
            collect_index_vars_typed(a, params, index_data, excluded, index_type, into, push);
            collect_index_vars_typed(b, params, index_data, excluded, index_type, into, push);
        }
        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
            for argument in args {
                collect_index_vars_typed(
                    argument, params, index_data, excluded, index_type, into, push,
                );
            }
        }
        _ => {}
    }
}

/// An index term as Lean's expression at its index sort: integer arithmetic on `ℤ`, or constructor
/// applications at the declared index sort.
fn index_term_text_at(
    data: &ast::Data,
    component: usize,
    term: &ast::Term,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let index_data = index_sort_data_at(data, component, containers);
    let _ = named;
    match term {
        ast::Term::Var(name) => {
            if let Some(index) = index_data
                && let Some(constructor) = index_constructor(index, name)
                && constructor.fields.is_empty()
            {
                return format!(
                    "{}.{}",
                    type_head(&index.name, containers, named),
                    constructor.name
                );
            }
            name.clone()
        }
        ast::Term::Int(value) => value.to_string(),
        ast::Term::Add(a, b) => format!(
            "({} + {})",
            index_term_text_at(data, component, a, containers, named),
            index_term_text_at(data, component, b, containers, named)
        ),
        ast::Term::Sub(a, b) => format!(
            "({} - {})",
            index_term_text_at(data, component, a, containers, named),
            index_term_text_at(data, component, b, containers, named)
        ),
        ast::Term::Mul(a, b) => format!(
            "({} * {})",
            index_term_text_at(data, component, a, containers, named),
            index_term_text_at(data, component, b, containers, named)
        ),
        ast::Term::Call(name, args) => {
            if let Some(index) = index_data
                && let Some(constructor) = index_constructor(index, name)
            {
                let mut text = format!(
                    "{}.{}",
                    type_head(&index.name, containers, named),
                    constructor.name
                );
                for argument in args {
                    let rendered = index_term_text_at(data, component, argument, containers, named);
                    text.push(' ');
                    text.push_str(&index_argument(&rendered));
                }
                return text;
            }
            let head = named.get(name).cloned().unwrap_or_else(|| name.clone());
            let mut text = head;
            for argument in args {
                let rendered = index_term_text_at(data, component, argument, containers, named);
                text.push(' ');
                text.push_str(&index_argument(&rendered));
            }
            text
        }
        ast::Term::Apply(name, args) => {
            let mut text = name.clone();
            for argument in args {
                let rendered = index_term_text_at(data, component, argument, containers, named);
                text.push(' ');
                text.push_str(&index_argument(&rendered));
            }
            text
        }
        other => other.to_string(),
    }
}

fn index_term_text(
    data: &ast::Data,
    term: &ast::Term,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    index_term_text_at(data, 0, term, containers, named)
}

/// The declared sort a term component of a parameterised family is written at: a value parameter
/// first, then an index.
fn term_sort_data_at<'a>(
    data: &ast::Data,
    component: usize,
    containers: &'a BTreeMap<Name, ast::Data>,
) -> Option<&'a ast::Data> {
    let parameter = data.value_params.get(component).or_else(|| {
        data.indices
            .get(component.saturating_sub(data.value_params.len()))
    })?;
    data.index_data(parameter, containers)
}

fn term_component_sort(data: &ast::Data, component: usize) -> Option<&ast::SortName> {
    data.value_params
        .get(component)
        .or_else(|| {
            data.indices
                .get(component.saturating_sub(data.value_params.len()))
        })
        .map(|parameter| &parameter.sort)
}

/// One term of a parameterised family's argument tuple as Lean, at the component's own sort.
fn term_text_at(
    data: &ast::Data,
    component: usize,
    term: &ast::Term,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let index_data = term_sort_data_at(data, component, containers);
    let index_type = term_component_sort(data, component)
        .map(|sort| value_sort_text(data, sort, containers, named));
    let _ = index_type;
    render_term_at(term, containers, named, index_data)
}

fn render_term_at(
    term: &ast::Term,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    index_data: Option<&ast::Data>,
) -> String {
    match term {
        ast::Term::Var(name) => {
            if let Some(index) = index_data
                && let Some(constructor) = index_constructor(index, name)
                && constructor.fields.is_empty()
            {
                return format!(
                    "{}.{}",
                    type_head(&index.name, containers, named),
                    constructor.name
                );
            }
            name.clone()
        }
        ast::Term::Int(value) => value.to_string(),
        ast::Term::Add(a, b) => format!(
            "({} + {})",
            render_term_at(a, containers, named, index_data),
            render_term_at(b, containers, named, index_data)
        ),
        ast::Term::Sub(a, b) => format!(
            "({} - {})",
            render_term_at(a, containers, named, index_data),
            render_term_at(b, containers, named, index_data)
        ),
        ast::Term::Mul(a, b) => format!(
            "({} * {})",
            render_term_at(a, containers, named, index_data),
            render_term_at(b, containers, named, index_data)
        ),
        ast::Term::Call(name, args) => {
            if let Some(index) = index_data
                && let Some(constructor) = index_constructor(index, name)
            {
                let mut text = format!(
                    "{}.{}",
                    type_head(&index.name, containers, named),
                    constructor.name
                );
                for argument in args {
                    let rendered = render_term_at(argument, containers, named, index_data);
                    text.push(' ');
                    text.push_str(&index_argument(&rendered));
                }
                return text;
            }
            let head = named.get(name).cloned().unwrap_or_else(|| name.clone());
            let mut text = head;
            for argument in args {
                let rendered = render_term_at(argument, containers, named, index_data);
                text.push(' ');
                text.push_str(&index_argument(&rendered));
            }
            text
        }
        ast::Term::Apply(name, args) => {
            let mut text = name.clone();
            for argument in args {
                let rendered = render_term_at(argument, containers, named, index_data);
                text.push(' ');
                text.push_str(&index_argument(&rendered));
            }
            text
        }
        other => other.to_string(),
    }
}

fn index_argument(text: &str) -> String {
    if text.contains(' ') && !(text.starts_with('(') && text.ends_with(')')) {
        format!("({text})")
    } else {
        text.to_owned()
    }
}

/// The result type of an indexed constructor at its constraint tuple: `Vec A (k + 1)` or
/// `Id A x x`.
fn indexed_applied_text(
    data: &ast::Data,
    name: &str,
    constructor: &ast::Constructor,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let mut text = if data.params.is_empty() {
        name.to_owned()
    } else {
        format!("{name} {}", data.params.join(" "))
    };
    for parameter in &data.value_params {
        text.push(' ');
        text.push_str(&parameter.name);
    }
    for (component, constraint) in constructor.constraints.iter().enumerate() {
        let rendered = index_term_text_at(data, component, &constraint.value, containers, named);
        text.push(' ');
        text.push_str(&index_argument(&rendered));
    }
    text
}

/// The result type of an indexed constructor with its synthetic field variables renamed to the
/// binders an `indexed_arguments` call generates.
fn indexed_applied_text_with_prefix(
    data: &ast::Data,
    name: &str,
    constructor: &ast::Constructor,
    prefix: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let mut text = if data.params.is_empty() {
        name.to_owned()
    } else {
        format!("{name} {}", data.params.join(" "))
    };
    for parameter in &data.value_params {
        text.push(' ');
        text.push_str(&parameter.name);
    }
    for component in 0..data.indices.len() {
        let rendered =
            rendered_constraint_at(data, component, constructor, prefix, containers, named);
        text.push(' ');
        text.push_str(&index_argument(&rendered));
    }
    text
}

/// The type at the declaration's own parameters: `Tree` alone, `Tree A` for a family.
fn applied_text(name: &str, data: &ast::Data) -> String {
    let mut arguments = data.params.clone();
    arguments.extend(
        data.value_params
            .iter()
            .map(|parameter| parameter.name.clone()),
    );
    if arguments.is_empty() {
        name.to_owned()
    } else {
        format!("{name} {}", arguments.join(" "))
    }
}

/// The Lean type a field's sort is, at the declaration the field is written in: `Int` is `ℤ`,
/// `Seq Int` is `List ℤ`, a set is a `Set`, the declared sort is the inductive at the declaration's
/// parameters, a parameter is the type parameter, and another declared sort its own name.
fn field_type(
    data: &ast::Data,
    name: &str,
    field: &ast::Field,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    use ast::SortName;
    match &field.sort {
        SortName::Opaque(sort) if sort == &data.name => applied_text(name, data),
        SortName::Opaque(sort) if data.params.contains(sort) => sort.clone(),
        SortName::Opaque(sort) => {
            let mut held = vec![type_head(sort, containers, named)];
            held.extend(field.arguments.iter().cloned());
            held.join(" ")
        }
        SortName::Seq(_) | SortName::Applied(..) | SortName::Indexed(..) => {
            nested_type(data, name, &field.sort, containers, named)
        }
        sort => sort_name(sort),
    }
}

/// The Lean name a declared sort is written at: the emitted name, with its module's `Datatype` block
/// when the sort comes from another module.
fn type_head(
    held: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let emitted = containers
        .get(held)
        .map(ast::Data::emitted_name)
        .unwrap_or(held)
        .to_owned();
    match named
        .get(held)
        .and_then(|qualified| qualified.rsplit_once('.'))
    {
        Some((module, _)) => format!("{module}.{DATATYPES}.{emitted}"),
        None => emitted,
    }
}

fn type_argument_text(
    data: &ast::Data,
    name: &str,
    sort: &ast::SortName,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let text = nested_type(data, name, sort, containers, named);
    if text.contains(' ') {
        format!("({text})")
    } else {
        text
    }
}

/// A field's sort with the declaration's own name read as the inductive it emits: a sequence of the
/// declared sort is a list of it at the declaration's parameters, and the same nested, so
/// `Seq (Seq (Rose(A)))` is `_root_.List (_root_.List (Rose A))`.
fn nested_type(
    data: &ast::Data,
    name: &str,
    sort: &ast::SortName,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    use ast::SortName;
    let list = |inner: String| {
        if inner.contains(' ') {
            format!("_root_.List ({inner})")
        } else {
            format!("_root_.List {inner}")
        }
    };
    if let Some((held, terms, depth)) = wrapped_indexed_leaf(sort, containers)
        && depth > 0
    {
        let target = if held == &data.name {
            Some(data)
        } else {
            containers.get(held)
        };
        if let Some(target) = target
            && target.seq_contained_in(containers)
        {
            let target_name = if held == &data.name {
                name.to_owned()
            } else {
                type_head(held, containers, named)
            };
            let helper = format!("{target_name}{}", helper_suffix(depth));
            let mut args: Vec<String> = target.params.clone();
            args.extend(
                target
                    .value_params
                    .iter()
                    .map(|parameter| parameter.name.clone()),
            );
            let leading = target.value_params.len();
            for (component, term) in terms.iter().enumerate().skip(leading) {
                let text = term_text_at(target, component, term, containers, named);
                args.push(index_argument(&text));
            }
            return if args.is_empty() {
                helper
            } else {
                format!("{helper} {}", args.join(" "))
            };
        }
    }
    match sort {
        SortName::Seq(inner) => {
            if let SortName::Indexed(held, _, terms) = inner.as_ref()
                && let Some(target) = containers.get(held)
                && target.seq_contained_in(containers)
            {
                let target_name = if held == &data.name {
                    name.to_owned()
                } else {
                    type_head(held, containers, named)
                };
                let mut args: Vec<String> = target.params.clone();
                args.extend(
                    target
                        .value_params
                        .iter()
                        .map(|parameter| parameter.name.clone()),
                );
                let leading = target.value_params.len();
                for (component, term) in terms.iter().enumerate().skip(leading) {
                    let text = term_text_at(target, component, term, containers, named);
                    args.push(index_argument(&text));
                }
                return if args.is_empty() {
                    format!("{target_name}_Seq")
                } else {
                    format!("{target_name}_Seq {}", args.join(" "))
                };
            }
            list(nested_type(data, name, inner, containers, named))
        }
        SortName::Applied(held, arguments) if held == &data.name => {
            if arguments.len() == data.params.len() {
                applied_text(name, data)
            } else {
                let head = type_head(held, containers, named);
                let args: Vec<String> = arguments
                    .iter()
                    .map(|argument| type_argument_text(data, name, argument, containers, named))
                    .collect();
                format!("{head} {}", args.join(" "))
            }
        }
        SortName::Applied(held, arguments) => {
            let head = type_head(held, containers, named);
            if arguments.is_empty() {
                head
            } else {
                let args: Vec<String> = arguments
                    .iter()
                    .map(|argument| type_argument_text(data, name, argument, containers, named))
                    .collect();
                format!("{head} {}", args.join(" "))
            }
        }
        SortName::Indexed(held, arguments, terms) => {
            let head = if held == &data.name {
                name.to_owned()
            } else {
                type_head(held, containers, named)
            };
            let mut args: Vec<String> = arguments
                .iter()
                .map(|argument| type_argument_text(data, name, argument, containers, named))
                .collect();
            if held == &data.name && args.is_empty() && !data.params.is_empty() {
                args = data.params.clone();
            }
            if let Some(data) = containers.get(held) {
                for (component, term) in terms.iter().enumerate() {
                    let text = term_text_at(data, component, term, containers, named);
                    args.push(index_argument(&text));
                }
            } else {
                for term in terms {
                    let text = render_term_at(term, containers, named, None);
                    args.push(index_argument(&text));
                }
            }
            if args.is_empty() {
                format!("({head} : Type)")
            } else {
                format!("{head} {}", args.join(" "))
            }
        }
        other => sort_name(other),
    }
}

/// A built-in sort's Lean type, and the two formers. A former takes parentheses where its argument
/// is an application, so `Set (Seq Int)` and not `Set Seq Int`.
fn sort_name(sort: &ast::SortName) -> String {
    use ast::SortName;
    let former = |former: &str, inner: &SortName| {
        let inner = sort_name(inner);
        if inner.contains(' ') {
            format!("{former} ({inner})")
        } else {
            format!("{former} {inner}")
        }
    };
    match sort {
        SortName::Int => "ℤ".to_owned(),
        SortName::Rat => "ℚ".to_owned(),
        SortName::Real => "ℝ".to_owned(),
        SortName::Complex => "ℂ".to_owned(),
        SortName::Any => "Ledger.Any".to_owned(),
        SortName::Seq(inner) => former("_root_.List", inner),
        SortName::Set(inner) => former("_root_.Set", inner),
        SortName::Product(first, second) => format!("{} × {}", sort_name(first), sort_name(second)),
        SortName::Opaque(sort) => sort.clone(),
        // A declared sort at its arguments is the inductive the declaration writes, at them.
        SortName::Applied(sort, arguments) => {
            let mut held = vec![sort.clone()];
            held.extend(arguments.iter().map(|argument| {
                let text = sort_name(argument);
                if text.contains(' ') {
                    format!("({text})")
                } else {
                    text
                }
            }));
            held.join(" ")
        }
        SortName::Indexed(sort, arguments, terms) => {
            let mut held = vec![sort.clone()];
            held.extend(arguments.iter().map(|argument| {
                let text = sort_name(argument);
                if text.contains(' ') {
                    format!("({text})")
                } else {
                    text
                }
            }));
            held.extend(terms.iter().map(ToString::to_string));
            held.join(" ")
        }
    }
}

/// One constructor's fields at a prefix: the binders the law declares, the argument names, and the
/// constructor applied to them.
struct Arguments {
    binders: Vec<String>,
    names: Vec<String>,
    call: String,
}

fn arguments(
    data: &ast::Data,
    name: &str,
    constructor: &ast::Constructor,
    prefix: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> Arguments {
    let mut binders = Vec::new();
    let mut names = Vec::new();
    for (position, field) in constructor.fields.iter().enumerate() {
        let argument = format!("{prefix}{position}");
        binders.push(format!(
            "({argument} : {})",
            field_type(data, name, field, containers, named)
        ));
        names.push(argument);
    }
    let call = if names.is_empty() {
        format!("{name}.{}", constructor.name)
    } else {
        format!("{name}.{} {}", constructor.name, names.join(" "))
    };
    Arguments {
        binders,
        names,
        call,
    }
}

/// The four laws a declared sort is decided by, as one-step Lean theorems over the `inductive`: one
/// constructor is injective, two are apart, every element is one constructor's, and the sort's
/// principle is its recursor, so Lean's kernel checks the reading this kernel admits.
fn laws_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    power_set: bool,
) -> String {
    let mut text = laws_without_principle(data, name, containers, named);
    text.push_str(&principle_text(data, name, containers, named, power_set));
    text
}

/// The value-parameter binders a non-indexed law writes, so a constructor's implicit parameter is
/// in scope where no field's sort mentions it: `{n : Nat}` for `Box(A, n : Nat) = box(A)`. With a
/// value parameter the sort parameters are written too, because the law's ascription names them.
fn value_parameter_binders(
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    if data.value_params.is_empty() {
        return String::new();
    }
    let mut text = if data.params.is_empty() {
        String::new()
    } else {
        format!("{{{} : Type}} ", data.params.join(" "))
    };
    for parameter in &data.value_params {
        text.push_str(&format!(
            "{{{} : {}}} ",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    text
}

/// The injectivity, apartness and case laws of a declared sort, without its principle.
fn laws_without_principle(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    if data.indexed() {
        return indexed_laws_without_principle(data, name, containers, named);
    }
    let params = value_parameter_binders(data, containers, named);
    let applied = applied_text(name, data);
    let ascribe = |call: &str| {
        if data.value_params.is_empty() {
            call.to_owned()
        } else {
            format!("({call} : {applied})")
        }
    };
    let named_params: String = if data.value_params.is_empty() {
        String::new()
    } else {
        data.params
            .iter()
            .chain(data.value_params.iter().map(|parameter| &parameter.name))
            .map(|parameter| format!("({parameter} := {parameter}) "))
            .collect()
    };
    let mut text = String::new();
    for constructor in &data.constructors {
        if constructor.fields.is_empty() {
            continue;
        }
        let first = arguments(data, name, constructor, "f", containers, named);
        let second = arguments(data, name, constructor, "g", containers, named);
        let equalities: Vec<String> = first
            .names
            .iter()
            .zip(&second.names)
            .map(|(left, right)| format!("{left} = {right}"))
            .collect();
        let conclusion = conjunction(&equalities);
        let mut head = vec![first.binders.join(" "), second.binders.join(" ")];
        head.retain(|part| !part.is_empty());
        text.push_str(&format!(
            "theorem {}_{}_injective {params}{} (h : {} = {}) : {conclusion} := by\n  \
             exact ({name}.{}.injEq {named_params}{} {}).mp h\n\n",
            data.name,
            constructor.name,
            head.join(" "),
            ascribe(&first.call),
            ascribe(&second.call),
            constructor.name,
            first.names.join(" "),
            second.names.join(" "),
        ));
    }
    for (position, first) in data.constructors.iter().enumerate() {
        for second in data.constructors.iter().skip(position + 1) {
            let left = arguments(data, name, first, "f", containers, named);
            let right = arguments(data, name, second, "g", containers, named);
            let mut head = vec![left.binders.join(" "), right.binders.join(" ")];
            head.retain(|part| !part.is_empty());
            text.push_str(&format!(
                "theorem {}_{}_{}_apart {params}{} (h : {} = {}) : False := by\n  \
                 cases h\n\n",
                data.name,
                first.name,
                second.name,
                head.join(" "),
                ascribe(&left.call),
                ascribe(&right.call),
            ));
        }
    }
    text.push_str(&cases_text(data, name, containers, named));
    text
}

fn function_index_vars(
    sort: &ast::SortName,
    env: &Env,
    into: &mut std::collections::BTreeMap<Name, ast::SortName>,
) {
    match sort {
        ast::SortName::Indexed(family, arguments, terms) => {
            let index_sorts: Vec<ast::SortName> = env
                .datatype(family)
                .map(|data| {
                    data.value_params
                        .iter()
                        .chain(&data.indices)
                        .map(|parameter| parameter.sort.clone())
                        .collect()
                })
                .unwrap_or_default();
            for argument in arguments {
                function_index_vars(argument, env, into);
            }
            for (component, term) in terms.iter().enumerate() {
                let index_sort = index_sorts
                    .get(component)
                    .cloned()
                    .unwrap_or(ast::SortName::Int);
                function_index_vars_term(term, env, Some(&index_sort), into);
            }
        }
        ast::SortName::Applied(_, arguments) => {
            for argument in arguments {
                function_index_vars(argument, env, into);
            }
        }
        ast::SortName::Seq(inner) | ast::SortName::Set(inner) => {
            function_index_vars(inner, env, into)
        }
        ast::SortName::Product(a, b) => {
            function_index_vars(a, env, into);
            function_index_vars(b, env, into);
        }
        _ => {}
    }
}

fn function_index_vars_term(
    term: &ast::Term,
    env: &Env,
    index_sort: Option<&ast::SortName>,
    into: &mut std::collections::BTreeMap<Name, ast::SortName>,
) {
    match term {
        ast::Term::Var(name) => {
            if !env.datatypes().parameter(name) && env.constructor(name).is_none() {
                into.entry(name.clone())
                    .or_insert_with(|| index_sort.cloned().unwrap_or(ast::SortName::Int));
            }
        }
        ast::Term::Add(a, b) | ast::Term::Sub(a, b) | ast::Term::Mul(a, b) => {
            function_index_vars_term(a, env, index_sort, into);
            function_index_vars_term(b, env, index_sort, into);
        }
        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
            for argument in args {
                function_index_vars_term(argument, env, index_sort, into);
            }
        }
        _ => {}
    }
}

/// The declared type parameters of an indexed family as Lean binders: `{A : Type}`.
fn indexed_type_params(
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let mut text = if data.params.is_empty() {
        String::new()
    } else {
        format!("{{{} : Type}} ", data.params.join(" "))
    };
    for parameter in &data.value_params {
        text.push_str(&format!(
            "{{{} : {}}} ",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    text
}

/// The local index variables of a constructor as Lean implicit binders.
fn indexed_binders(
    data: &ast::Data,
    constructors: &[&ast::Constructor],
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let mut vars: Vec<(Name, String)> = Vec::new();
    for constructor in constructors {
        for (variable, index_type) in
            constructor_index_var_types(data, constructor, containers, named)
        {
            if !vars.iter().any(|(held, _)| held == &variable) {
                vars.push((variable, index_type));
            }
        }
    }
    vars.into_iter()
        .map(|(variable, index_type)| format!("{{{variable} : {index_type}}} "))
        .collect()
}

/// An index term with a constructor's synthetic index-field variables renamed to the binders its
/// `indexed_arguments` call generates (`f0`, `g0`, `x0`).
fn substitute_field_vars(
    constructor: &ast::Constructor,
    prefix: &str,
    term: &ast::Term,
) -> ast::Term {
    let mut bindings = std::collections::BTreeMap::new();
    for (position, field) in constructor.fields.iter().enumerate() {
        if let Some(variable) = &field.index_var {
            bindings.insert(
                variable.clone(),
                ast::Term::Var(format!("{prefix}{position}")),
            );
        }
        if let Some(name) = &field.name {
            bindings.insert(name.clone(), ast::Term::Var(format!("{prefix}{position}")));
        }
    }
    kernel::datatype::substitute_index(term, &bindings).unwrap_or_else(|_| term.clone())
}

fn rendered_constraint_at(
    data: &ast::Data,
    component: usize,
    constructor: &ast::Constructor,
    prefix: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let term = constructor
        .constraints
        .get(component)
        .map(|constraint| substitute_field_vars(constructor, prefix, &constraint.value))
        .unwrap_or_else(|| ast::Term::Int(0));
    index_term_text_at(data, component, &term, containers, named)
}

fn rendered_field_index_at(
    data: &ast::Data,
    component: usize,
    constructor: &ast::Constructor,
    field: &ast::Field,
    prefix: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> Option<String> {
    match &field.sort {
        ast::SortName::Indexed(_, _, terms) => {
            let term = terms.get(component + data.value_params.len())?;
            let term = substitute_field_vars(constructor, prefix, term);
            Some(index_term_text_at(
                data, component, &term, containers, named,
            ))
        }
        _ => None,
    }
}

/// One side of an indexed constructor equality, with its fields bound at the declaration's sorts.
fn indexed_arguments(
    data: &ast::Data,
    name: &str,
    constructor: &ast::Constructor,
    prefix: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> Arguments {
    let mut binders = Vec::new();
    let mut names = Vec::new();
    for (position, field) in constructor.fields.iter().enumerate() {
        let argument = format!("{prefix}{position}");
        binders.push(format!(
            "({argument} : {})",
            field_type(data, name, field, containers, named)
        ));
        names.push(argument);
    }
    let call = if names.is_empty() {
        format!("{name}.{}", constructor.name)
    } else {
        format!("{name}.{} {}", constructor.name, names.join(" "))
    };
    Arguments {
        binders,
        names,
        call,
    }
}

/// Whether a term mentions a variable by name.
fn term_mentions_name(term: &ast::Term, name: &str) -> bool {
    match term {
        ast::Term::Var(held) => held == name,
        ast::Term::Add(a, b) | ast::Term::Sub(a, b) | ast::Term::Mul(a, b) => {
            term_mentions_name(a, name) || term_mentions_name(b, name)
        }
        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
            args.iter().any(|arg| term_mentions_name(arg, name))
        }
        _ => false,
    }
}

/// The constructor fields a result index names: Lean forces such a field to one value on both
/// sides of an equality, so its injectivity law binds it once.
fn fixed_index_fields(constructor: &ast::Constructor) -> Vec<usize> {
    constructor
        .fields
        .iter()
        .enumerate()
        .filter(|(_, field)| {
            field.name.as_ref().is_some_and(|name| {
                constructor
                    .constraints
                    .iter()
                    .any(|constraint| term_mentions_name(&constraint.value, name))
            })
        })
        .map(|(position, _)| position)
        .collect()
}

fn conjunction_proof(terms: &[String]) -> String {
    match terms {
        [] => "True.intro".to_owned(),
        [one] => one.clone(),
        [first, rest @ ..] => {
            format!("And.intro ({first}) ({})", conjunction_proof(rest))
        }
    }
}

fn conjunction_part(prefix: &str, index: usize, total: usize) -> String {
    if total <= 1 {
        return prefix.to_owned();
    }
    let mut text = prefix.to_owned();
    for _ in 0..index {
        text.push_str(".2");
    }
    if index + 1 < total {
        text.push_str(".1");
    }
    text
}

fn indexed_laws_without_principle(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let params = indexed_type_params(data, containers, named);
    let mut text = String::new();
    for constructor in &data.constructors {
        if constructor.fields.is_empty()
            && constructor_index_vars(data, constructor, containers).is_empty()
        {
            continue;
        }
        let index_binders = indexed_binders(data, &[constructor], containers, named);
        let fixed = fixed_index_fields(constructor);
        if !fixed.is_empty() {
            let mut binders = Vec::new();
            let mut left_names = Vec::new();
            let mut right_names = Vec::new();
            let mut equalities = Vec::new();
            let mut nonfixed = Vec::new();
            for (position, field) in constructor.fields.iter().enumerate() {
                let field_type = field_type(data, name, field, containers, named);
                let left = format!("f{position}");
                binders.push(format!("({left} : {field_type})"));
                left_names.push(left.clone());
                if fixed.contains(&position) {
                    right_names.push(left.clone());
                    equalities.push(format!("{left} = {left}"));
                } else {
                    let right = format!("g{position}");
                    binders.push(format!("({right} : {field_type})"));
                    right_names.push(right.clone());
                    equalities.push(format!("{left} = {right}"));
                    nonfixed.push((position, left, right));
                }
            }
            let call = |names: &[String]| {
                if names.is_empty() {
                    format!("{name}.{}", constructor.name)
                } else {
                    format!("{name}.{} {}", constructor.name, names.join(" "))
                }
            };
            let mut inj_args = Vec::new();
            for (position, field) in constructor.fields.iter().enumerate() {
                let _ = field;
                inj_args.push(left_names[position].clone());
                if !fixed.contains(&position) {
                    inj_args.push(right_names[position].clone());
                }
            }
            let conclusion = conjunction(&equalities);
            let proof = if nonfixed.is_empty() {
                let terms: Vec<String> = constructor
                    .fields
                    .iter()
                    .map(|_| "rfl".to_owned())
                    .collect();
                format!("  exact {}", conjunction_proof(&terms))
            } else {
                let mut terms = Vec::new();
                let mut nonfixed_at = 0usize;
                for (position, _) in constructor.fields.iter().enumerate() {
                    if fixed.contains(&position) {
                        terms.push("rfl".to_owned());
                    } else {
                        terms.push(conjunction_part("h'", nonfixed_at, nonfixed.len()));
                        nonfixed_at += 1;
                    }
                }
                format!(
                    "  have h' := ({name}.{}.injEq {}).mp h\n  exact {}",
                    constructor.name,
                    inj_args.join(" "),
                    conjunction_proof(&terms)
                )
            };
            text.push_str(&format!(
                "theorem {}_{}_injective {params}{index_binders}{} (h : {} = {}) : {conclusion} := by\n{proof}\n\n",
                data.name,
                constructor.name,
                binders.join(" "),
                call(&left_names),
                call(&right_names),
            ));
            continue;
        }
        if constructor
            .fields
            .iter()
            .any(|field| field.index_var.is_some())
        {
            let built = indexed_arguments(data, name, constructor, "f", containers, named);
            let applied =
                indexed_applied_text_with_prefix(data, name, constructor, "f", containers, named);
            let equalities: Vec<String> = built
                .names
                .iter()
                .map(|argument| format!("{argument} = {argument}"))
                .collect();
            let conclusion = conjunction(&equalities);
            text.push_str(&format!(
                "theorem {}_{}_injective {params}{} (h : ({built_call} : {applied}) = ({built_call} : {applied})) : {conclusion} := by\n  rfl\n\n",
                data.name,
                constructor.name,
                built.binders.join(" "),
                built_call = built.call,
            ));
            continue;
        }
        let first = indexed_arguments(data, name, constructor, "f", containers, named);
        let second = indexed_arguments(data, name, constructor, "g", containers, named);
        let equalities: Vec<String> = first
            .names
            .iter()
            .zip(&second.names)
            .map(|(left, right)| format!("{left} = {right}"))
            .collect();
        let conclusion = conjunction(&equalities);
        let mut head = vec![first.binders.join(" "), second.binders.join(" ")];
        head.retain(|part| !part.is_empty());
        let proof = if constructor.fields.is_empty() {
            "exact True.intro".to_owned()
        } else {
            format!(
                "exact ({name}.{}.injEq {} {}).mp h",
                constructor.name,
                first.names.join(" "),
                second.names.join(" "),
            )
        };
        let applied =
            indexed_applied_text_with_prefix(data, name, constructor, "f", containers, named);
        let applied_g =
            indexed_applied_text_with_prefix(data, name, constructor, "g", containers, named);
        let has_index_vars = !constructor_index_vars(data, constructor, containers).is_empty();
        let left = if constructor.fields.is_empty() || has_index_vars {
            format!("({} : {applied})", first.call)
        } else {
            first.call.clone()
        };
        let right = if constructor.fields.is_empty() || has_index_vars {
            format!("({} : {applied_g})", second.call)
        } else {
            second.call.clone()
        };
        text.push_str(&format!(
            "theorem {}_{}_injective {params}{index_binders}{} (h : {} = {}) : {conclusion} := by\n  \
             {proof}\n\n",
            data.name,
            constructor.name,
            head.join(" "),
            left,
            right,
        ));
    }
    for (position, first) in data.constructors.iter().enumerate() {
        for second in data.constructors.iter().skip(position + 1) {
            let index_binders = indexed_binders(data, &[first, second], containers, named);
            let left = indexed_arguments(data, name, first, "f", containers, named);
            let right = indexed_arguments(data, name, second, "g", containers, named);
            let mut head = vec![left.binders.join(" "), right.binders.join(" ")];
            head.retain(|part| !part.is_empty());
            let left_index = rendered_constraint_at(data, 0, first, "f", containers, named);
            let right_index = rendered_constraint_at(data, 0, second, "g", containers, named);
            let index_type = index_sort_text_at(data, 0, containers, named);
            let proof = if data.indices.len() == 1 {
                apart_proof(data, first, second, containers, named)
            } else {
                multi_apart_proof(data, first, second, containers, named)
            };
            let mut index_premises = String::new();
            if data.indices.len() == 1 {
                index_premises.push_str(&format!(
                    "(hn : ({left_index} : {index_type}) = ({right_index} : {index_type})) "
                ));
            } else {
                let left_parts: Vec<String> = (0..data.indices.len())
                    .map(|component| {
                        format!(
                            "({} : {})",
                            rendered_constraint_at(data, component, first, "f", containers, named),
                            index_sort_text_at(data, component, containers, named)
                        )
                    })
                    .collect();
                let right_parts: Vec<String> = (0..data.indices.len())
                    .map(|component| {
                        format!(
                            "({} : {})",
                            rendered_constraint_at(data, component, second, "g", containers, named),
                            index_sort_text_at(data, component, containers, named)
                        )
                    })
                    .collect();
                for component in 0..data.indices.len() {
                    index_premises.push_str(&format!(
                        "(hn{component} : {} = {}) ",
                        left_parts[component], right_parts[component]
                    ));
                }
            }
            text.push_str(&format!(
                "theorem {}_{}_{}_apart {params}{index_binders}{} \
                 {index_premises}\
                 (h : HEq ({} : {}) ({} : {})) : False := by\n  {proof}\n\n",
                data.name,
                first.name,
                second.name,
                head.join(" "),
                left.call,
                indexed_applied_text_with_prefix(data, name, first, "f", containers, named),
                right.call,
                indexed_applied_text_with_prefix(data, name, second, "g", containers, named),
            ));
        }
    }
    text.push_str(&indexed_cases_text(data, name, containers, named));
    text
}

fn index_term_apart_proof(
    data: &ast::Data,
    index: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    left: &ast::Term,
    right: &ast::Term,
    equality: &str,
) -> Option<String> {
    let parts = |term: &ast::Term| -> Option<(&ast::Constructor, Vec<ast::Term>)> {
        match term {
            ast::Term::Var(name) => index_constructor(index, name).map(|c| (c, Vec::new())),
            ast::Term::Call(name, args) => {
                index_constructor(index, name).map(|c| (c, args.clone()))
            }
            _ => None,
        }
    };
    let (left_ctor, left_args) = parts(left)?;
    let (right_ctor, right_args) = parts(right)?;
    let position = |name: &str| {
        index
            .constructors
            .iter()
            .position(|constructor| constructor.name == name)
            .unwrap_or(0)
    };
    let render = |args: &[ast::Term]| -> Vec<String> {
        args.iter()
            .map(|arg| index_argument(&index_term_text(data, arg, containers, named)))
            .collect()
    };
    if left_ctor.name != right_ctor.name {
        let law = |a: &ast::Constructor, b: &ast::Constructor| {
            if named.contains_key(&index.name) {
                law_text(
                    named,
                    false,
                    &index.name,
                    &format!("{}_{}_apart", a.name, b.name),
                )
            } else {
                format!("{}_{}_{}_apart", index.name, a.name, b.name)
            }
        };
        let (theorem, args, equality) = if position(&left_ctor.name) < position(&right_ctor.name) {
            let mut args = render(&left_args);
            args.extend(render(&right_args));
            (law(left_ctor, right_ctor), args, equality.to_owned())
        } else {
            let mut args = render(&right_args);
            args.extend(render(&left_args));
            (
                law(right_ctor, left_ctor),
                args,
                format!("({equality}).symm"),
            )
        };
        let mut application = theorem;
        for arg in args {
            application.push(' ');
            application.push_str(&arg);
        }
        application.push(' ');
        application.push_str(&equality);
        return Some(format!("exact {application}"));
    }
    if left_ctor.fields.is_empty() || left_args.len() != right_args.len() {
        return None;
    }
    let law = if named.contains_key(&index.name) {
        law_text(
            named,
            false,
            &index.name,
            &format!("{}_injective", left_ctor.name),
        )
    } else {
        format!("{}_{}_injective", index.name, left_ctor.name)
    };
    let mut call = law;
    for arg in render(&left_args).into_iter().chain(render(&right_args)) {
        call.push(' ');
        call.push_str(&arg);
    }
    call.push(' ');
    call.push_str(&format!("({equality})"));
    for (field, (left_field, right_field)) in left_args.iter().zip(&right_args).enumerate() {
        let mut projected = format!("({call})");
        for _ in 0..field {
            projected.push_str(".2");
        }
        if field + 1 < left_args.len() {
            projected.push_str(".1");
        }
        if let Some(proof) = index_term_apart_proof(
            data,
            index,
            containers,
            named,
            left_field,
            right_field,
            &projected,
        ) {
            return Some(proof);
        }
    }
    None
}

/// The apartness proof of a multi-index family: the first structurally apart component proves it,
/// and otherwise heterogeneous equality of distinct constructors closes by cases.
fn multi_apart_proof(
    data: &ast::Data,
    first: &ast::Constructor,
    second: &ast::Constructor,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    for component in 0..data.indices.len() {
        let left = first
            .constraints
            .get(component)
            .map(|constraint| &constraint.value);
        let right = second
            .constraints
            .get(component)
            .map(|constraint| &constraint.value);
        if let Some(index) = index_sort_data_at(data, component, containers)
            && let (Some(left), Some(right)) = (left, right)
        {
            let left = substitute_field_vars(first, "f", left);
            let right = substitute_field_vars(second, "g", right);
            if let Some(proof) = index_term_apart_proof(
                data,
                index,
                containers,
                named,
                &left,
                &right,
                &format!("hn{component}"),
            ) {
                return proof;
            }
        }
    }
    "cases h".to_owned()
}

fn apart_proof(
    data: &ast::Data,
    first: &ast::Constructor,
    second: &ast::Constructor,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let left = first
        .constraints
        .first()
        .map(|constraint| substitute_field_vars(first, "f", &constraint.value));
    let right = second
        .constraints
        .first()
        .map(|constraint| substitute_field_vars(second, "g", &constraint.value));
    if let Some(index) = index_sort_data_at(data, 0, containers)
        && let (Some(left), Some(right)) = (&left, &right)
        && let Some(proof) =
            index_term_apart_proof(data, index, containers, named, left, right, "hn")
    {
        return proof;
    }
    let left_vars = constructor_index_vars(data, first, containers);
    let right_vars = constructor_index_vars(data, second, containers);
    let solved = if left_vars.is_empty() && right_vars.len() == 1 {
        let variable = &right_vars[0];
        let left_const = linear_const(
            left.as_ref()
                .expect("an indexed constructor has a constraint"),
        );
        let (coeff, constant) = linear_form(
            right
                .as_ref()
                .expect("an indexed constructor has a constraint"),
            variable,
        )
        .unwrap_or((0, 0));
        if coeff != 0 && (left_const - constant) % coeff == 0 {
            Some((variable.clone(), (left_const - constant) / coeff))
        } else {
            None
        }
    } else if right_vars.is_empty() && left_vars.len() == 1 {
        let variable = &left_vars[0];
        let right_const = linear_const(
            right
                .as_ref()
                .expect("an indexed constructor has a constraint"),
        );
        let (coeff, constant) = linear_form(
            left.as_ref()
                .expect("an indexed constructor has a constraint"),
            variable,
        )
        .unwrap_or((0, 0));
        if coeff != 0 && (right_const - constant) % coeff == 0 {
            Some((variable.clone(), (right_const - constant) / coeff))
        } else {
            None
        }
    } else if left_vars.len() == 1 && right_vars.len() == 1 && left_vars[0] == right_vars[0] {
        let variable = &left_vars[0];
        let (left_coeff, left_const) = linear_form(
            left.as_ref()
                .expect("an indexed constructor has a constraint"),
            variable,
        )
        .unwrap_or((0, 0));
        let (right_coeff, right_const) = linear_form(
            right
                .as_ref()
                .expect("an indexed constructor has a constraint"),
            variable,
        )
        .unwrap_or((0, 0));
        let coeff = left_coeff - right_coeff;
        let constant = right_const - left_const;
        if coeff != 0 && constant % coeff == 0 {
            Some((variable.clone(), constant / coeff))
        } else {
            None
        }
    } else {
        None
    };
    match solved {
        Some((variable, value)) => format!(
            "have h{variable} : {variable} = {value} := by omega\n  subst {variable}\n  \
             simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul] at h\n  cases h"
        ),
        None => "cases h".to_owned(),
    }
}

fn linear_const(term: &ast::Term) -> i64 {
    if let ast::Term::Int(value) = term {
        *value
    } else {
        0
    }
}

fn linear_form(term: &ast::Term, variable: &str) -> Option<(i64, i64)> {
    Some(match term {
        ast::Term::Int(value) => (0, *value),
        ast::Term::Var(name) if name == variable => (1, 0),
        ast::Term::Add(a, b) => {
            let (ca, ka) = linear_form(a, variable)?;
            let (cb, kb) = linear_form(b, variable)?;
            (ca + cb, ka + kb)
        }
        ast::Term::Sub(a, b) => {
            let (ca, ka) = linear_form(a, variable)?;
            let (cb, kb) = linear_form(b, variable)?;
            (ca - cb, ka - kb)
        }
        ast::Term::Mul(a, b) => match (linear_form(a, variable)?, linear_form(b, variable)?) {
            ((ca, ka), (0, kb)) => (ca * kb, ka * kb),
            ((0, ka), (cb, kb)) => (cb * ka, kb * ka),
            _ => return None,
        },
        _ => return None,
    })
}

fn indexed_cases_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let params = indexed_type_params(data, containers, named);
    let index_names: Vec<String> = (0..data.indices.len())
        .map(|component| format!("«idx{component}»"))
        .collect();
    let index_types = index_sort_texts(data, containers, named);
    let mut text = format!("theorem {}_cases {params}", data.name);
    for component in 0..data.indices.len() {
        text.push_str(&format!(
            "{{{} : {}}} ",
            index_names[component], index_types[component]
        ));
    }
    let mut family_args = data.params.clone();
    family_args.extend(
        data.value_params
            .iter()
            .map(|parameter| parameter.name.clone()),
    );
    let family = if family_args.is_empty() {
        name.to_owned()
    } else {
        format!("{name} {}", family_args.join(" "))
    };
    let mut applied = family.clone();
    for index_name in &index_names {
        applied.push(' ');
        applied.push_str(&index_argument(index_name));
    }
    text.push_str(&format!("(u : {applied}) : "));
    let mut clauses = Vec::new();
    for constructor in &data.constructors {
        let built = indexed_arguments(data, name, constructor, "f", containers, named);
        let var_types = constructor_index_var_types(data, constructor, containers, named);
        let mut binders = Vec::new();
        for (variable, index_type) in &var_types {
            binders.push(format!("({variable} : {index_type})"));
        }
        binders.extend(built.binders.clone());
        let mut equations = Vec::new();
        for (component, index_name) in index_names.iter().enumerate() {
            let constraint =
                rendered_constraint_at(data, component, constructor, "f", containers, named);
            equations.push(format!("{} = {constraint}", index_argument(index_name)));
        }
        equations.push(format!(
            "HEq u ({} : {})",
            built.call,
            indexed_applied_text_with_prefix(data, name, constructor, "f", containers, named)
        ));
        let conjunction = equations.join(" ∧ ");
        let body = if binders.is_empty() {
            format!("({conjunction})")
        } else {
            format!("(∃ {}, {conjunction})", binders.join(" "))
        };
        clauses.push(body);
    }
    text.push_str(&clauses.join(" ∨ "));
    text.push_str(" := by\n  cases u with\n");
    let last = data.constructors.len().saturating_sub(1);
    for (position, constructor) in data.constructors.iter().enumerate() {
        let built = indexed_arguments(data, name, constructor, "f", containers, named);
        let var_types = constructor_index_var_types(data, constructor, containers, named);
        let field_witnesses: Vec<String> = constructor
            .fields
            .iter()
            .enumerate()
            .zip(built.names.iter())
            .map(|((field_position, field), argument)| {
                if let Some(variable) = &field.index_var {
                    let component = constructor
                        .constraints
                        .iter()
                        .position(|constraint| {
                            let mut found = false;
                            fn contains(term: &ast::Term, name: &str, found: &mut bool) {
                                match term {
                                    ast::Term::Var(held) => {
                                        if held == name {
                                            *found = true;
                                        }
                                    }
                                    ast::Term::Add(a, b)
                                    | ast::Term::Sub(a, b)
                                    | ast::Term::Mul(a, b) => {
                                        contains(a, name, found);
                                        contains(b, name, found);
                                    }
                                    ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
                                        for arg in args {
                                            contains(arg, name, found);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            contains(&constraint.value, variable, &mut found);
                            found
                        })
                        .unwrap_or(0);
                    index_argument(&index_names[component.min(index_names.len() - 1)])
                } else {
                    let _ = field_position;
                    argument.clone()
                }
            })
            .collect();
        let mut witnesses: Vec<String> = var_types
            .iter()
            .map(|(_, _)| "_".to_owned())
            .chain(field_witnesses)
            .collect();
        let mut witness_parts = std::mem::take(&mut witnesses);
        for _ in 0..data.indices.len() {
            witness_parts.push("rfl".to_owned());
        }
        witness_parts.push("HEq.refl _".to_owned());
        let witness = if witness_parts.len() == 1 {
            witness_parts.pop().unwrap()
        } else {
            format!("⟨{}⟩", witness_parts.join(", "))
        };
        let mut proof = witness;
        if position != last {
            proof = format!("Or.inl ({proof})");
        }
        for _ in 0..position {
            proof = format!("Or.inr ({proof})");
        }
        let mut arm = format!("    | {}", constructor.name);
        for (field, argument) in constructor.fields.iter().zip(&built.names) {
            if field.index_var.is_none() {
                arm.push(' ');
                arm.push_str(argument);
            }
        }
        text.push_str(&format!("{arm} => exact {proof}\n"));
    }
    text
}

fn nested_filter_equality(
    name: &str,
    depth: usize,
    p_field: &str,
    sequence: &str,
    tag: usize,
) -> String {
    if depth <= 1 {
        return format!("{name}_Seq_filter (fun e => {p_field} e) {sequence} = {sequence}");
    }
    let variable = format!("«x{depth}_{tag}»");
    let child = nested_filter_equality(name, depth - 1, p_field, &variable, tag);
    format!(
        "{name}{}_filter (fun {variable} => {child}) {sequence} = {sequence}",
        helper_suffix(depth)
    )
}

fn indexed_principle_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let params = indexed_type_params(data, containers, named);
    let mut givens = Vec::new();
    let mut minors = Vec::new();
    let index_names: Vec<String> = (0..data.indices.len())
        .map(|component| format!("«idx{component}»"))
        .collect();
    let index_types = index_sort_texts(data, containers, named);
    for constructor in &data.constructors {
        let var_types = constructor_index_var_types(data, constructor, containers, named);
        let built = indexed_arguments(data, name, constructor, "x", containers, named);
        let mut index_args = Vec::new();
        for component in 0..data.indices.len() {
            index_args.push(rendered_constraint_at(
                data,
                component,
                constructor,
                "x",
                containers,
                named,
            ));
        }
        let mut conclusion = "P".to_owned();
        for arg in &index_args {
            conclusion.push(' ');
            conclusion.push_str(&index_argument(arg));
        }
        conclusion.push_str(&format!(
            " ({} : {})",
            built.call,
            indexed_applied_text_with_prefix(data, name, constructor, "x", containers, named)
        ));
        let mut ihs = Vec::new();
        for (position, field) in constructor.fields.iter().enumerate() {
            if field.recurs(data) {
                let mut field_indexes = Vec::new();
                for component in 0..data.indices.len() {
                    let rendered = rendered_field_index_at(
                        data,
                        component,
                        constructor,
                        field,
                        "x",
                        containers,
                        named,
                    )
                    .unwrap_or_else(|| "0".to_owned());
                    field_indexes.push(rendered);
                }
                ihs.push(format!("ih{position}"));
                let mut premise = "P".to_owned();
                for arg in &field_indexes {
                    premise.push(' ');
                    premise.push_str(&index_argument(arg));
                }
                premise.push_str(&format!(" {}", built.names[position]));
                conclusion = format!("{premise} → {conclusion}");
            } else if let Some(terms) = indexed_seq_terms(&field.sort, data, containers) {
                let mut field_indexes = Vec::new();
                let leading = data.value_params.len();
                for component in 0..data.indices.len() {
                    let rendered = terms
                        .get(leading + component)
                        .map(|term| substitute_field_vars(constructor, "x", term))
                        .map(|term| index_term_text_at(data, component, &term, containers, named))
                        .unwrap_or_else(|| "0".to_owned());
                    field_indexes.push(rendered);
                }
                let mut p_field = "P".to_owned();
                for arg in &field_indexes {
                    p_field.push(' ');
                    p_field.push_str(&index_argument(arg));
                }
                let entry = format!("e{position}");
                let value = &built.names[position];
                let depth = wrapped_indexed_leaf(&field.sort, containers)
                    .filter(|(target, _, _)| *target == &data.name)
                    .map(|(_, _, depth)| depth)
                    .unwrap_or(0);
                let declared_field =
                    declared_container_occurrence(&field.sort, &data.name, containers);
                let entries = if depth > 1 {
                    nested_filter_equality(name, depth, &p_field, value, position)
                } else if let Some((container, occurrence)) = declared_field {
                    let helper = format!("{name}_Seq");
                    declared_entries_formula(
                        data,
                        name,
                        container,
                        occurrence,
                        &helper,
                        &field_indexes,
                        &p_field,
                        value,
                        containers,
                        named,
                    )
                } else {
                    let filter = if has_indexed_seq_field(data, containers) {
                        format!("{name}_Seq_filter")
                    } else {
                        "Ledger.filter".to_owned()
                    };
                    format!("{filter} (fun {entry} => {p_field} {entry}) {value} = {value}")
                };
                ihs.push(format!("ih{position}"));
                conclusion = format!("({entries}) → {conclusion}");
            }
        }
        let mut binders = Vec::new();
        for (variable, index_type) in &var_types {
            binders.push(format!("{{{variable} : {index_type}}}"));
        }
        binders.extend(built.binders.clone());
        let given = if binders.is_empty() {
            conclusion
        } else {
            format!("∀ {}, {conclusion}", binders.join(" "))
        };
        givens.push(format!("(h_{} : {given})", constructor.name));
        let mut call_args = built.names.clone();
        call_args.extend(ihs.clone());
        let call = format!("h_{} {}", constructor.name, call_args.join(" "));
        let call = call.trim_end().to_owned();
        let all: Vec<String> = var_types
            .iter()
            .map(|(variable, _)| format!("{{{variable}}}"))
            .chain(built.names.iter().cloned())
            .chain(ihs.iter().cloned())
            .collect();
        let minor = if all.is_empty() {
            call
        } else {
            format!("(fun {} => {call})", all.join(" "))
        };
        minors.push(minor);
    }
    let mut family_args = data.params.clone();
    family_args.extend(
        data.value_params
            .iter()
            .map(|parameter| parameter.name.clone()),
    );
    let family = if family_args.is_empty() {
        name.to_owned()
    } else {
        format!("{name} {}", family_args.join(" "))
    };
    let mut motive = "{P : ".to_owned();
    for component in 0..data.indices.len() {
        motive.push_str(&format!(
            "({} : {}) → ",
            index_names[component], index_types[component]
        ));
    }
    motive.push_str(&family);
    for index_name in &index_names {
        motive.push(' ');
        motive.push_str(&index_argument(index_name));
    }
    motive.push_str(" → Prop}");
    let mut conclusion_all = String::new();
    for component in 0..data.indices.len() {
        conclusion_all.push_str(&format!(
            " ({} : {})",
            index_names[component], index_types[component]
        ));
    }
    let mut family_at = family.clone();
    for index_name in &index_names {
        family_at.push(' ');
        family_at.push_str(&index_argument(index_name));
    }
    conclusion_all.push_str(&format!(" (u : {family_at})"));
    let mut p_args = String::new();
    for index_name in &index_names {
        p_args.push(' ');
        p_args.push_str(&index_argument(index_name));
    }
    p_args.push_str(" u");
    let recursive = data.constructors.iter().any(|constructor| {
        constructor.fields.iter().any(|field| {
            field.recurs(data) || indexed_seq_terms(&field.sort, data, containers).is_some()
        })
    });
    let mut proof_lines = format!("  intro {} u\n", index_names.join(" "));
    if !recursive {
        proof_lines.push_str("  cases u with\n");
        for constructor in &data.constructors {
            let built = indexed_arguments(data, name, constructor, "x", containers, named);
            let mut args = Vec::new();
            for (position, field) in constructor.fields.iter().enumerate() {
                if let Some(variable) = &field.index_var {
                    let component = constructor
                        .constraints
                        .iter()
                        .position(|constraint| {
                            let mut found = false;
                            fn contains(term: &ast::Term, name: &str, found: &mut bool) {
                                match term {
                                    ast::Term::Var(held) => {
                                        if held == name {
                                            *found = true;
                                        }
                                    }
                                    ast::Term::Add(a, b)
                                    | ast::Term::Sub(a, b)
                                    | ast::Term::Mul(a, b) => {
                                        contains(a, name, found);
                                        contains(b, name, found);
                                    }
                                    ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
                                        for arg in args {
                                            contains(arg, name, found);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            contains(&constraint.value, variable, &mut found);
                            found
                        })
                        .unwrap_or(0);
                    args.push(index_names[component.min(index_names.len() - 1)].clone());
                } else {
                    args.push(built.names[position].clone());
                }
            }
            let mut arm = format!("    | {}", constructor.name);
            for (field, argument) in constructor.fields.iter().zip(&built.names) {
                if field.index_var.is_none() {
                    arm.push(' ');
                    arm.push_str(argument);
                }
            }
            proof_lines.push_str(&format!(
                "{arm} => exact h_{} {}\n",
                constructor.name,
                args.join(" ")
            ));
        }
    } else if has_indexed_seq_field(data, containers) {
        let depth = container_helper_depth(data, containers);
        let binder_text: String = index_names
            .iter()
            .zip(&index_types)
            .map(|(index_name, index_type)| format!("({index_name} : {index_type}) "))
            .collect();
        let p_at_indices: String = index_names
            .iter()
            .map(|index_name| format!(" {}", index_argument(index_name)))
            .collect();
        let p_field = format!("P{p_at_indices}");
        let cs: Vec<String> = (0..data.indices.len())
            .map(|component| format!("«c{component}»"))
            .collect();
        let cons_binders: String = cs.iter().map(|c| format!("{{{c}}} ")).collect();
        let mut motives = vec!["(motive_1 := P)".to_owned()];
        let declared = declared_field_occurrence(data, containers);
        let mut helper_cases = Vec::new();
        for level in 1..=depth {
            let helper = format!("{name}{}", helper_suffix(level));
            let mut helper_args = family_args.clone();
            helper_args.extend(index_names.iter().cloned());
            let helper_at = if helper_args.is_empty() {
                helper.clone()
            } else {
                format!("{helper} {}", helper_args.join(" "))
            };
            let filter = format!("{helper}_filter");
            if depth == 1
                && let Some((container, occurrence)) = declared
            {
                let equality = declared_entries_formula(
                    data,
                    name,
                    container,
                    occurrence,
                    &helper,
                    &index_names,
                    &p_field,
                    "v",
                    containers,
                    named,
                );
                motives.push(format!(
                    "(motive_{} := fun {binder_text}(v : {helper_at}) => {equality})",
                    level + 1
                ));
                helper_cases.extend(declared_helper_least_cases(
                    data,
                    name,
                    container,
                    occurrence,
                    &helper,
                    &index_types,
                    &cs,
                    containers,
                ));
            } else {
                let equality = nested_filter_equality(name, level, &p_field, "v", 0);
                motives.push(format!(
                    "(motive_{} := fun {binder_text}(v : {helper_at}) => {equality})",
                    level + 1
                ));
                let nil_minor = format!("(fun {cons_binders}=> by simp [{filter}])");
                let cons_minor = format!(
                    "(fun {cons_binders}head tail ih_head ih_tail => by\n      \
                     simp [{filter}, ih_head, ih_tail])"
                );
                helper_cases.push(nil_minor);
                helper_cases.push(cons_minor);
            }
        }
        let recursor = format!(
            "{name}.rec {} {} {} u",
            motives.join(" "),
            minors.join(" "),
            helper_cases.join(" ")
        );
        proof_lines.push_str(&format!("  exact {recursor}\n"));
    } else {
        let recursor = if data.indices.len() == 1 {
            format!("{name}.rec {} u", minors.join(" "))
        } else {
            format!("{name}.rec (motive := P) {} u", minors.join(" "))
        };
        proof_lines.push_str(&format!("  exact {recursor}\n"));
    }
    format!(
        "theorem {}_principle {params}{motive}\n  {}\n  \
         : ∀{conclusion_all}, P{p_args} := by\n{proof_lines}\n",
        data.name,
        givens.join("\n  "),
    )
}

/// The theorem one of a declared sort's four laws stands at: the declaration's own module and name,
/// or — for the sequence family, whose sort Lean declares — the prelude's, which is the one copy of
/// the four laws over `List`.
pub(crate) fn law_text(
    named: &BTreeMap<Name, String>,
    builtin: bool,
    sort: &str,
    law: &str,
) -> String {
    if builtin {
        format!("Ledger.seq_{law}")
    } else {
        format!("{}.{sort}_{law}", datatype_block(named, sort))
    }
}

/// The `Datatype` block a declared sort's names stand at: the file's own, or -- for a sort another
/// module declares -- that module's, since the emitted file imports the module and not the short
/// name a `use` line binds.
pub(crate) fn datatype_block(named: &BTreeMap<Name, String>, name: &str) -> String {
    match named
        .get(name)
        .and_then(|qualified| qualified.rsplit_once('.'))
    {
        Some((module, _)) => format!("{module}.{DATATYPES}"),
        None => DATATYPES.to_owned(),
    }
}

/// A definition by structural recursion as Lean's own `def`, with one arm per equation in the order
/// `Function::equations` reads them.
fn function_text(
    env: &mut Env,
    sorts: &mut Sorts,
    function: &ast::Function,
    named: &BTreeMap<Name, String>,
    cited: &std::collections::BTreeSet<Name>,
) -> Result<String, String> {
    // A defined predicate's arm names its parameters' relations, so they stay open names here.
    env.open_parameters(&function.params);
    let emitted = function_body(env, sorts, function, named, cited);
    env.close_parameters();
    emitted
}

/// A mutual block of definitions: Lean's `mutual … end`, each definition's own equations inside.
fn mutual_function_text(
    env: &mut Env,
    sorts: &mut Sorts,
    functions: &[ast::Function],
    named: &BTreeMap<Name, String>,
    cited: &std::collections::BTreeSet<Name>,
) -> Result<String, String> {
    let mut text = String::from("mutual\n");
    for function in functions {
        text.push_str(&function_text(env, sorts, function, named, cited)?);
    }
    text.push_str("end\n");
    Ok(text)
}

/// The Lean expression of a matched parameter's index component: its variable name when it is a
/// variable, and the written term otherwise.
fn matched_index_texts(matched: &ast::SortName) -> Vec<String> {
    match matched {
        ast::SortName::Indexed(_, _, terms) => terms
            .iter()
            .map(|term| match term {
                ast::Term::Var(name) => name.clone(),
                other => other.to_string(),
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// A match arm's synthetic index-field binders and the matched index expression each is read at:
/// Lean makes a constructor argument forced by the result index inaccessible in a pattern, so the
/// arm reads the scrutinee's own index component instead.
fn synthetic_pattern_map(
    data: &ast::Data,
    constructor: usize,
    patterns: &[ast::decl::Pattern],
    index_texts: &[String],
) -> (Vec<(Name, String)>, std::collections::BTreeSet<Name>) {
    let declared = &data.constructors[constructor];
    let mut mappings = Vec::new();
    let mut synthetic = std::collections::BTreeSet::new();
    for (pattern, field) in patterns.iter().zip(&declared.fields) {
        let ast::decl::Pattern::Name(binder) = pattern else {
            continue;
        };
        let Some(variable) = &field.index_var else {
            continue;
        };
        let component = declared
            .constraints
            .iter()
            .position(|constraint| {
                let mut found = false;
                fn contains(term: &ast::Term, name: &str, found: &mut bool) {
                    match term {
                        ast::Term::Var(held) => {
                            if held == name {
                                *found = true;
                            }
                        }
                        ast::Term::Add(a, b) | ast::Term::Sub(a, b) | ast::Term::Mul(a, b) => {
                            contains(a, name, found);
                            contains(b, name, found);
                        }
                        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
                            for arg in args {
                                contains(arg, name, found);
                            }
                        }
                        _ => {}
                    }
                }
                contains(&constraint.value, variable, &mut found);
                found
            })
            .unwrap_or(0);
        let lean = index_texts
            .get(component)
            .cloned()
            .unwrap_or_else(|| binder.clone());
        mappings.push((binder.clone(), lean));
        synthetic.insert(binder.clone());
    }
    (mappings, synthetic)
}

fn function_head_pattern(
    named: &BTreeMap<Name, String>,
    clauses: &ast::Clauses,
    constructor: &str,
    parts: Vec<String>,
) -> Result<String, String> {
    match clauses {
        ast::Clauses::Declared(data) => {
            if !data
                .constructors
                .iter()
                .any(|ctor| ctor.name == constructor)
            {
                return Err(format!(
                    "{constructor} is no constructor of {}, and an arm is written for one",
                    data.name
                ));
            }
            let base = format!(
                "{}.{}.{constructor}",
                datatype_block(named, &data.name),
                data.emitted_name()
            );
            if parts.is_empty() {
                Ok(base)
            } else {
                Ok(format!("{base} {}", parts.join(" ")))
            }
        }
        ast::Clauses::Sequence(_) => match constructor {
            "nil" => Ok("List.nil".to_owned()),
            "cons" if parts.len() == 2 => Ok(format!("List.cons {} {}", parts[0], parts[1])),
            "cons" => Ok("List.cons".to_owned()),
            other => Err(format!(
                "{other} is no constructor of the sequence, and an arm is written for one"
            )),
        },
        ast::Clauses::Product(..) => Ok(format!("({})", parts.join(", "))),
        ast::Clauses::Integer => Ok(constructor.to_owned()),
    }
}

fn declared_target_in_env(env: &Env, sort: &ast::SortName) -> Option<Name> {
    let ast::SortName::Applied(container, arguments) = sort else {
        return None;
    };
    env.datatype(container)?;
    fn leaf(sort: &ast::SortName, depth: usize) -> Option<(&Name, usize)> {
        match sort {
            ast::SortName::Indexed(name, _, _) => Some((name, depth)),
            ast::SortName::Seq(inner) => leaf(inner, depth + 1),
            ast::SortName::Applied(_, arguments) => {
                for argument in arguments {
                    if let Some(found) = leaf(argument, depth + 1) {
                        return Some(found);
                    }
                }
                None
            }
            _ => None,
        }
    }
    for argument in arguments {
        if let Some((target, 0)) = leaf(argument, 0)
            && env
                .datatype(target)
                .is_some_and(|data| data.seq_contained_in(env.datatypes().all()))
        {
            return Some(target.clone());
        }
    }
    None
}

fn function_field_pattern(
    env: &Env,
    named: &BTreeMap<Name, String>,
    sort: &ast::SortName,
    pattern: &ast::decl::Pattern,
    synthetic: &std::collections::BTreeSet<Name>,
) -> Result<String, String> {
    match pattern {
        ast::decl::Pattern::Wild => Ok("_".to_owned()),
        ast::decl::Pattern::Name(binder) => {
            if synthetic.contains(binder) {
                Ok("_".to_owned())
            } else {
                Ok(binder.clone())
            }
        }
        ast::decl::Pattern::Ctor(name, fields) => {
            let clauses = kernel::env::pattern::clauses_of(env.datatypes(), sort)
                .ok_or_else(|| format!("{name} is a constructor pattern at {sort}"))?;
            let Some(index) = clauses.position(name) else {
                return Err(format!(
                    "{name} is no constructor of {sort}, and a pattern is written for one"
                ));
            };
            let clause = clauses.clause(index);
            let mut parts = Vec::with_capacity(fields.len());
            for (written, field) in fields.iter().zip(&clause.fields) {
                let text = function_field_pattern(env, named, &field.sort, written, synthetic)?;
                let text = match written {
                    ast::decl::Pattern::Ctor(_, nested) if !nested.is_empty() => {
                        format!("({text})")
                    }
                    _ => text,
                };
                parts.push(text);
            }
            if let Some(target) = declared_target_in_env(env, sort)
                && let Some(data) = env.datatype(&target)
            {
                let base = format!(
                    "{}.{}{}",
                    datatype_block(named, &target),
                    data.emitted_name(),
                    "_Seq"
                );
                if parts.is_empty() {
                    Ok(format!("{base}.{name}"))
                } else {
                    Ok(format!("{base}.{name} {}", parts.join(" ")))
                }
            } else {
                function_head_pattern(named, &clauses, name, parts)
            }
        }
    }
}

fn function_arm_pattern(
    env: &Env,
    named: &BTreeMap<Name, String>,
    clauses: &ast::Clauses,
    constructor: &str,
    patterns: &[ast::decl::Pattern],
    synthetic: &std::collections::BTreeSet<Name>,
) -> Result<String, String> {
    let Some(index) = clauses.position(constructor) else {
        return Err(format!(
            "{constructor} is no constructor of {}, and an arm is written for one",
            clauses.name()
        ));
    };
    let clause = clauses.clause(index);
    let mut parts = Vec::with_capacity(patterns.len());
    for (written, field) in patterns.iter().zip(&clause.fields) {
        let text = function_field_pattern(env, named, &field.sort, written, synthetic)?;
        let text = match written {
            ast::decl::Pattern::Ctor(_, nested) if !nested.is_empty() => format!("({text})"),
            _ => text,
        };
        parts.push(text);
    }
    function_head_pattern(named, clauses, constructor, parts)
}

fn function_body(
    env: &Env,
    sorts: &mut Sorts,
    function: &ast::Function,
    named: &BTreeMap<Name, String>,
    cited: &std::collections::BTreeSet<Name>,
) -> Result<String, String> {
    let Some(position) = function.matched_position() else {
        return Err(format!("{} matches on no parameter", function.name));
    };
    let ast::Param::Value {
        sort: Some(matched),
        ..
    } = &function.params[position]
    else {
        return Err(format!("{} matches on no declared sort", function.name));
    };
    let Some(clauses) = env.clauses(matched) else {
        return Err(format!("{matched} is no declared sort"));
    };
    let result = function
        .result
        .as_ref()
        .map(translate::sort_name)
        .transpose()?;
    let mut collected = Collected::default();
    let mut parameters = Scope::default();
    kernel::env::bind_params(&mut parameters, &function.params, env, sorts);
    let result_sort = function
        .result
        .as_ref()
        .map(translate::sort_name)
        .transpose()?;
    let mut arms = Vec::new();
    let mut clause_bodies: Vec<(bool, String)> = Vec::new();
    let mut zero_body: Option<String> = None;
    let mut succ_equation_body: Option<String> = None;
    let index_texts = matched_index_texts(matched);
    let affine_absurd = function
        .arms
        .iter()
        .any(|arm| matches!(&arm.body, ast::Body::Term(ast::Term::Absurd)))
        && matches!(matched, ast::SortName::Indexed(_, _, terms) if terms.len() == 1)
        && match matched {
            ast::SortName::Indexed(name, _, _) => env.datatype(name).is_some_and(|data| {
                data.params.is_empty()
                    && data.value_params.is_empty()
                    && data.indices.len() == 1
                    && matches!(data.indices[0].sort, ast::SortName::Int)
            }),
            _ => false,
        };
    let mut generalized_arms: Vec<String> = Vec::new();
    for arm in &function.arms {
        let Some(clause) = clauses.position(&arm.constructor) else {
            continue;
        };
        let (local_mappings, synthetic) = match &clauses {
            ast::Clauses::Declared(data) => {
                synthetic_pattern_map(data, clause, &arm.patterns, &index_texts)
            }
            _ => (Vec::new(), std::collections::BTreeSet::new()),
        };
        if matches!(&arm.body, ast::Body::Term(ast::Term::Absurd)) {
            if affine_absurd {
                let pattern = function_arm_pattern(
                    env,
                    named,
                    &clauses,
                    &arm.constructor,
                    &arm.patterns,
                    &synthetic,
                )?;
                generalized_arms.push(format!(
                    "      | {pattern} => fun h => False.elim (by omega)"
                ));
            }
            continue;
        }
        let mut scope = parameters.clone();
        for (binder, sort_name) in kernel::env::pattern::bindings_of_arm(
            env.datatypes(),
            &clauses,
            &arm.constructor,
            &arm.patterns,
        )? {
            scope.bind(binder, translate::sort_name(&sort_name)?);
        }
        let body_arm = if clauses.integer() && !arm.binders.is_empty() {
            let matched = ast::Term::Var(function.matched.clone());
            let predecessor = ast::Term::Sub(matched.boxed(), ast::Term::Int(1).boxed());
            let ast::Body::Term(term) = &arm.body else {
                return Err(format!(
                    "{}'s {} arm is no term, and the integer's clauses carry terms",
                    function.name, arm.constructor
                ));
            };
            let formals = vec![(arm.binders[0].as_str(), &predecessor)];
            let replaced = kernel::subst::instantiate_term(
                term,
                &formals,
                &mut kernel::subst::Fresh::default(),
            )?;
            ast::Arm {
                constructor: arm.constructor.clone(),
                patterns: Vec::new(),
                binders: Vec::new(),
                body: ast::Body::Term(replaced),
            }
        } else {
            arm.clone()
        };
        let saved = sorts.refinements().to_vec();
        let entered = check::enter_arm_refinement(env, sorts, matched, clause, &arm.patterns);
        if entered
            .as_ref()
            .is_some_and(|(apartness, _, _)| apartness.is_some())
        {
            sorts.restore_refinements(saved);
            continue;
        }
        if !arm.binders.contains(&function.matched) {
            let pattern = kernel::env::pattern::arm_term(
                env.datatypes(),
                &clauses,
                &arm.constructor,
                &arm.patterns,
            )?;
            sorts.refine(function.matched.clone(), pattern);
        }
        let arm_result = result_sort
            .as_ref()
            .map(|sort| env.normalize_sort_indices(sorts, sort));
        let body = (|| -> Result<String, String> {
            match (&body_arm.body, &arm_result) {
                (ast::Body::Term(term), Some(result)) => {
                    let term = env.normalize_term(term)?;
                    let mut recorded = Recorded::default();
                    kernel::env::sort_of(&term, &scope, env, sorts, &mut recorded)?;
                    let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
                    ctx.qualify(named);
                    ctx.function_body();
                    let mut pushed = 0usize;
                    for parameter in &function.params {
                        let held = parameter.name().to_owned();
                        ctx.push_local(held.clone(), held);
                        pushed += 1;
                    }
                    for binder in &arm.binders {
                        if !synthetic.contains(binder) {
                            ctx.push_local(binder.clone(), binder.clone());
                            pushed += 1;
                        }
                    }
                    for (binder, lean) in &local_mappings {
                        ctx.push_local(binder.clone(), lean.clone());
                        pushed += 1;
                    }
                    let rendered = ctx.term(&term, result);
                    for _ in 0..pushed {
                        ctx.pop_local();
                    }
                    rendered
                }
                (ast::Body::Formula(formula), None) => {
                    let formula = env.normalize(formula)?;
                    let mut recorded = Recorded::default();
                    kernel::env::well_sorted(&formula, &scope, env, sorts, &mut recorded)?;
                    let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
                    ctx.qualify(named);
                    ctx.function_body();
                    let mut pushed = 0usize;
                    for parameter in &function.params {
                        let held = parameter.name().to_owned();
                        ctx.push_local(held.clone(), held);
                        pushed += 1;
                    }
                    for binder in &arm.binders {
                        if !synthetic.contains(binder) {
                            ctx.push_local(binder.clone(), binder.clone());
                            pushed += 1;
                        }
                    }
                    for (binder, lean) in &local_mappings {
                        ctx.push_local(binder.clone(), lean.clone());
                        pushed += 1;
                    }
                    let rendered = ctx.formula(&formula);
                    for _ in 0..pushed {
                        ctx.pop_local();
                    }
                    rendered
                }
                (ast::Body::Term(_), None) => Err(format!(
                    "{} is a defined predicate, and an arm is a term",
                    function.name
                )),
                (ast::Body::Formula(_), Some(_)) => Err(format!(
                    "{}'s arm is a statement, and its result is a sort",
                    function.name
                )),
            }
        })();
        sorts.restore_refinements(saved);
        let body = body?;
        if clauses.integer() {
            let ast::Body::Term(term) = &arm.body else {
                return Err(format!(
                    "{}'s {} arm is no term, and the integer's clauses carry terms",
                    function.name, arm.constructor
                ));
            };
            let result = result_sort
                .as_ref()
                .expect("an integer clause's arm is a term");
            if arm.binders.is_empty() {
                let zero = ast::Term::Int(0);
                let formals = vec![(function.matched.as_str(), &zero)];
                let replaced = kernel::subst::instantiate_term(
                    term,
                    &formals,
                    &mut kernel::subst::Fresh::default(),
                )?;
                zero_body = Some(arm_term(
                    &replaced,
                    &scope,
                    env,
                    sorts,
                    &mut collected,
                    named,
                    result,
                )?);
            } else {
                let prime = format!("{}'", function.matched);
                let predecessor = ast::Term::Var(prime.clone());
                let successor =
                    ast::Term::Add(predecessor.clone().boxed(), ast::Term::Int(1).boxed());
                let formals = vec![
                    (arm.binders[0].as_str(), &predecessor),
                    (function.matched.as_str(), &successor),
                ];
                let replaced = kernel::subst::instantiate_term(
                    term,
                    &formals,
                    &mut kernel::subst::Fresh::default(),
                )?;
                let mut equation_scope = scope.clone();
                equation_scope.bind(prime, translate::sort_name(&ast::SortName::Int)?);
                succ_equation_body = Some(arm_term(
                    &replaced,
                    &equation_scope,
                    env,
                    sorts,
                    &mut collected,
                    named,
                    result,
                )?);
            }
            clause_bodies.push((arm.binders.is_empty(), body.clone()));
        }
        let pattern = match &clauses {
            ast::Clauses::Integer => {
                if arm.binders.is_empty() {
                    arms.push(format!("  if {} ≤ 0 then {body} else", function.matched));
                } else {
                    arms.push(format!("  {body}"));
                }
                continue;
            }
            _ => function_arm_pattern(
                env,
                named,
                &clauses,
                &arm.constructor,
                &arm.patterns,
                &synthetic,
            )?,
        };
        if affine_absurd {
            generalized_arms.push(format!("      | {pattern} => fun _ => {body}"));
        }
        arms.push(format!("  | {pattern} => {body}"));
    }
    // The binders are written after the arms, so a relation parameter's sorts are recorded ones.
    let mut domain = Vec::new();
    let codomain;
    {
        let empty = Recorded::default();
        let mut ctx = Ctx::new(env, sorts, &empty, &mut collected);
        ctx.qualify(named);
        for param in &function.params {
            match param {
                ast::Param::Value {
                    sort: Some(sort), ..
                } => domain.push(ctx.sort(&translate::sort_name(sort)?)?),
                ast::Param::Value { sort: None, .. } => {
                    return Err(format!("{}'s parameter has no sort", function.name));
                }
                ast::Param::Predicate { name, arity } => {
                    let held = ctx
                        .collected_parameter(name)
                        .map(<[Option<kernel::sort::Sort>]>::to_vec);
                    let mut types = Vec::new();
                    for position in 0..*arity {
                        match held
                            .as_ref()
                            .and_then(|held| held.get(position).cloned().flatten())
                        {
                            Some(sort) => types.push(ctx.sort(&sort)?),
                            None => types.push(ctx.fresh_sort()?),
                        }
                    }
                    domain.push(if *arity == 0 {
                        "Prop".to_owned()
                    } else {
                        format!("{} → Prop", types.join(" → "))
                    });
                }
            }
        }
        codomain = match &result {
            Some(result) => ctx.sort(result)?,
            None => "Prop".to_owned(),
        };
    }
    let mut index_names = std::collections::BTreeMap::new();
    for param in &function.params {
        if let ast::Param::Value {
            sort: Some(sort), ..
        } = param
        {
            function_index_vars(sort, env, &mut index_names);
        }
    }
    if let Some(result) = &function.result {
        function_index_vars(result, env, &mut index_names);
    }
    let explicit: std::collections::BTreeSet<Name> = function
        .params
        .iter()
        .map(|param| param.name().to_owned())
        .collect();
    let mut rendered_indexes = Vec::new();
    {
        let empty = Recorded::default();
        let mut ctx = Ctx::new(env, sorts, &empty, &mut collected);
        ctx.qualify(named);
        for (name, sort) in index_names {
            if explicit.contains(&name) {
                continue;
            }
            let sort_text = ctx.sort(&translate::sort_name(&sort)?)?;
            rendered_indexes.push((name, sort_text));
        }
    }
    let binders: Vec<String> = collected
        .types()
        .iter()
        .map(|index| format!("α{index} : Type"))
        .collect();
    let relation = relation_decrease(env, function, named, &domain)?;
    let mut text = String::new();
    if let Some((instance, _)) = &relation {
        text.push_str(instance);
    }
    text.push_str(&format!("def {}", function.name));
    if !binders.is_empty() {
        text.push_str(&format!(" {{{}}}", binders.join("} {")));
    }
    for (name, sort_text) in rendered_indexes {
        text.push_str(&format!(" {{{name} : {sort_text}}}"));
    }
    for (param, sort) in function.params.iter().zip(&domain) {
        text.push_str(&format!(" ({} : {sort})", param.name()));
    }
    if clauses.integer() {
        text.push_str(&format!(" : {codomain} :=\n"));
        for arm in arms {
            text.push_str(&arm);
            text.push('\n');
        }
        if let Some((_, termination)) = &relation {
            text.push_str(termination);
        } else {
            text.push_str(&termination_text(env, sorts, function, named)?);
        }
        text.push_str(&equation_text(
            function,
            &binders,
            &domain,
            &clause_bodies,
            succ_equation_body.as_deref(),
            zero_body.as_deref(),
        )?);
        return Ok(text);
    }
    if affine_absurd {
        let ast::SortName::Indexed(name, _, _) = matched else {
            return Err(format!(
                "{} matches on an affine absurd arm at no indexed sort",
                function.name
            ));
        };
        let data = env
            .datatype(name)
            .ok_or_else(|| format!("{name} is no declared sort"))?;
        let target = index_texts
            .first()
            .cloned()
            .unwrap_or_else(|| "0".to_owned());
        let index = "«match.idx»";
        let family = format!(
            "{}.{} {index}",
            datatype_block(named, &data.name),
            data.emitted_name()
        );
        text.push_str(&format!(
            " : {codomain} :=\n  let «match.aux» ({index} : ℤ) (s' : {family}) : \
             {index} = ({target}) → {codomain} :=\n    match s' with\n"
        ));
        for arm in &generalized_arms {
            text.push_str(arm);
            text.push('\n');
        }
        text.push_str(&format!(
            "  «match.aux» ({target}) {} rfl\n",
            function.matched
        ));
    } else if arms.is_empty() {
        text.push_str(&format!(
            " : {codomain} :=\n  nomatch {}\n",
            function.matched
        ));
    } else {
        text.push_str(&format!(
            " : {codomain} :=\n  match {} with\n",
            function.matched
        ));
        for arm in arms {
            text.push_str(&arm);
            text.push('\n');
        }
    }
    if let Some((_, termination)) = &relation {
        text.push_str(termination);
    } else if let Some(ast::Decreasing::Measure(_)) = &function.decreasing {
        text.push_str(&termination_text(env, sorts, function, named)?);
    }
    text.push('\n');
    if cited.contains(&function.name) && matches!(env.size_shape(&function.name), Some(Ok(_))) {
        text.push_str(&size_nonnegative_text(
            function,
            &clauses,
            &binders,
            &domain,
            &function.arms,
        ));
        text.push('\n');
    }
    if function.name == "Nth" {
        text.push_str(
            "@[simp] theorem Nth_eq_seq_nth {α : Type} (d : α) (xs : List α) (k : ℤ) :\n\
             \x20   Nth xs k d = Ledger.seq_nth xs k d := by\n\
             \x20 induction xs generalizing k with\n\
             \x20 | nil => rfl\n\
             \x20 | cons x xs ih =>\n\
             \x20   simp only [Nth, Ledger.seq_nth]\n\
             \x20   split_ifs with h\n\
             \x20   · rfl\n\
             \x20   · exact ih (k - 1)\n\n",
        );
    }
    Ok(text)
}

/// The relation the tree emits for a declared relation, as the ``WellFounded`` instance and the
/// induction rule both name it: inside the module that declares it, under the block its declaration
/// is written in.
pub(crate) fn relation_constant(named: &BTreeMap<Name, String>, name: &str) -> String {
    let spelled = named.get(name).cloned().unwrap_or_else(|| name.to_owned());
    let short = spelled.rsplit('.').next().unwrap_or(&spelled).to_owned();
    format!("{}.{short}", datatype_block(named, name))
}

/// The prelude theorem that turns a first-order minimal-element statement into Lean's
/// `WellFounded`: the prelude's one bridge, chosen by whether the tree's set formers are
/// definitions, so the instance a recursion emits and the induction a proof emits stand on one fact.
pub(crate) fn minimal_bridge(env: &Env) -> &'static str {
    if kernel::env::SET_FORMERS
        .iter()
        .any(|name| env.defines(name))
    {
        "Ledger.wellFounded_of_minimal_set"
    } else {
        "Ledger.wellFounded_of_minimal"
    }
}

/// The `WellFoundedRelation` instance and the `termination_by`/`decreasing_by` text a definition that
/// descends on a stated relation emits: the instance is the relation paired with the checked
/// well-foundedness lemma, and each clause's introduction theorem closes Lean's decrease obligation.
fn relation_decrease(
    env: &Env,
    function: &ast::Function,
    named: &BTreeMap<Name, String>,
    domain: &[String],
) -> Result<Option<(String, String)>, String> {
    let Some(ast::Decreasing::Relation(relation)) = &function.decreasing else {
        return Ok(None);
    };
    let position = function
        .matched_position()
        .ok_or_else(|| format!("{} matches on no parameter", function.name))?;
    let matched_type = domain
        .get(position)
        .ok_or_else(|| format!("{} matches on no parameter", function.name))?
        .clone();
    let name = &relation.relation;
    let relation_ref = relation_constant(named, name);
    let wf_ref = named
        .get(&relation.well_founded)
        .cloned()
        .unwrap_or_else(|| relation.well_founded.clone());
    let minimal = minimal_bridge(env);
    let instance = format!(
        "private instance (priority := high) {}_well_founded : WellFoundedRelation {matched_type} :=\n  \
         ⟨{relation_ref}, {minimal} (R := {relation_ref}) {wf_ref}⟩\n",
        function.name
    );
    let mut tactics = Vec::new();
    for fact in env.relations().clause_facts(name) {
        let spelled = named.get(&fact).cloned().unwrap_or_else(|| fact.clone());
        let short = spelled.rsplit('.').next().unwrap_or(&spelled).to_owned();
        let theorem = format!("{}.{short}", datatype_block(named, name));
        tactics.push(format!(
            "(apply {theorem} <;> (first | assumption | omega | ring))"
        ));
    }
    tactics.push("assumption".to_owned());
    let matched = function.params[position].name();
    let termination = format!(
        "termination_by (fun x : {matched_type} => x) {matched}\ndecreasing_by\n  all_goals \
         (first | {})\n",
        tactics.join(" | ")
    );
    Ok(Some((instance, termination)))
}

/// The measure a definition descends on, as Lean.s own termination.
fn termination_text(
    env: &Env,
    sorts: &mut Sorts,
    function: &ast::Function,
    named: &BTreeMap<Name, String>,
) -> Result<String, String> {
    let Some(ast::Decreasing::Measure(measure)) = &function.decreasing else {
        return Err(format!(
            "{} matches on the integer and states no measure to descend on",
            function.name
        ));
    };
    let mut recorded = Recorded::default();
    let mut scope = Scope::default();
    kernel::env::bind_params(&mut scope, &function.params, env, sorts);
    let mut components = Vec::with_capacity(measure.components.len());
    for component in &measure.components {
        kernel::env::sort_of(component, &scope, env, sorts, &mut recorded)?;
        let mut collected = Collected::default();
        let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
        ctx.qualify(named);
        components.push(ctx.term(component, &kernel::sort::Sort::Int)?);
    }
    if measure.single() {
        let measured = &components[0];
        // A declared-sort measure: `omega` reads the sizes as the `Nat` side of their `toNat`.
        if let Some(cited) = measured_size(env, measure) {
            let spelled = named.get(&cited).cloned().unwrap_or(cited);
            return Ok(format!(
                "termination_by ({measured}).toNat\ndecreasing_by all_goals (first | omega | \
                 (dsimp only [{spelled}]; ledger_sizes {spelled}_nonneg))\n"
            ));
        }
        return Ok(format!(
            "termination_by ({measured}).toNat\ndecreasing_by all_goals (first | omega | \
             (rw [Int.toNat_lt_toNat (by omega)]; omega))\n"
        ));
    }
    let tuple: Vec<String> = components
        .iter()
        .map(|component| format!("({component}).toNat"))
        .collect();
    let sizes: Vec<Name> = measured_sizes(env, measure).into_iter().flatten().collect();
    if sizes.is_empty() {
        return Ok(format!(
            "termination_by ({tuple})\ndecreasing_by all_goals (first | (simp_wf; omega) | \
             (simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega))\n",
            tuple = tuple.join(", ")
        ));
    }
    let mut tactics = vec![
        "(simp_wf; omega)".to_owned(),
        "(simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega)".to_owned(),
    ];
    let spelled: Vec<String> = sizes
        .iter()
        .map(|name| named.get(name).cloned().unwrap_or_else(|| name.clone()))
        .collect();
    let unfolded = spelled.join(", ");
    let mut alternatives = Vec::new();
    for name in &spelled {
        alternatives.push(format!("ledger_sizes {name}_nonneg"));
    }
    tactics.push(format!(
        "(simp_wf; dsimp only [{unfolded}]; ((try split_ifs) <;> (first | {} | omega)))",
        alternatives.join(" | ")
    ));
    Ok(format!(
        "termination_by ({tuple})\ndecreasing_by all_goals (first | {})\n",
        tactics.join(" | "),
        tuple = tuple.join(", ")
    ))
}

/// The definition a measure descends on by its value, when it descends on one: the name the measure's
/// one component applies, with a definition's shape behind it.
fn measured_size(env: &Env, measure: &ast::Measure) -> Option<Name> {
    let ast::Term::Call(name, args) = measure.component()? else {
        return None;
    };
    let [ast::Term::Var(_)] = args.as_slice() else {
        return None;
    };
    env.size_shape(name)?.ok().map(|shape| shape.name)
}

/// The declared-sort sizes a measure's components name, one entry per position.
fn measured_sizes(env: &Env, measure: &ast::Measure) -> Vec<Option<Name>> {
    measure
        .components
        .iter()
        .map(|component| {
            let ast::Term::Call(name, args) = component else {
                return None;
            };
            let [ast::Term::Var(_)] = args.as_slice() else {
                return None;
            };
            env.size_shape(name)?.ok().map(|shape| shape.name)
        })
        .collect()
}

/// The theorem a definition a measure descends on states beside its equations: every value of the
/// sort is nonnegative, which is what makes the measure Lean's `Nat` side of one. The induction is the
/// sort's own, and each arm's body is the nonnegative sum the kernel read it as.
fn size_nonnegative_text(
    function: &ast::Function,
    clauses: &ast::Clauses,
    binders: &[String],
    domain: &[String],
    arms: &[ast::Arm],
) -> String {
    let name = function.name.as_str();
    let Some(model) = function.params.first() else {
        return String::new();
    };
    let parameter = model.name();
    let Some(sort) = domain.first() else {
        return String::new();
    };
    let ast::Clauses::Declared(data) = clauses else {
        return String::new();
    };
    let mut text = format!("theorem {name}_nonneg ");
    if !binders.is_empty() {
        text.push_str(&format!("{{{}}} ", binders.join("} {")));
    }
    text.push_str(&format!(
        "({parameter} : {sort}) : 0 ≤ {name} {parameter} := by\n"
    ));
    text.push_str(&format!("  induction {parameter} with\n"));
    for (index, constructor) in data.constructors.iter().enumerate() {
        let Some(arm) = arms.iter().find(|arm| arm.constructor == constructor.name) else {
            continue;
        };
        let mut pattern = format!("  | {}", constructor.name);
        for (position, binder) in arm.binders.iter().enumerate() {
            pattern.push(' ');
            pattern.push_str(binder);
            if clauses.recurs(index, position) {
                pattern.push_str(&format!(" ih_{binder}"));
            }
        }
        text.push_str(&pattern);
        let conditional = arm.body.to_string().contains("cond(");
        if conditional {
            text.push_str(&format!(" => simp only [{name}]; split_ifs <;> omega\n"));
        } else {
            text.push_str(&format!(" => simp only [{name}]; omega\n"));
        }
    }
    text
}

/// One arm's body as Lean text, at the scope the declaration's parameters and the arm's binders set.
fn arm_term(
    term: &ast::Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    collected: &mut Collected,
    named: &BTreeMap<Name, String>,
    result: &kernel::sort::Sort,
) -> Result<String, String> {
    let term = env.normalize_term(term)?;
    let mut recorded = Recorded::default();
    kernel::env::sort_of(&term, scope, env, sorts, &mut recorded)?;
    let mut ctx = Ctx::new(env, sorts, &recorded, collected);
    ctx.qualify(named);
    ctx.function_body();
    ctx.term(&term, result)
}

/// The equations a definition that states a measure emits beside its `def`: `@[simp]` theorems for
/// the `nonpos` clause, the `succ` clause at `0 < k` and at `k' + 1`, and the `nonpos` clause at the
/// literal zero. They are the rules each emitted step re-reads a reduced statement through.
fn equation_text(
    function: &ast::Function,
    binders: &[String],
    domain: &[String],
    clause_bodies: &[(bool, String)],
    succ_equation_body: Option<&str>,
    zero_body: Option<&str>,
) -> Result<String, String> {
    let name = function.name.as_str();
    let matched = function.matched.as_str();
    let prime = format!("{matched}'");
    let params: String = function
        .params
        .iter()
        .zip(domain)
        .map(|(param, sort)| format!(" ({} : {sort})", param.name()))
        .collect();
    let primed_params: String = function
        .params
        .iter()
        .zip(domain)
        .map(|(param, sort)| {
            if param.name() == matched {
                format!(" ({prime} : {sort})")
            } else {
                format!(" ({} : {sort})", param.name())
            }
        })
        .collect();
    let typed: String = if binders.is_empty() {
        String::new()
    } else {
        format!(" {{{}}}", binders.join("} {"))
    };
    let args: Vec<String> = function
        .params
        .iter()
        .map(|param| param.name().to_owned())
        .collect();
    let applied = format!("{name} {}", args.join(" "));
    let primed_args: Vec<String> = function
        .params
        .iter()
        .map(|param| {
            if param.name() == matched {
                format!("({prime} + 1)")
            } else {
                param.name().to_owned()
            }
        })
        .collect();
    let primed_applied = format!("{name} {}", primed_args.join(" "));
    let nonpos = clause_bodies
        .iter()
        .find(|(is_nonpos, _)| *is_nonpos)
        .map(|(_, body)| body.as_str())
        .ok_or_else(|| format!("{name} writes no {NONPOSITIVE} arm"))?;
    let succ = succ_equation_body.ok_or_else(|| format!("{name} writes no {SUCCESSOR} arm"))?;
    let else_body = clause_bodies
        .iter()
        .find(|(is_nonpos, _)| !*is_nonpos)
        .map(|(_, body)| body.as_str())
        .ok_or_else(|| format!("{name} writes no {SUCCESSOR} arm"))?;
    let mut text = format!(
        "@[simp] theorem {name}_eq_{NONPOSITIVE}{typed}{params} (h_{matched} : {matched} ≤ 0) : \
         {applied} = {nonpos} := by\n  rw [{name}.eq_1]\n  rw [if_pos h_{matched}]\n\n"
    );
    text.push_str(&format!(
        "@[simp] theorem {name}_eq_{SUCCESSOR}_pos{typed}{params} (h_{matched} : 0 < {matched}) : \
         {applied} = {else_body} := by\n  rw [{name}.eq_1]\n  rw [if_neg (by omega)]\n\n"
    ));
    text.push_str(&format!(
        "@[simp] theorem {name}_eq_{SUCCESSOR}{typed}{primed_params} (h_{prime} : 0 ≤ {prime}) : \
         {primed_applied} = {succ} := by\n  rw [{name}.eq_1]\n  \
         rw [if_neg (by omega)]\n  all_goals simp\n\n"
    ));
    if let Some(zero) = zero_body {
        let at_zero: Vec<String> = function
            .params
            .iter()
            .map(|param| {
                if param.name() == matched {
                    "(0 : ℤ)".to_owned()
                } else {
                    param.name().to_owned()
                }
            })
            .collect();
        let kept: String = function
            .params
            .iter()
            .zip(domain)
            .filter(|(param, _)| param.name() != matched)
            .map(|(param, sort)| format!(" ({} : {sort})", param.name()))
            .collect();
        let call = at_zero.join(" ");
        text.push_str(&format!(
            "@[simp] theorem {name}_eq_zero{typed}{kept} : {name} {call} = {zero} := by\n  \
             exact {name}_eq_{NONPOSITIVE} {call} (by omega)\n\n"
        ));
    }
    Ok(text)
}

/// The case split: every element is one constructor applied to its fields, so `cases u` with `Or.inl`
/// and `rfl` closes it at each clause.
fn cases_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    let sort = applied_text(name, data);
    let mut text = format!("theorem {}_cases ", data.name);
    if !data.params.is_empty() {
        text.push_str(&format!("{{{} : Type}} ", data.params.join(" ")));
    }
    for parameter in &data.value_params {
        text.push_str(&format!(
            "{{{} : {}}} ",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    text.push_str(&format!("(u : {sort}) : "));
    let last = data.constructors.len().saturating_sub(1);
    let mut clauses = Vec::new();
    for constructor in &data.constructors {
        let built = arguments(data, name, constructor, "f", containers, named);
        let equation = format!("u = {}", built.call);
        // A clause of fields is one disjunct, so it is in parentheses.
        clauses.push(if built.binders.is_empty() {
            equation
        } else {
            format!("(∃ {}, {equation})", built.binders.join(" "))
        });
    }
    text.push_str(&clauses.join(" ∨ "));
    text.push_str(" := by\n  cases u with\n");
    for (index, constructor) in data.constructors.iter().enumerate() {
        let built = arguments(data, name, constructor, "f", containers, named);
        let mut proof = if built.names.is_empty() {
            "rfl".to_owned()
        } else {
            format!("⟨{}, rfl⟩", built.names.join(", "))
        };
        if index != last {
            proof = format!("Or.inl {proof}");
        }
        for _ in 0..index {
            proof = format!("Or.inr ({proof})");
        }
        let mut arm = format!("    | {}", constructor.name);
        for name in &built.names {
            arm.push(' ');
            arm.push_str(name);
        }
        text.push_str(&format!("{arm} => exact {proof}\n"));
    }
    text.push('\n');
    text
}

/// The principle: Lean's recursor at the motive `P`, one given per constructor, so the theorem's
/// statement is `X.rec`'s own type — and per container level of a nested field, one auxiliary motive.
fn principle_text(
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    power_set: bool,
) -> String {
    if data.indexed() {
        return indexed_principle_text(data, name, containers, named);
    }
    let sort = applied_text(name, data);
    let mut text = format!("theorem {}_principle ", data.name);
    if !data.params.is_empty() {
        text.push_str(&format!("{{{} : Type}} ", data.params.join(" ")));
    }
    for parameter in &data.value_params {
        text.push_str(&format!(
            "{{{} : {}}} ",
            parameter.name,
            value_param_sort_text(data, parameter, containers, named)
        ));
    }
    text.push_str(&format!("{{P : {sort} → Prop}}"));
    let mut givens = Vec::new();
    let mut cases = Vec::new();
    for constructor in &data.constructors {
        let mut binders = Vec::new();
        let mut premises = Vec::new();
        let mut names = Vec::new();
        let mut ihs = Vec::new();
        for (position, field) in constructor.fields.iter().enumerate() {
            let argument = format!("x{position}");
            binders.push(format!(
                "({argument} : {})",
                field_type(data, name, field, containers, named)
            ));
            if field.recurs(data) {
                premises.push(format!("P {argument}"));
                ihs.push(format!("ih{position}"));
            } else if let Some(nesting) = field
                .recursion_with(data, containers)
                .filter(|nesting| nesting.has_container())
            {
                premises.push(entries_text(
                    &nesting.root,
                    &argument,
                    0,
                    data,
                    name,
                    containers,
                    named,
                    power_set,
                ));
                ihs.push(format!("ih{position}"));
            }
            names.push(argument);
        }
        let applied = if names.is_empty() {
            format!("{name}.{}", constructor.name)
        } else {
            format!("{name}.{} {}", constructor.name, names.join(" "))
        };
        let mut conclusion = format!("P ({applied})");
        for premise in premises.iter().rev() {
            let premise = if premise.starts_with('∀') {
                format!("({premise})")
            } else {
                premise.clone()
            };
            conclusion = format!("{premise} → {conclusion}");
        }
        givens.push(format!(
            "(h_{} : {})",
            constructor.name,
            if binders.is_empty() {
                conclusion
            } else {
                format!("∀ {}, {conclusion}", binders.join(" "))
            }
        ));
        let mut all = names.clone();
        all.extend(ihs.iter().cloned());
        cases.push(if all.is_empty() {
            format!("h_{}", constructor.name)
        } else {
            format!(
                "(fun {} => h_{} {})",
                all.join(" "),
                constructor.name,
                all.join(" ")
            )
        });
    }
    let auxiliaries = auxiliaries(data, containers);
    if auxiliaries.is_empty() {
        text.push_str(&format!(
            " {} : ∀ u, P u := by\n  exact {name}.rec {}\n\n",
            givens.join(" "),
            cases.join(" ")
        ));
        return text;
    }
    let mut motives = Vec::new();
    let mut nested_givens = Vec::new();
    for (index, (container, node)) in auxiliaries.iter().enumerate() {
        let variable = format!("v{index}");
        motives.push(format!(
            "(motive_{} := fun {variable} => {})",
            index + 2,
            entries_text(
                node,
                &variable,
                index + 1,
                data,
                name,
                containers,
                named,
                power_set,
            )
        ));
        match container {
            ast::SortName::Seq(_) => {
                nested_givens.push("(by simp [Ledger.filter])".to_owned());
                // The container's own induction: the head is accepted and the tail is the given.
                nested_givens.push(
                    "(fun head tail ih_head ih_tail => by\n      \
                     simp only [Ledger.filter] at ih_head ih_tail ⊢\n      \
                     rw [List.filter_cons_of_pos (by simpa using ih_head), ih_tail])"
                        .to_owned(),
                );
            }
            ast::SortName::Applied(container_name, _) => {
                if let Some(declaration) = containers.get(container_name) {
                    let recursive_positions: Vec<usize> = match node {
                        ast::decl::Nest::Container { positions, .. } => {
                            positions.iter().map(|(position, _)| *position).collect()
                        }
                        _ => Vec::new(),
                    };
                    for (constructor_index, constructor) in
                        declaration.constructors.iter().enumerate()
                    {
                        nested_givens.push(container_given(
                            constructor_index,
                            constructor,
                            declaration,
                            &recursive_positions,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    text.push_str(&format!(
        " {} : ∀ u, P u := by\n  intro u\n  refine {name}.rec {} {} {} u\n\n",
        givens.join(" "),
        motives.join(" "),
        cases.join(" "),
        nested_givens.join(" ")
    ));
    text
}

/// One clause of a declared container's auxiliary motive: the constructor is accepted when its
/// entries satisfy the inner predicate and its recursive container fields lie in the set, which is
/// the container's own induction step at the field.
#[allow(clippy::too_many_arguments)]
fn container_given(
    constructor_index: usize,
    constructor: &ast::Constructor,
    declaration: &ast::Data,
    recursive_positions: &[usize],
) -> String {
    let selector = clause_selector(constructor_index, declaration.constructors.len());
    let mut field_names = Vec::new();
    let mut ih_names = Vec::new();
    let mut arguments_text = Vec::new();
    let mut conditions = Vec::new();
    for (position, field) in constructor.fields.iter().enumerate() {
        let name = format!("b{position}");
        field_names.push(name.clone());
        arguments_text.push(name.clone());
        arguments_text.push("(by simp)".to_owned());
        if field
            .payload(declaration)
            .is_some_and(|param| recursive_positions.contains(&param))
        {
            let ih = format!("i{position}");
            ih_names.push(ih.clone());
            conditions.push(ih);
        } else if field.recurs(declaration) {
            let ih = format!("i{position}");
            ih_names.push(ih.clone());
            conditions.push(format!("({ih} S hS hclosed)"));
        }
    }
    let body = if conditions.is_empty() {
        format!("hclosed{selector}")
    } else {
        format!(
            "hclosed{selector} {} {}",
            arguments_text.join(" "),
            conditions.join(" ")
        )
    };
    let proof = format!("by intro S hS hclosed; exact {body}");
    if field_names.is_empty() && ih_names.is_empty() {
        format!("({proof})")
    } else {
        let mut all = field_names.clone();
        all.extend(ih_names.iter().cloned());
        format!("(fun {} => {proof})", all.join(" "))
    }
}

fn clause_selector(index: usize, count: usize) -> String {
    if index + 1 == count {
        return ".2".repeat(count.saturating_sub(1));
    }
    format!("{}.1", ".2".repeat(index))
}

/// Every container level a nested field adds, outermost first and once per sort, in Lean recursor
/// order: each field's containers from the field inward, carrying its suffix chain — the predicate
/// its auxiliary motive states.
fn auxiliaries(
    data: &ast::Data,
    containers: &BTreeMap<Name, ast::Data>,
) -> Vec<(ast::SortName, ast::decl::Nest)> {
    fn walk(node: &ast::decl::Nest, held: &mut Vec<(ast::SortName, ast::decl::Nest)>) {
        match node {
            ast::decl::Nest::Leaf { .. } => {}
            ast::decl::Nest::Seq { sort, inner } => {
                if !held.iter().any(|(held, _)| held == sort) {
                    held.push((sort.clone(), node.clone()));
                }
                walk(inner, held);
            }
            ast::decl::Nest::Container { sort, positions } => {
                if !held.iter().any(|(held, _)| held == sort) {
                    held.push((sort.clone(), node.clone()));
                }
                for (_, child) in positions {
                    walk(child, held);
                }
            }
        }
    }
    let mut held = Vec::new();
    for constructor in &data.constructors {
        for field in &constructor.fields {
            let Some(nesting) = field
                .recursion_with(data, containers)
                .filter(|nesting| nesting.has_container())
            else {
                continue;
            };
            walk(&nesting.root, &mut held);
        }
    }
    held
}

/// A container field's sort with the container's parameters instantiated at the application's
/// arguments: `A` in `Two(A, B)` at `Two(Tree(A), A)` is `Tree(A)`, and `B` is `A`.
fn instantiated_container_sort(
    declaration: &ast::Data,
    arguments: &[ast::SortName],
    field: &ast::Field,
) -> ast::SortName {
    fn substitute(
        sort: &ast::SortName,
        declaration: &ast::Data,
        arguments: &[ast::SortName],
    ) -> ast::SortName {
        use ast::SortName;
        match sort {
            SortName::Opaque(name) => declaration
                .params
                .iter()
                .position(|param| param == name)
                .and_then(|position| arguments.get(position).cloned())
                .unwrap_or_else(|| sort.clone()),
            SortName::Seq(inner) => {
                SortName::Seq(Box::new(substitute(inner, declaration, arguments)))
            }
            SortName::Set(inner) => {
                SortName::Set(Box::new(substitute(inner, declaration, arguments)))
            }
            SortName::Product(left, right) => SortName::Product(
                Box::new(substitute(left, declaration, arguments)),
                Box::new(substitute(right, declaration, arguments)),
            ),
            SortName::Applied(name, args) => SortName::Applied(
                name.clone(),
                args.iter()
                    .map(|argument| substitute(argument, declaration, arguments))
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    if !field.arguments.is_empty()
        && let ast::SortName::Opaque(head) = &field.sort
    {
        let arguments = field
            .arguments
            .iter()
            .map(|argument| {
                declaration
                    .params
                    .iter()
                    .position(|param| param == argument)
                    .and_then(|position| arguments.get(position).cloned())
                    .unwrap_or_else(|| ast::SortName::Opaque(argument.clone()))
            })
            .collect();
        return ast::SortName::Applied(head.clone(), arguments);
    }
    substitute(&field.sort, declaration, arguments)
}

/// A field sort inside a container at the outer declaration's parameters: the outer sort's own
/// parameter is its type variable, and every other sort is read as the outer declaration reads it.
fn container_field_sort_text(
    data: &ast::Data,
    name: &str,
    sort: &ast::SortName,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
) -> String {
    match sort {
        ast::SortName::Opaque(param) if data.params.contains(param) => param.clone(),
        ast::SortName::Opaque(sort) => type_head(sort, containers, named),
        other => nested_type(data, name, other, containers, named),
    }
}

/// "Every entry of `variable` satisfies the motive": a sequence's entries are its filter; a
/// declared container's are the least set its constructors generate under the inner predicate,
/// which is the container's own induction at the field.
#[allow(clippy::too_many_arguments)]
fn entries_text(
    node: &ast::decl::Nest,
    variable: &str,
    depth: usize,
    data: &ast::Data,
    name: &str,
    containers: &BTreeMap<Name, ast::Data>,
    named: &BTreeMap<Name, String>,
    power_set: bool,
) -> String {
    match node {
        ast::decl::Nest::Leaf { .. } => format!("P {variable}"),
        ast::decl::Nest::Seq { inner, .. } => {
            let entry = format!("e{depth}");
            format!(
                "Ledger.filter {variable} (fun {entry} => {}) = {variable}",
                entries_text(
                    inner,
                    &entry,
                    depth + 1,
                    data,
                    name,
                    containers,
                    named,
                    power_set,
                )
            )
        }
        ast::decl::Nest::Container {
            sort: ast::SortName::Applied(container_name, arguments),
            positions,
        } => {
            let Some(declaration) = containers.get(container_name) else {
                return format!("P {variable}");
            };
            let rendered: Vec<String> = arguments
                .iter()
                .map(|argument| {
                    let text = nested_type(data, name, argument, containers, named);
                    if text.contains(' ') {
                        format!("({text})")
                    } else {
                        text
                    }
                })
                .collect();
            let container_head = type_head(container_name, containers, named);
            let container_type = if rendered.is_empty() {
                container_head.clone()
            } else {
                format!("{container_head} {}", rendered.join(" "))
            };
            let mut clauses = Vec::new();
            for constructor in &declaration.constructors {
                let mut conditions = Vec::new();
                let mut binders = Vec::new();
                for (position, field) in constructor.fields.iter().enumerate() {
                    let instance_sort = instantiated_container_sort(declaration, arguments, field);
                    let field_type_text = if field.recurs(declaration) {
                        container_type.clone()
                    } else {
                        container_field_sort_text(data, name, &instance_sort, containers, named)
                    };
                    binders.push(format!(
                        "∀ b{position}, b{position} ∈ (Set.univ : Set ({field_type_text})) → "
                    ));
                    if let Some((_, child)) = field
                        .payload(declaration)
                        .and_then(|param| positions.iter().find(|(held, _)| *held == param))
                    {
                        conditions.push(entries_text(
                            child,
                            &format!("b{position}"),
                            depth + 1,
                            data,
                            name,
                            containers,
                            named,
                            power_set,
                        ));
                    } else if field.recurs(declaration) {
                        conditions.push(format!("b{position} ∈ S"));
                    }
                }
                let constructor_term = if constructor.fields.is_empty() {
                    format!("{container_head}.{}", constructor.name)
                } else {
                    let names: Vec<String> = (0..constructor.fields.len())
                        .map(|p| format!("b{p}"))
                        .collect();
                    format!("{container_head}.{} {}", constructor.name, names.join(" "))
                };
                let conclusion = format!("{constructor_term} ∈ S");
                let mut clause = conditions.iter().rev().fold(conclusion, |held, condition| {
                    format!("({condition}) → ({held})")
                });
                for binder in binders.iter().rev() {
                    clause = format!("{binder}({clause})");
                }
                clauses.push(format!("({clause})"));
            }
            let closed = right_conjunction(&clauses);
            let subsets = if power_set {
                format!(
                    "{{S ∈ (Set.univ : Set (Set _)) | ∀ x, x ∈ S → (x ∈ (Set.univ : Set ({container_type})))}}"
                )
            } else {
                format!("𝒫 (Set.univ : Set ({container_type}))")
            };
            format!("∀ S, S ∈ {subsets} → (({closed}) → {variable} ∈ S)")
        }
        ast::decl::Nest::Container { .. } => format!("P {variable}"),
    }
}

fn right_conjunction(clauses: &[String]) -> String {
    match clauses {
        [] => "True".to_owned(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("{first} ∧ {}", right_conjunction(rest)),
    }
}

/// The clauses as one right-nested conjunction, which is the shape `injEq` states.
fn conjunction(clauses: &[String]) -> String {
    match clauses {
        [] => "True".to_owned(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("{first} ∧ {}", conjunction(rest)),
    }
}

fn symbol_text(
    env: &Env,
    sorts: &mut Sorts,
    symbol: &Symbol,
    read: &Read,
    backing: Option<&Resolution>,
) -> Result<String, String> {
    let mut collected = Collected::default();
    let signature = translate_signature(
        env,
        sorts,
        &mut collected,
        &symbol.arguments,
        Some(&symbol.result),
    )?;
    Ok(declaration_text(read, &symbol.name, &signature, backing))
}

/// The predicate's Lean declaration, or nothing when Lean already defines the relation: the
/// statements then name Lean's own constant and the ledger's name is declared nowhere.
fn predicate_declaration(
    env: &Env,
    sorts: &mut Sorts,
    predicate: &Predicate,
    read: &Read,
    backing: Option<&Resolution>,
) -> Result<String, String> {
    match translate::builtin(&predicate.name) {
        Some(_) => Ok(String::new()),
        None => predicate_text(env, sorts, predicate, read, backing),
    }
}

fn predicate_text(
    env: &Env,
    sorts: &mut Sorts,
    predicate: &Predicate,
    read: &Read,
    backing: Option<&Resolution>,
) -> Result<String, String> {
    let mut collected = Collected::default();
    let signature = translate_signature(env, sorts, &mut collected, &predicate.arguments, None)?;
    Ok(declaration_text(read, &predicate.name, &signature, backing))
}

/// A symbol's, predicate's or carrier's declaration: an `axiom` of the translated signature when
/// nothing defines it, and a `noncomputable abbrev` of the constant a `from:` clause names when
/// something does; the arity and sort are Lean's to check under the declaration's line.
fn declaration_text(
    read: &Read,
    name: &str,
    signature: &str,
    backing: Option<&Resolution>,
) -> String {
    let marker = header_marker(read, name);
    match backing {
        Some(backing) => format!(
            "{marker}noncomputable abbrev {name} : {signature} := {}\n\n",
            backing.constant
        ),
        None => format!("{marker}axiom {name} : {signature}\n\n"),
    }
}

fn header_marker(read: &Read, name: &str) -> String {
    match read.lines.header(name) {
        Some(line) => format!("{}\n", marker(&read.path, line, 0)),
        None => String::new(),
    }
}

fn translate_signature(
    env: &Env,
    sorts: &mut Sorts,
    collected: &mut Collected,
    arguments: &[SortName],
    result: Option<&SortName>,
) -> Result<String, String> {
    let recorded = Recorded::default();
    let mut ctx = Ctx::new(env, sorts, &recorded, collected);
    ctx.signature(arguments, result)
}

/// The marker an emitted step carries: the `.ledger` file, line and step it came from, so the
/// runner reads Lean's position back into the source. It is a comment, so Lean ignores it, and
/// this module is the one place that writes and reads its spelling.
const MARKER: &str = "--@";

/// One marker: where it sits in the emitted file, and the `.ledger` line and step it came from.
#[derive(Debug)]
pub struct Marker {
    pub line: usize,
    pub source: PathBuf,
    pub source_line: usize,
    pub step: u32,
}

pub(super) fn marker(path: &Path, line: usize, step: u32) -> String {
    format!("{MARKER} {}:{line}:{step}", path.display())
}

/// The marker on one line of an emitted file, or `None` for a line that carries none.
pub fn marker_at(text: &str, line: usize) -> Option<Marker> {
    let rest = text.trim_start().strip_prefix(MARKER)?.strip_prefix(' ')?;
    let mut parts = rest.rsplitn(3, ':');
    let step = parts.next()?.parse().ok()?;
    let source_line = parts.next()?.parse().ok()?;
    let source = PathBuf::from(parts.next()?);
    Some(Marker {
        line,
        source,
        source_line,
        step,
    })
}

pub(super) fn line(out: &mut String, depth: usize, text: &str) {
    for _ in 0..depth {
        out.push_str("  ");
    }
    out.push_str(text);
    out.push('\n');
}

pub(super) fn lines_at(depth: usize, lines: &[String]) -> String {
    let mut out = String::new();
    for text in lines {
        line(&mut out, depth, text);
    }
    out
}

fn refusal(unit: &str, reason: &str) -> Refusal {
    Refusal {
        site: Site {
            unit: unit.to_owned(),
            path: Vec::new(),
        },
        reason: reason.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ast::{Atom, Formula, Given, Justification, Lemma, LemmaBody, Proof, Rule, Step, Term};
    use kernel::env::Recorded;
    use kernel::sort::{Scope, Sorts};

    fn sequence() -> Term {
        Term::Seq(Box::new(SortName::Int))
    }

    fn length_of(name: &str) -> Term {
        Term::Length(Term::Var(name.to_owned()).boxed())
    }

    fn equals(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    /// A lemma's Lean text, with no source markers to look up. `Perm` is declared, as a file that
    /// states a permutation declares it.
    fn traced(lemma: &Lemma) -> String {
        let lines = SourceLines::default();
        let named = BTreeMap::new();
        let citations = BTreeMap::new();
        let file = structure::File {
            path: Path::new("tests/machinery/sequences.ledger"),
            lines: &lines,
            named: &named,
            citations: &citations,
            equations: &[],
        };
        let mut env = Env::default();
        let sequence = || SortName::Seq(Box::new(SortName::Int));
        env.declare_predicate(&ast::Predicate {
            name: "Perm".to_owned(),
            arguments: vec![sequence(), sequence()],
            from: None,
        })
        .expect("the predicate is new");
        env.declare_symbol(&ast::Symbol {
            name: "f".to_owned(),
            arguments: vec![SortName::Int],
            result: SortName::Int,
            from: None,
        })
        .expect("the symbol is new");
        env.declare_symbol(&ast::Symbol {
            name: "s".to_owned(),
            arguments: vec![SortName::Int],
            result: SortName::Seq(Box::new(SortName::Int)),
            from: None,
        })
        .expect("the symbol is new");
        let mut sorts = Sorts::default();
        let mut signatures = Signatures::default();
        structure::lemma_text(&mut env, &mut sorts, lemma, file, &mut signatures)
            .expect("the lemma translates")
    }

    /// `all xs in Seq Int: F` is a Lean `∀ xs : List ℤ, F`, so its block introduces the variable
    /// alone and the membership the replay keeps is `True`.
    #[test]
    fn a_sequence_binder_is_a_lean_for_all_over_a_list() {
        let statement = Formula::All(ast::Bind {
            var: "xs".to_owned(),
            set: sequence(),
            body: equals(length_of("xs"), length_of("xs")).boxed(),
        });
        let lemma = Lemma {
            name: "A_sequence_is_as_long_as_itself".to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement,
                    justification: Justification::Block {
                        rule: Rule::AllIntro,
                        refs: Vec::new(),
                        arguments: Vec::new(),
                        blocks: vec![Proof {
                            locals: Vec::new(),
                            steps: vec![
                                Step {
                                    number: 2,
                                    statement: Formula::Atom(Atom::In(
                                        Term::Var("xs".to_owned()),
                                        sequence(),
                                    )),
                                    justification: Justification::Rule {
                                        rule: Rule::Intro,
                                        refs: Vec::new(),
                                        terms: Vec::new(),
                                        arguments: Vec::new(),
                                    },
                                },
                                Step {
                                    number: 3,
                                    statement: equals(length_of("xs"), length_of("xs")),
                                    justification: Justification::Rule {
                                        rule: Rule::EqRefl,
                                        refs: Vec::new(),
                                        terms: Vec::new(),
                                        arguments: Vec::new(),
                                    },
                                },
                            ],
                        }],
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(
            text.contains(": ∀ xs : List ℤ, (Ledger.length xs) = (Ledger.length xs) := by"),
            "{text}"
        );
        assert!(text.contains("intro xs"), "{text}");
        assert!(text.contains("have h2 : True := trivial"), "{text}");
        assert!(!text.contains("intro xs h2"), "{text}");
    }

    /// A `Seq` binder states no membership guard, so `all_elim` applies it to the witness alone.
    #[test]
    fn a_sequence_all_elim_needs_no_membership() {
        let universal = Formula::All(ast::Bind {
            var: "xs".to_owned(),
            set: sequence(),
            body: equals(length_of("xs"), length_of("xs")).boxed(),
        });
        let one = || Term::Cons(Term::Int(1).boxed(), Term::Nil.boxed());
        let instance = || equals(Term::Length(one().boxed()), Term::Length(one().boxed()));
        let lemma = Lemma {
            name: "A_one_element_sequence_is_as_long_as_itself".to_owned(),
            params: Vec::new(),
            given: vec![
                Given {
                    number: 1,
                    formula: universal,
                },
                Given {
                    number: 2,
                    formula: Formula::Atom(Atom::In(one(), sequence())),
                },
            ],
            prove: instance(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement: instance(),
                    justification: Justification::Rule {
                        rule: Rule::AllElim,
                        refs: vec![ast::Ref::Given(1), ast::Ref::Given(2)],
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(
            text.contains("exact h1 (List.cons (1 : ℤ) ([] : List ℤ))"),
            "{text}"
        );
    }

    #[test]
    fn an_all_elim_witness_that_is_an_application_is_parenthesized() {
        let applied = || Term::Apply("f".to_owned(), vec![Term::Var("x".to_owned())]);
        let universal = Formula::All(ast::Bind {
            var: "y".to_owned(),
            set: Term::Ints,
            body: equals(Term::Var("y".to_owned()), Term::Var("y".to_owned())).boxed(),
        });
        let membership = Formula::Atom(Atom::In(applied(), Term::Ints));
        let instance = equals(applied(), applied());
        let lemma = Lemma {
            name: "An_application_is_an_atomic_witness".to_owned(),
            params: vec![ast::Param::Value {
                name: "x".to_owned(),
                sort: None,
            }],
            given: vec![
                Given {
                    number: 1,
                    formula: universal,
                },
                Given {
                    number: 2,
                    formula: membership,
                },
            ],
            prove: instance.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 3,
                    statement: instance,
                    justification: Justification::Rule {
                        rule: Rule::AllElim,
                        refs: vec![ast::Ref::Given(1), ast::Ref::Given(2)],
                        terms: vec![applied()],
                        arguments: Vec::new(),
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(text.contains("exact h1 (f x) h2"), "{text}");
    }

    /// A symbol's application as the tail of a `cons` is one argument of `List.cons`, so it is
    /// grouped like the head: `List.cons (0 : ℤ) (s k)`, and not `List.cons (0 : ℤ) s k`.
    #[test]
    fn a_cons_tail_that_is_an_application_is_parenthesized() {
        let cells = || {
            Term::Cons(
                Term::Int(0).boxed(),
                Term::Apply("s".to_owned(), vec![Term::Var("k".to_owned())]).boxed(),
            )
        };
        let statement = equals(cells(), cells());
        let lemma = Lemma {
            name: "A_cons_tail_is_an_argument".to_owned(),
            params: vec![ast::Param::Value {
                name: "k".to_owned(),
                sort: Some(SortName::Int),
            }],
            given: Vec::new(),
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement,
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(text.contains("(List.cons (0 : ℤ) (s k))"), "{text}");
    }

    /// The conditional's two equations carry `@[simp]`, the way a measure's equations do: each is a
    /// rewrite under the premise that decides the condition, which is what `if_pos` and `if_neg`
    /// give. A theorem of any other shape carries no attribute.
    #[test]
    fn the_conditional_s_equations_carry_the_simp_attribute() {
        let conditional = |first: i64, second: i64| {
            Term::Cond(
                Formula::Atom(Atom::Lt(Term::Var("x".to_owned()), Term::Int(0))).boxed(),
                Term::Int(first).boxed(),
                Term::Int(second).boxed(),
            )
        };
        let equation = Formula::Atom(Atom::Eq(conditional(1, 2), Term::Int(1)));
        let lemma = Lemma {
            name: "Cond_pos".to_owned(),
            params: vec![ast::Param::Value {
                name: "x".to_owned(),
                sort: Some(SortName::Int),
            }],
            given: Vec::new(),
            prove: equation.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement: equation,
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(
            text.contains("@[simp] theorem Cond_pos "),
            "the conditional's equation is a rewrite: {text}"
        );
        assert!(!text.contains("@[simp] theorem Cond_pos\n"), "{text}");
    }

    /// An equality that is no conditional's equation carries no attribute.
    #[test]
    fn an_equation_that_is_no_conditional_s_carries_no_attribute() {
        let statement = equals(
            Term::Length(Term::Var("k".to_owned()).boxed()),
            Term::Int(0),
        );
        let lemma = Lemma {
            name: "A_length_is_zero".to_owned(),
            params: vec![ast::Param::Value {
                name: "k".to_owned(),
                sort: Some(SortName::Seq(Box::new(SortName::Int))),
            }],
            given: Vec::new(),
            prove: statement.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement,
                    justification: Justification::Rule {
                        rule: Rule::EqRefl,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(!text.contains("@[simp]"), "{text}");
    }

    /// The one place the sequence operations are defined: `seq_nth` is total at every `ℤ` index and
    /// names no `Fin`, and `length` is the `Int` the ledger's `length` is. Both, the formers, and
    /// `Any`, stand in the pin's module `Ledger`, which the prelude imports.
    #[test]
    fn the_prelude_imports_the_pin_sequence_base() {
        assert!(PRELUDE.contains("import Ledger"), "{PRELUDE}");
        assert!(!PRELUDE.contains("axiom Any"), "{PRELUDE}");
        assert!(!PRELUDE.contains("def seq_nth"), "{PRELUDE}");
        assert!(!PRELUDE.contains("Fin "), "no index is a `Fin`: {PRELUDE}");
    }

    /// A membership in a sequence sort is `True`, so `z_in` is discharged by `trivial`.
    #[test]
    fn a_sequence_membership_is_true() {
        let one = Term::Cons(Term::Int(1).boxed(), Term::Nil.boxed());
        let member = Formula::Atom(Atom::In(one, sequence()));
        let lemma = Lemma {
            name: "A_one_element_sequence_is_a_sequence".to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: member.clone(),
            body: LemmaBody::Proof(Proof {
                locals: Vec::new(),
                steps: vec![Step {
                    number: 1,
                    statement: member,
                    justification: Justification::Rule {
                        rule: Rule::ZIn,
                        refs: Vec::new(),
                        terms: Vec::new(),
                        arguments: Vec::new(),
                    },
                }],
            }),
        };
        let text = traced(&lemma);
        assert!(text.contains("have h1 : True := by"), "{text}");
        assert!(text.contains("trivial"), "{text}");
    }

    /// A membership in the power set of a set constant is a subset chain, one binder per
    /// `power_set`: `Set.mem_univ` proves only the innermost layer, so the outer goal needs the
    /// chain, and a single `exact` at the outer one does not typecheck.
    #[test]
    fn a_power_set_membership_is_a_subset_chain() {
        for (set, proof) in [
            (
                Term::Power(Term::Ints.boxed()),
                "exact fun x0 _ => Set.mem_univ x0",
            ),
            (
                Term::Power(Term::Power(Term::Ints.boxed()).boxed()),
                "exact fun x0 _ => fun x1 _ => Set.mem_univ x1",
            ),
        ] {
            let member = Formula::Atom(Atom::In(Term::Empty, set));
            let lemma = Lemma {
                name: "The_empty_set_is_a_set_of_the_sort".to_owned(),
                params: Vec::new(),
                given: Vec::new(),
                prove: member.clone(),
                body: LemmaBody::Proof(Proof {
                    locals: Vec::new(),
                    steps: vec![Step {
                        number: 1,
                        statement: member,
                        justification: Justification::Rule {
                            rule: Rule::ZIn,
                            refs: Vec::new(),
                            terms: Vec::new(),
                            arguments: Vec::new(),
                        },
                    }],
                }),
            };
            let text = traced(&lemma);
            assert!(text.contains(proof), "{proof}: {text}");
        }
    }

    /// An `axiom` declaration is a Lean axiom, and `Perm` is Lean's own permutation relation, so a
    /// certificate names `List.Perm` and writes no proof either way.
    #[test]
    fn an_axiom_is_a_lean_axiom_and_perm_is_list_perm() {
        let permutes = || {
            Formula::Atom(Atom::Call(
                "Perm".to_owned(),
                vec![Term::Var("xs".to_owned()), Term::Var("xs".to_owned())],
            ))
        };
        let lemma = Lemma {
            name: "Assumed".to_owned(),
            params: Vec::new(),
            given: Vec::new(),
            prove: Formula::All(ast::Bind {
                var: "xs".to_owned(),
                set: sequence(),
                body: permutes().boxed(),
            }),
            body: LemmaBody::Axiom,
        };
        let text = traced(&lemma);
        assert!(
            text.contains("axiom Assumed: ∀ xs : List ℤ, List.Perm xs xs"),
            "{text}"
        );
        assert!(!text.contains(":= by"), "{text}");
    }

    /// Lean defines `Perm`, so the file that declares the predicate emits no declaration for it: a
    /// second one would shadow `List.Perm`, which the statements already name. A predicate Lean does
    /// not define is still declared, so the emit step cannot be read as dropping predicates.
    #[test]
    fn a_builtin_predicate_emits_no_declaration() {
        let read = Read {
            path: PathBuf::from("std/seq/perm.ledger"),
            declarations: Vec::new(),
            lines: SourceLines::default(),
        };
        let mut sorts = Sorts::default();
        let perm = ast::Predicate {
            name: "Perm".to_owned(),
            arguments: vec![SortName::Seq(Box::new(SortName::Int)); 2],
            from: None,
        };
        assert_eq!(
            predicate_declaration(&Env::default(), &mut sorts, &perm, &read, None)
                .expect("the predicate reads"),
            ""
        );
        let short = ast::Predicate {
            name: "Short".to_owned(),
            arguments: vec![SortName::Complex],
            from: None,
        };
        assert!(
            predicate_declaration(&Env::default(), &mut sorts, &short, &read, None)
                .expect("the predicate reads")
                .contains("axiom Short"),
            "a predicate Lean does not define is declared"
        );
    }

    #[test]
    fn the_marker_a_step_writes_reads_back() {
        let written = marker(Path::new("tests/notes/logic/a.ledger"), 12, 3);
        let read = marker_at(&written, 7).expect("the marker reads back");
        assert_eq!(read.line, 7);
        assert_eq!(read.source, PathBuf::from("tests/notes/logic/a.ledger"));
        assert_eq!(read.source_line, 12);
        assert_eq!(read.step, 3);
    }

    /// The declaration a `data` line writes, as the surface parses it.
    fn datatype(source: &str) -> ast::Data {
        let mut declarations = parse::parse_file(source).expect("the declaration parses");
        match declarations.pop() {
            Some(Decl::Data(data)) => data,
            other => panic!("the surface parses a `data` declaration, and got {other:?}"),
        }
    }

    /// The inductive a declaration writes: the clause's fields typed by the sorts the declaration
    /// names, and the type at the declaration's own parameters. A `from:` clause names the type.
    #[test]
    fn a_declaration_writes_the_inductive() {
        let tree = datatype("data Tree(A) = leaf | node(Tree(A), A, Tree(A)) from: lean:Tree\n");
        assert_eq!(
            inductive_text(&tree, "Tree", &BTreeMap::new(), &BTreeMap::new()),
            "inductive Tree (A : Type) where\n  | leaf : Tree A\n  | node : Tree A → A → Tree A → Tree A\n"
        );
        let colour = datatype("data Colour = red | green | blue from: lean:Colour\n");
        assert_eq!(
            inductive_text(&colour, "Colour", &BTreeMap::new(), &BTreeMap::new()),
            "inductive Colour where\n  | red : Colour\n  | green : Colour\n  | blue : Colour\n"
        );
        // Every field sort the declaration names is the Lean type it denotes.
        let wide = datatype(
            "data Wide(A) = base | wide(Int, Seq Int, Set Int, Set (Seq Int), Wide(A), A)\n",
        );
        assert_eq!(
            inductive_text(&wide, "Wide", &BTreeMap::new(), &BTreeMap::new()),
            "inductive Wide (A : Type) where\n  | base : Wide A\n  | wide : ℤ → _root_.List ℤ → \
             _root_.Set ℤ → _root_.Set (_root_.List ℤ) → Wide A → A → Wide A\n"
        );
    }

    /// The four laws a declaration writes are one step each: `injEq`, the `cases h` an apartness is,
    /// the `cases u` the split is, and the recursor at one given per clause.
    #[test]
    fn a_declaration_writes_its_four_laws() {
        let chain = datatype("data Chain(A) = stop | step(Chain(A), A)\n");
        assert_eq!(
            laws_text(&chain, "Chain", &BTreeMap::new(), &BTreeMap::new(), false),
            "theorem Chain_step_injective (f0 : Chain A) (f1 : A) (g0 : Chain A) (g1 : A) \
             (h : Chain.step f0 f1 = Chain.step g0 g1) : f0 = g0 ∧ f1 = g1 := by\n  \
             exact (Chain.step.injEq f0 f1 g0 g1).mp h\n\n\
             theorem Chain_stop_step_apart (g0 : Chain A) (g1 : A) \
             (h : Chain.stop = Chain.step g0 g1) : False := by\n  cases h\n\n\
             theorem Chain_cases {A : Type} (u : Chain A) : u = Chain.stop ∨ \
             (∃ (f0 : Chain A) (f1 : A), u = Chain.step f0 f1) := by\n  cases u with\n    \
             | stop => exact Or.inl rfl\n    | step f0 f1 => exact Or.inr (⟨f0, f1, rfl⟩)\n\n\
             theorem Chain_principle {A : Type} {P : Chain A → Prop} (h_stop : P (Chain.stop)) \
             (h_step : ∀ (x0 : Chain A) (x1 : A), P x0 → P (Chain.step x0 x1)) : ∀ u, P u := by\n  \
             exact Chain.rec h_stop (fun x0 x1 ih0 => h_step x0 x1 ih0)\n\n"
        );
        // The recursor's case carries one `ih` per recursive field, and none for a payload.
        let wide = datatype("data Wide = base | wide(Int, Wide, Set Int)\n");
        let laws = laws_text(&wide, "Wide", &BTreeMap::new(), &BTreeMap::new(), false);
        assert!(
            laws.contains(
                ": f0 = g0 ∧ f1 = g1 ∧ f2 = g2 := by\n  \
                 exact (Wide.wide.injEq f0 f1 f2 g0 g1 g2).mp h"
            ),
            "{laws}"
        );
        assert!(
            laws.contains("fun x0 x1 x2 ih1 => h_wide x0 x1 x2 ih1"),
            "{laws}"
        );
    }

    /// A `from:` clause naming another system describes nothing this emission can write, so it is
    /// refused rather than emitted as a Lean inductive the file's own name would claim.
    #[test]
    fn a_from_clause_of_another_system_is_refused() {
        let tree = datatype("data Tree(A) = leaf from: coq:Tree\n");
        let reason = datatype_text(&tree).expect_err("only `lean` is written");
        assert!(reason.contains("`from: coq:Tree`"), "{reason}");
    }

    #[test]
    fn an_unresolved_goal_sort_is_found() {
        let env = Env::default();
        let mut sorts = Sorts::default();
        let mut scope = Scope::default();
        let sort = sorts.fresh();
        scope.bind("x".to_owned(), sort);
        let formula = Formula::Atom(Atom::Eq(
            Term::Var("x".to_owned()),
            Term::Var("x".to_owned()),
        ));
        let normalized = env.normalize(&formula).expect("the formula normalizes");
        let mut recorded = Recorded::default();
        crate::translate::elaborate(&env, &mut sorts, &mut recorded, &normalized, &scope)
            .expect("x = x is well sorted");
        assert!(
            structure::unresolved(&normalized, &recorded, &mut sorts).is_some(),
            "x's sort was never fixed"
        );
    }
}
