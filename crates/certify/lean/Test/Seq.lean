/-
  The ledger's sequence base: the definitions every emitted file imports, and the sequence laws the
  ledger states over them.

  A ledger `all j in Range(n): P(j)` is the `∀ j, j ∈ Range n → P j` below, so a law proved here is
  the statement the emitted file writes, and an import of it is the same proposition.
-/
import Mathlib

/-- The ledger's opaque sort: a type with no equations, so an unbacked symbol keeps its freedom. -/
axiom Any : Type

/-- The ledger's `length`: `ℤ`-valued, and reducing on `nil` and `cons` as the ledger's rule
reduces it, so an emitted statement and the instance a citation reaches agree definitionally. -/
def Ledger.length : List α → Int
  | [] => 0
  | _ :: xs => 1 + Ledger.length xs

/-- The ledger's `nth`: the head at a literal index inside the list, and the element sort's
`default` at every other index, so it is total at every `ℤ` as the ledger's index is. It reduces
where the ledger's rule does: `Ledger.nth (x :: xs) 0` is `x`, and a literal `n + 1` walks the
tail; a symbolic index stays put, as the guarded successor law needs. -/
def Ledger.nth [Inhabited α] : List α → Int → α
  | [], _ => default
  | a :: _, Int.ofNat 0 => a
  | _ :: xs, Int.ofNat (n + 1) => Ledger.nth xs (Int.ofNat n)
  | _ :: _, Int.negSucc _ => default

namespace Ledger

/-- The ledger's `Range`: the `ℤ`-valued bounds. -/
abbrev Range (n : Int) : Set Int :=
  {k ∈ (Set.univ : Set ℤ) | (((0 : ℤ) < k) ∨ ((0 : ℤ) = k)) ∧ (k < n)}

/-- Every index in `Range (length xs)` satisfies `p`, read off `nth`. -/
abbrev All (p : Int → Prop) (xs : List Int) : Prop :=
  ∀ j, j ∈ Range (length xs) → p (nth xs j)

/-- Every factor is positive. -/
abbrev All_positive (xs : List Int) : Prop := All (fun x => (0 : ℤ) < x) xs

/-- A factor is neither `1` nor `-1`, and its only divisors are `±1` and itself. -/
abbrev Irreducible (p : Int) : Prop :=
  (¬(p = (1 : ℤ)) ∧ ¬(p = ((0 : ℤ) - (1 : ℤ)))) ∧
    (∀ d, d ∈ (Set.univ : Set ℤ) →
      ((∃ k, k ∈ (Set.univ : Set ℤ) ∧ (p = (d * k))) →
        ((((d = (1 : ℤ)) ∨ (d = ((0 : ℤ) - (1 : ℤ)))) ∨ (d = p)) ∨ (d = ((0 : ℤ) - p)))))

/-- Every factor is irreducible. -/
abbrev All_irreducible (xs : List Int) : Prop := All Irreducible xs

/-- `length` is the list's length, as an `Int`. -/
theorem length_eq {α : Type} (xs : List α) : length xs = Int.ofNat xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    show 1 + length xs = Int.ofNat (xs.length + 1)
    rw [ih, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    ring

end Ledger

namespace Test.Seq

/-- A bound is non-negative. -/
private theorem range_nonneg {n j : Int} (h : j ∈ Ledger.Range n) : 0 ≤ j := by
  simp only [Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and] at h
  omega

/-- A bound is below the bound. -/
private theorem range_lt {n j : Int} (h : j ∈ Ledger.Range n) : j < n := by
  simp only [Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and] at h
  exact h.2

/-- A non-negative index is the `Nat` it came from. -/
private theorem ofNat_toNat {j : Int} (h : 0 ≤ j) : Int.ofNat j.toNat = j :=
  Int.toNat_of_nonneg h

/-- `nth` at a non-negative `Nat` index inside the list is the list's element there. -/
private theorem nth_ofNat_eq_getElem {α : Type} [Inhabited α] (xs : List α) (k : Nat)
    (h : k < xs.length) : Ledger.nth xs (Int.ofNat k) = xs[k] := by
  induction xs generalizing k with
  | nil => simp at h
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      show Ledger.nth xs (Int.ofNat k) = (a :: xs)[k + 1]
      rw [ih k (by simpa using h)]
      rfl

/-- `nth` at an index in `Range (length xs)` is an element of the list. -/
private theorem nth_mem {xs : List ℤ} {j : Int} (h : j ∈ Ledger.Range (Ledger.length xs)) :
    Ledger.nth xs j ∈ xs := by
  have hnonneg : 0 ≤ j := range_nonneg h
  have hlt : j < Ledger.length xs := range_lt h
  have hnat : j.toNat < xs.length := by
    rw [Ledger.length_eq, Int.ofNat_eq_natCast] at hlt
    have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hnonneg
    rw [← hj] at hlt
    exact_mod_cast hlt
  rw [← ofNat_toNat hnonneg, nth_ofNat_eq_getElem xs j.toNat hnat]
  exact List.getElem_mem hnat

/-- An index in `Range (length xs)` is the `Nat` it came from. -/
private theorem exists_ofNat_of_range {n j : Int} (h : j ∈ Ledger.Range n) :
    ∃ k : Nat, j = Int.ofNat k :=
  ⟨j.toNat, (ofNat_toNat (range_nonneg h)).symm⟩

/-- A `Nat` below the length is an index in `Range`. -/
private theorem ofNat_mem_range {xs : List ℤ} {k : Nat} (h : k < xs.length) :
    (Int.ofNat k) ∈ Ledger.Range (Ledger.length xs) := by
  simp only [Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and, Int.ofNat_eq_natCast]
  constructor
  · omega
  · rw [Ledger.length_eq, Int.ofNat_eq_natCast]
    exact_mod_cast h

/-- `All` at a list means the predicate at every element. -/
private theorem all_iff_mem {p : Int → Prop} {xs : List ℤ} : Ledger.All p xs ↔ ∀ x ∈ xs, p x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hrange : (Int.ofNat i) ∈ Ledger.Range (Ledger.length xs) :=
      ofNat_mem_range hi
    rw [← nth_ofNat_eq_getElem xs i hi]
    exact h _ hrange
  · intro h j hj
    exact h _ (nth_mem hj)

/-- A permutation carries `All` across. -/
private theorem all_of_perm {p : Int → Prop} {xs ys : List ℤ} (h : List.Perm xs ys)
    (hp : Ledger.All p xs) : Ledger.All p ys :=
  (all_iff_mem.mpr fun x hx => (all_iff_mem.mp hp) x (h.symm.subset hx))

theorem Perm_refl : ∀ xs : List ℤ, List.Perm xs xs := by
  intro xs
  exact List.Perm.refl xs

theorem Perm_symm : ∀ xs : List ℤ, ∀ ys : List ℤ, (List.Perm xs ys) → (List.Perm ys xs) := by
  intro xs ys h
  exact h.symm

theorem Perm_trans :
    ∀ xs : List ℤ, ∀ ys : List ℤ, ∀ zs : List ℤ,
      ((List.Perm xs ys) ∧ (List.Perm ys zs)) → (List.Perm xs zs) := by
  intro xs ys zs h
  exact h.1.trans h.2

theorem Perm_product :
    ∀ xs : List ℤ, ∀ ys : List ℤ, (List.Perm xs ys) → ((List.prod xs) = (List.prod ys)) := by
  intro xs ys h
  exact h.prod_eq

theorem Perm_cons :
    ∀ a, a ∈ (Set.univ : Set ℤ) →
      (∀ xs : List ℤ, ∀ ys : List ℤ,
        (List.Perm xs ys) → (List.Perm (List.cons a xs) (List.cons a ys))) := by
  intro a _ xs ys h
  exact h.cons a

theorem Perm_eq :
    ∀ xs : List ℤ, ∀ ys : List ℤ, (xs = ys) → (List.Perm xs ys) := by
  intro xs ys h
  subst h
  exact List.Perm.refl xs

theorem Perm_split :
    ∀ xs : List ℤ, ∀ p, p ∈ (Set.univ : Set ℤ) →
      ((∃ k, k ∈ Ledger.Range (Ledger.length xs) ∧ ((Ledger.nth xs k) = p)) →
        (∃ as, as ∈ (Set.univ : Set (List ℤ)) ∧
          (∃ bs, bs ∈ (Set.univ : Set (List ℤ)) ∧
            (List.Perm xs (List.cons p (List.append as bs)))))) := by
  intro xs p _ h
  obtain ⟨k, hk, hkp⟩ := h
  have hmem : p ∈ xs := by
    rw [← hkp]
    exact nth_mem hk
  exact ⟨xs.erase p, trivial, [], trivial, by simpa using List.perm_cons_erase hmem⟩

/-- The guarded successor law at any element sort: an index in `Range (length xs)` reads the tail
one step earlier, so the head is shed. The guard is what makes it true — at `k = -1` the unguarded
form forces `t = Ledger.nth xs (-1)`. The ledger states the same equation as the rule
`nth_cons_succ`, which emits this theorem. -/
theorem Nth_cons_succ {α : Type} [Inhabited α] (t : α) (xs : List α) (k : ℤ)
    (hk : k ∈ Ledger.Range (Ledger.length xs)) :
    Ledger.nth (List.cons t xs) (k + (1 : ℤ)) = Ledger.nth xs k := by
  obtain ⟨n, rfl⟩ := exists_ofNat_of_range hk
  have hlt : n < xs.length := by
    have h := range_lt hk
    rw [Ledger.length_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at h
    exact_mod_cast h
  have hone : ((Int.ofNat n : ℤ) + 1) = Int.ofNat (n + 1) := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    ring
  rw [hone, nth_ofNat_eq_getElem (t :: xs) (n + 1) (by simpa using hlt),
    nth_ofNat_eq_getElem xs n hlt]
  rfl

theorem Perm_preserves :
    ∀ xs : List ℤ, ∀ ys : List ℤ, (List.Perm xs ys) →
      ((Ledger.All_positive xs → Ledger.All_positive ys) ∧
        (Ledger.All_irreducible xs → Ledger.All_irreducible ys)) := by
  intro xs ys h
  exact ⟨fun hp => all_of_perm h hp, fun hi => all_of_perm h hi⟩

theorem All_irreducible_cons :
    ∀ a, a ∈ (Set.univ : Set ℤ) →
      (∀ xs : List ℤ,
        Ledger.Irreducible a ∧ Ledger.All_irreducible xs →
          Ledger.All_irreducible (List.cons a xs)) := by
  intro a _ xs h j hj
  obtain ⟨ha, hxs⟩ := h
  obtain ⟨n, rfl⟩ := exists_ofNat_of_range hj
  have hlt : Int.ofNat n < 1 + Ledger.length xs := by
    simpa [Ledger.length] using range_lt hj
  cases n with
  | zero => simpa [Ledger.nth] using ha
  | succ k =>
    have hk : (Int.ofNat k) ∈ Ledger.Range (Ledger.length xs) := by
      simp only [Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and,
        Int.ofNat_eq_natCast] at hlt ⊢
      constructor <;> omega
    have := hxs (Int.ofNat k) hk
    simpa [Ledger.nth] using this

end Test.Seq

namespace Test.Seq

/-- Signed factorisation: the absolute values permute, and the products are equal. `[2, -3]` and
`[-2, 3]` are related, and both factor `-6`. -/
def Perm_sign (xs ys : List Int) : Prop :=
  List.Perm (xs.map Int.natAbs) (ys.map Int.natAbs) ∧ List.prod xs = List.prod ys

/-- A ledger irreducible is Mathlib's `Irreducible`: its divisors are `±1` and itself, so it
factors only into units. -/
private theorem irreducible_of_ledger {p : Int} (hp : Ledger.Irreducible p) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h0
    have hd := hp.2 2 (Set.mem_univ 2) ⟨0, Set.mem_univ 0, by rw [mul_zero, h0]⟩
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : p.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    rcases Int.natAbs_eq p with h | h
    · exact hp.1.1 (by rw [h1] at h; exact h)
    · exact hp.1.2 (by rw [h1] at h; simpa using h)
  · intro a b hab
    have hd := hp.2 a (Set.mem_univ a) ⟨b, Set.mem_univ b, hab⟩
    rcases hd with h | h
    · rcases h with h | h
      · rcases h with h | h
        · subst h
          exact Or.inl isUnit_one
        · subst h
          exact Or.inl isUnit_one.neg
      · subst h
        have hb : b = 1 := by
          refine mul_left_cancel₀ hp0 ?_
          rw [mul_one]
          exact hab.symm
        rw [hb]
        exact Or.inr isUnit_one
    · subst h
      have hb : b = -1 := by
        have hpb : p * b = -p := by
          have h := hab
          rw [show (0 - p) * b = -(p * b) by ring] at h
          omega
        refine mul_left_cancel₀ hp0 ?_
        rw [mul_neg, mul_one]
        exact hpb
      rw [hb]
      exact Or.inr isUnit_one.neg

/-- An irreducible integer's absolute value is prime. -/
private theorem prime_natAbs_of_ledger {p : Int} (hp : Ledger.Irreducible p) :
    Nat.Prime p.natAbs :=
  Int.prime_iff_natAbs_prime.mp (irreducible_iff_prime.mp (irreducible_of_ledger hp))

/-- Every absolute value of an irreducible sequence is prime. -/
private theorem prime_of_mem_map_natAbs {xs : List Int} (hx : Ledger.All_irreducible xs) :
    ∀ p ∈ xs.map Int.natAbs, Nat.Prime p := by
  intro p hp
  obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp hp
  exact prime_natAbs_of_ledger (all_iff_mem.mp hx x hxmem)

/-- Two irreducible sequences with one product have the same prime factorisation of absolute
values, so their absolute values permute. -/
private theorem perm_map_natAbs_of_prod_eq {xs ys : List Int}
    (hx : Ledger.All_irreducible xs) (hy : Ledger.All_irreducible ys)
    (hp : List.prod xs = List.prod ys) :
    List.Perm (xs.map Int.natAbs) (ys.map Int.natAbs) := by
  have hpx := prime_of_mem_map_natAbs hx
  have hpy := prime_of_mem_map_natAbs hy
  have natAbs_prod : ∀ l : List Int, (l.map Int.natAbs).prod = l.prod.natAbs := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [Int.natAbs_mul, ih]
  have hprod : (xs.map Int.natAbs).prod = (ys.map Int.natAbs).prod := by
    rw [natAbs_prod xs, natAbs_prod ys, hp]
  have hxperm := Nat.primeFactorsList_unique (l := xs.map Int.natAbs) rfl hpx
  have hyperm := Nat.primeFactorsList_unique (l := ys.map Int.natAbs) rfl hpy
  rw [hprod] at hxperm
  exact hxperm.trans hyperm.symm

/-- Unique factorisation for signed sequences: irreducible sequences with one product have equal
absolute multisets and one product. -/
theorem FTA_uniqueness : ∀ xs ys : List Int,
    ((Ledger.All_irreducible xs ∧ Ledger.All_irreducible ys) ∧
      List.prod xs = List.prod ys) → Perm_sign xs ys := by
  intro xs ys h
  exact ⟨perm_map_natAbs_of_prod_eq h.1.1 h.1.2 h.2, h.2⟩

end Test.Seq

namespace Test.Seq

/-- The ledger's `Class`: the residue class of `a` modulo `n`, `{b ∈ Z | ∃ k, b - a = n * k}`. -/
def Class (a n : Int) : Set Int :=
  {b ∈ (Set.univ : Set ℤ) | ∃ k, k ∈ (Set.univ : Set ℤ) ∧ b - a = n * k}

/-- The ledger's `Classes`: the subsets of `Z` that are one residue class modulo `n`. -/
def Classes (n : Int) : Set (Set Int) :=
  {C ∈ 𝒫 (Set.univ : Set ℤ) | ∃ a, a ∈ (Set.univ : Set ℤ) ∧ C = Class a n}

/-- The representatives `[Class 0 n, …, Class (n-1) n]`, the sequence of length `n` no ledger term
writes at a symbolic `n`. -/
def Class_seq (n : Int) : List (Set Int) :=
  List.ofFn (fun k : Fin n.toNat => Class (k : Int) n)

/-- A class holds its own representative. -/
private theorem Class_self (a n : Int) : a ∈ Class a n := by
  simp only [Class, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact ⟨0, by ring⟩

/-- A member of the class of `a` is one of the class of `b` when `b - a` is a multiple of `n`. -/
private theorem Class_eq_of_dvd {a b n : Int} (h : ∃ k, b - a = n * k) :
    Class a n = Class b n := by
  ext x
  simp only [Class, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  obtain ⟨d, hd⟩ := h
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - d, by rw [mul_sub]; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + d, by rw [mul_add]; omega⟩

/-- Two equal classes differ by a multiple of `n`. -/
private theorem dvd_of_Class_eq {a b n : Int} (h : Class a n = Class b n) :
    ∃ k, a - b = n * k := by
  have hb : a ∈ Class b n := h ▸ Class_self a n
  simpa only [Class, Set.mem_ofPred_eq, Set.mem_univ, true_and] using hb

/-- The class of a number is the class of its remainder, so every class has a representative below
`n`. -/
private theorem Class_eq_emod (a n : Int) : Class (a % n) n = Class a n := by
  apply Class_eq_of_dvd
  refine ⟨a / n, ?_⟩
  have h := Int.mul_ediv_add_emod a n
  omega

/-- A pair of bounds is a member of `Range`. -/
private theorem mem_Range_of_bounds {n k : Int} (lo : 0 ≤ k) (hi : k < n) :
    k ∈ Ledger.Range n := by
  simp only [Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact ⟨lt_or_eq_of_le lo, hi⟩

/-- The `nth` of the representative sequence at an index below `n` is that representative. -/
private theorem nth_Class_seq {n : Int} {k : Int} (hk : k ∈ Ledger.Range n) :
    Ledger.nth (Class_seq n) k = Class k n := by
  obtain ⟨i, rfl⟩ := exists_ofNat_of_range hk
  have hlt : (i : Int) < n := by simpa using range_lt hk
  have hn : (0 : Int) < n :=
    lt_of_le_of_lt (by simpa using range_nonneg hk) hlt
  have hi : i < n.toNat := by
    have := Int.toNat_of_nonneg (le_of_lt hn)
    omega
  rw [nth_ofNat_eq_getElem (Class_seq n) i (by simpa [Class_seq] using hi)]
  simp only [Class_seq, List.getElem_ofFn]
  rfl

/-- Every representative sequence reads its own class at every index below `n`, covers every class
and reads distinct classes at distinct indices: the cardinality of the class set is `n`. -/
theorem Classes_card_of :
    ∀ (n : ℤ), n ∈ (Set.univ : Set ℤ) → ((0 : ℤ) < n →
    ((((Ledger.length (Class_seq n)) = n) ∧
        (∀ k, k ∈ Ledger.Range n → (Ledger.nth (Class_seq n) k) ∈ Classes n)) ∧
      (∀ x, x ∈ Classes n →
        (∃ k, k ∈ Ledger.Range n ∧ ((Ledger.nth (Class_seq n) k) = x)))) ∧
      (∀ k, k ∈ Ledger.Range n →
        (∀ j, j ∈ Ledger.Range n →
          (((Ledger.nth (Class_seq n) k) = (Ledger.nth (Class_seq n) j)) → (k = j))))) := by
  intro n _ h1
  have hlen : Ledger.length (Class_seq n) = n := by
    rw [Ledger.length_eq]
    simp only [Class_seq, List.length_ofFn]
    exact Int.toNat_of_nonneg (le_of_lt h1)
  have hmem : ∀ k, k ∈ Ledger.Range n → Ledger.nth (Class_seq n) k ∈ Classes n := by
    intro k hk
    rw [nth_Class_seq hk]
    simp only [Classes, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_powerset_iff,
      Set.subset_univ]
    exact ⟨k, rfl⟩
  have hcover : ∀ x, x ∈ Classes n →
      ∃ k, k ∈ Ledger.Range n ∧ Ledger.nth (Class_seq n) k = x := by
    intro x hx
    simp only [Classes, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_powerset_iff,
      Set.subset_univ] at hx
    obtain ⟨a, rfl⟩ := hx
    refine ⟨a % n, mem_Range_of_bounds (Int.emod_nonneg a (ne_of_gt h1))
      (Int.emod_lt_of_pos a h1), ?_⟩
    rw [nth_Class_seq (mem_Range_of_bounds (Int.emod_nonneg a (ne_of_gt h1))
      (Int.emod_lt_of_pos a h1))]
    exact Class_eq_emod a n
  have hdistinct : ∀ k, k ∈ Ledger.Range n →
      ∀ j, j ∈ Ledger.Range n →
        (Ledger.nth (Class_seq n) k = Ledger.nth (Class_seq n) j → k = j) := by
    intro k hk j hj heq
    rw [nth_Class_seq hk, nth_Class_seq hj] at heq
    obtain ⟨d, hd⟩ := dvd_of_Class_eq heq
    have hz : (k - j) % n = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero]
      exact ⟨d, hd⟩
    have hmod : k % n = j % n := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
    rw [Int.emod_eq_of_lt (range_nonneg hk) (range_lt hk),
      Int.emod_eq_of_lt (range_nonneg hj) (range_lt hj)] at hmod
    exact hmod
  exact ⟨⟨⟨hlen, hmem⟩, hcover⟩, hdistinct⟩

end Test.Seq

namespace Test.Seq

/-! ### Repeats

The ledger's `repeat(a, k)` is `k` copies of `a`, and the empty list at a count at most zero; the
ledger writes it as `List.replicate k.toNat a`, so the three guarded laws below are the `List`
recursion of that construction. Each carries the premise that makes it true: at `k = -1` a `cons`
step, a length and a read all state something no copy of `a` witnesses. -/

/-- One more copy conses the entry onto the `k`-copy sequence: the ledger's rule `repeat_succ`. -/
theorem Repeat_succ {α : Type} (a : α) (k : Int) (h : 0 < k ∨ 0 = k) :
    List.replicate (k + 1).toNat a = List.cons a (List.replicate k.toNat a) := by
  have hk : 0 ≤ k := by omega
  have hnat : (k + 1).toNat = k.toNat + 1 := by omega
  rw [hnat]
  rfl

/-- The repeated sequence reads exactly its count: the ledger's rule `repeat_length`. -/
theorem Repeat_length {α : Type} (a : α) (k : Int) (h : 0 < k ∨ 0 = k) :
    Ledger.length (List.replicate k.toNat a) = k := by
  have hk : 0 ≤ k := by omega
  have hlen : ∀ n : Nat, Ledger.length (List.replicate n a) = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (1 : Int) + Ledger.length (List.replicate n a) = ((n : Int) + 1)
      rw [ih]
      ring
  rw [hlen k.toNat, Int.toNat_of_nonneg hk]

/-- Every index inside the count reads the one repeated entry: the ledger's rule `repeat_nth`. -/
theorem Repeat_nth {α : Type} [Inhabited α] (a : α) (j i : Int)
    (hi : i ∈ Ledger.Range j) : Ledger.nth (List.replicate j.toNat a) i = a := by
  have hi0 : 0 ≤ i := range_nonneg hi
  have hij : i < j := range_lt hi
  have hj0 : 0 ≤ j := by omega
  have hnat : i.toNat < j.toNat := by
    have hlt : (i.toNat : Int) < (j.toNat : Int) := by
      rw [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0]
      exact hij
    exact_mod_cast hlt
  have hread : ∀ n : Nat, ∀ m : Nat, m < n →
      Ledger.nth (List.replicate n a) (Int.ofNat m) = a := by
    intro n
    induction n with
    | zero =>
      intro m hm
      omega
    | succ n ih =>
      intro m hm
      cases m with
      | zero => rfl
      | succ m =>
        show Ledger.nth (List.replicate n a) (Int.ofNat m) = a
        exact ih m (by omega)
  rw [← Int.toNat_of_nonneg hi0]
  exact hread j.toNat i.toNat hnat

/-- One more copy folds to the entry times the `k`-copy fold: the ledger's rule
`product_repeat_succ`. The ledger cannot compose the successor law with `product`'s own `cons`
step, so the fold states its recursion where the reducer cannot reach it. -/
theorem Product_repeat_succ (a : Int) (k : Int) (h : 0 < k ∨ 0 = k) :
    (List.replicate (k + 1).toNat a).prod = a * (List.replicate k.toNat a).prod := by
  have hnat : (k + 1).toNat = k.toNat + 1 := by omega
  rw [hnat]
  rfl

/-! ### Exponents and valuations

The ledger's `Pow` is the product of its `repeat`, so it is total at every `ℤ` exponent; `Valuation`
reads the exponent out of a divisibility pair, and `Count` is the cardinality of the index set a
sequence reads a value at. -/

/-- `pow a k` is the product of `k` copies of `a`, so it is total at every exponent and `1` below. -/
def pow (a k : Int) : Int := (List.replicate k.toNat a).prod

/-- The least of two integers. -/
def imin (a b : Int) : Int := if a ≤ b then a else b

/-- The greatest of two integers. -/
def imax (a b : Int) : Int := if b ≤ a then a else b

/-- The ledger's `Divides`: `b` is a multiple of `a`. -/
abbrev Divides (a b : Int) : Prop := ∃ k, k ∈ (Set.univ : Set ℤ) ∧ b = a * k

/-- The positions a sequence reads `p` at: the index set `Count` counts. -/
abbrev Hits (xs : List Int) (p : Int) : Set Int :=
  {j ∈ Ledger.Range (Ledger.length xs) | Ledger.nth xs j = p}

/-- The ledger's `Count`: the cardinality of the index set, in `Card_of`'s conjunct order. -/
abbrev Count (xs : List Int) (p c : Int) : Prop :=
  ∃ ys : List Int, ys ∈ (Set.univ : Set (List ℤ)) ∧
    ((Ledger.length ys = c ∧
        (∀ k, k ∈ Ledger.Range c → Ledger.nth ys k ∈ Hits xs p)) ∧
      (∀ x, x ∈ Hits xs p → ∃ k, k ∈ Ledger.Range c ∧ Ledger.nth ys k = x)) ∧
    (∀ k, k ∈ Ledger.Range c → ∀ j, j ∈ Ledger.Range c →
      (Ledger.nth ys k = Ledger.nth ys j → k = j))

/-- The ledger's `Valuation`: the exponent `e` of `p` in `n`. -/
abbrev Valuation (p n e : Int) : Prop :=
  Divides (pow p e) n ∧ ¬(Divides (pow p (1 + e)) n)

/-- The ledger's `Is_gcd`: `d` is a greatest common divisor. -/
abbrev Is_gcd (a b d : Int) : Prop :=
  (Divides d a ∧ Divides d b) ∧
    ∀ c, c ∈ (Set.univ : Set ℤ) → (Divides c a ∧ Divides c b → Divides c d)

/-- The ledger's `Is_lcm`: `m` is a least common multiple. -/
abbrev Is_lcm (a b m : Int) : Prop :=
  (Divides a m ∧ Divides b m) ∧
    ∀ c, c ∈ (Set.univ : Set ℤ) → (Divides a c ∧ Divides b c → Divides m c)

/-- The positions below a sequence's length that read `p`, as `Nat` indices. -/
abbrev hitNats (xs : List Int) (p : Int) : List Nat :=
  (List.range xs.length).filter (fun k => xs[k]? = some p)

/-- The positions below a sequence's length that read `p`, as the integers `Count` reads. -/
abbrev hits (xs : List Int) (p : Int) : List Int :=
  List.map (fun k : Nat => (k : Int)) (hitNats xs p)

/-- A `Nat` position in the index list is one below the length that reads the value. -/
private theorem mem_hitNats {xs : List Int} {p : Int} {k : Nat} :
    k ∈ hitNats xs p ↔ k < xs.length ∧ xs[k]? = some p := by
  simp only [hitNats, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- The index list has no repeats, because `List.range` has none. -/
private theorem nodup_hitNats {xs : List Int} {p : Int} : (hitNats xs p).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- The integer index list has no repeats. -/
private theorem nodup_hits {xs : List Int} {p : Int} : (hits xs p).Nodup :=
  List.Nodup.map (f := fun k : Nat => (k : Int))
    (by intro a b h; exact Nat.cast_injective h) nodup_hitNats

/-- The index list of a cons: the head's position when it reads the value, then the tail's. -/
private theorem hitNats_cons (a : Int) (xs : List Int) (p : Int) :
    hitNats (a :: xs) p = (if a = p then [0] else []) ++ List.map Nat.succ (hitNats xs p) := by
  simp only [hitNats, List.length_cons, List.range_succ_eq_map, List.filter_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.filter_map, Function.comp_def]
  by_cases h : a = p <;> simp [h]

/-- The index list counts the occurrences of the value. -/
private theorem hitNats_length (xs : List Int) (p : Int) :
    (hitNats xs p).length = (xs.filter (fun x => x = p)).length := by
  induction xs with
  | nil => simp [hitNats]
  | cons a xs ih =>
    rw [hitNats_cons, List.filter_cons, List.length_append, List.length_map, ih]
    by_cases h : a = p <;> simp [h, Nat.add_comm]

/-- The integer index list counts the occurrences of the value. -/
private theorem hits_length (xs : List Int) (p : Int) :
    (hits xs p).length = (xs.filter (fun x => x = p)).length := by
  simp only [hits, List.length_map, hitNats_length]

/-- The index list reads exactly the index set. -/
private theorem mem_hits {xs : List Int} {p : Int} {k : Int} :
    k ∈ hits xs p ↔ k ∈ Hits xs p := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hlt, hread⟩ := mem_hitNats.mp hm
    have hget : xs[m] = p := by
      have h := hread
      rw [List.getElem?_eq_getElem hlt] at h
      exact Option.some.inj h
    refine ⟨ofNat_mem_range hlt, ?_⟩
    show Ledger.nth xs (Int.ofNat m) = p
    rw [nth_ofNat_eq_getElem xs m hlt, hget]
  · intro h
    obtain ⟨hrange, hread⟩ := h
    obtain ⟨m, rfl⟩ := exists_ofNat_of_range hrange
    have hlt : m < xs.length := by
      have h := range_lt hrange
      rw [Ledger.length_eq, Int.ofNat_eq_natCast] at h
      have h2 : (m : ℤ) < (xs.length : ℤ) := h
      exact_mod_cast h2
    refine List.mem_map.mpr ⟨m, mem_hitNats.mpr ⟨hlt, ?_⟩, rfl⟩
    rw [List.getElem?_eq_getElem hlt, ← nth_ofNat_eq_getElem xs m hlt, hread]

/-- Distinct positions of a list with no repeats read distinct values. -/
private theorem eq_of_nth_eq {ys : List Int} (h : ys.Nodup) {k j : Int}
    (hk : k ∈ Ledger.Range (Ledger.length ys))
    (hj : j ∈ Ledger.Range (Ledger.length ys))
    (he : Ledger.nth ys k = Ledger.nth ys j) : k = j := by
  obtain ⟨i, rfl⟩ := exists_ofNat_of_range hk
  obtain ⟨l, rfl⟩ := exists_ofNat_of_range hj
  have hi : i < ys.length := by
    have h' := range_lt hk
    rw [Ledger.length_eq, Int.ofNat_eq_natCast] at h'
    have h2 : (i : ℤ) < (ys.length : ℤ) := h'
    exact_mod_cast h2
  have hl : l < ys.length := by
    have h' := range_lt hj
    rw [Ledger.length_eq, Int.ofNat_eq_natCast] at h'
    have h2 : (l : ℤ) < (ys.length : ℤ) := h'
    exact_mod_cast h2
  rw [nth_ofNat_eq_getElem ys i hi, nth_ofNat_eq_getElem ys l hl] at he
  have hinj := List.nodup_iff_injective_getElem.mp h
  have : (⟨i, hi⟩ : Fin ys.length) = ⟨l, hl⟩ := hinj (by simpa using he)
  have : i = l := congrArg Fin.val this
  rw [this]

/-- An enumeration of the index set has the index list's length. -/
private theorem count_length {xs : List Int} {p c : Int} (h : Count xs p c) :
    c = ((hits xs p).length : Int) := by
  obtain ⟨ys, -, ⟨⟨hlen, hmem⟩, hcover⟩, hdist⟩ := h
  have hnodup : ys.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : (Int.ofNat i.val) ∈ Ledger.Range c := by
      rw [← hlen]
      exact ofNat_mem_range i.isLt
    have hj : (Int.ofNat j.val) ∈ Ledger.Range c := by
      rw [← hlen]
      exact ofNat_mem_range j.isLt
    have he : Ledger.nth ys (Int.ofNat i.val) = Ledger.nth ys (Int.ofNat j.val) := by
      rw [nth_ofNat_eq_getElem ys i.val i.isLt, nth_ofNat_eq_getElem ys j.val j.isLt]
      exact hij
    have : (Int.ofNat i.val) = (Int.ofNat j.val) := hdist _ hi _ hj he
    exact Fin.ext (Int.ofNat_inj.mp this)
  have hmemiff : ∀ a : Int, a ∈ ys ↔ a ∈ hits xs p := by
    intro a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hk : (Int.ofNat i) ∈ Ledger.Range c := by
        rw [← hlen]
        exact ofNat_mem_range hi
      have hnth : Ledger.nth ys (Int.ofNat i) = ys[i] := nth_ofNat_eq_getElem ys i hi
      have hHits := hmem _ hk
      rw [hnth] at hHits
      exact mem_hits.mpr hHits
    · intro ha
      obtain ⟨k, hk, hnth⟩ := hcover a (mem_hits.mp ha)
      exact hnth ▸ nth_mem (by rwa [← hlen] at hk)
  have hperm : List.Perm ys (hits xs p) := by
    rw [List.perm_iff_count]
    intro a
    rw [hnodup.count, nodup_hits.count]
    by_cases ha : a ∈ ys
    · rw [ite_eq_left ha, ite_eq_left ((hmemiff a).mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha ((hmemiff a).mpr h))]
  have hlen' : ys.length = (hits xs p).length := hperm.length_eq
  have hlen'' : Ledger.length ys = ((hits xs p).length : Int) := by
    rw [Ledger.length_eq, hlen', Int.ofNat_eq_natCast]
  rw [← hlen]
  exact hlen''

/-- `Count` is the number of occurrences of the value. -/
theorem Count_iff (xs : List Int) (p c : Int) :
    Count xs p c ↔ ((xs.filter (fun x => x = p)).length : Int) = c := by
  constructor
  · intro h
    rw [← hits_length]
    exact (count_length h).symm
  · intro h
    have hc : Ledger.length (hits xs p) = c := by
      rw [Ledger.length_eq, hits_length]
      exact h
    refine ⟨hits xs p, Set.mem_univ _, ⟨⟨hc, ?_⟩, ?_⟩, ?_⟩
    · intro k hk
      exact mem_hits.mp (nth_mem (by rwa [← hc] at hk))
    · intro x hx
      have hx' : x ∈ hits xs p := mem_hits.mpr hx
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx'
      refine ⟨(Int.ofNat i), ?_, ?_⟩
      · rw [← hc]
        exact ofNat_mem_range hi
      · show Ledger.nth (hits xs p) (Int.ofNat i) = x
        rw [nth_ofNat_eq_getElem (hits xs p) i hi, hix]
    · intro k hk j hj hkj
      rw [← hc] at hk hj
      exact eq_of_nth_eq nodup_hits hk hj hkj

/-- `pow` at a non-negative exponent is the integer power. -/
private theorem pow_of_nonneg {a k : Int} (_h : 0 ≤ k) : pow a k = a ^ k.toNat := by
  simp only [pow, List.prod_replicate]

/-- `pow` at a negative exponent is one. -/
private theorem pow_of_neg {a k : Int} (h : ¬ 0 ≤ k) : pow a k = 1 := by
  have hz : k.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  simp only [pow, hz]
  rfl

/-- `pow` at an exponent at most zero is one. -/
private theorem pow_of_nonpos {a k : Int} (h : k ≤ 0) : pow a k = 1 := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact pow_of_neg (not_le.mpr hlt)
  · show (List.replicate (0 : Int).toNat a).prod = 1
    rfl

/-- `Divides` is divisibility. -/
private theorem divides_iff_dvd (a b : Int) : Divides a b ↔ a ∣ b := by
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Set.mem_univ _, hk⟩

/-- The exponent a `Valuation` reads is the factorisation's exponent at a positive prime. -/
theorem Valuation_iff_factorization {p m : Int} (hp : 1 < p) (hpi : Ledger.Irreducible p)
    (hm : m ≠ 0) (e : Int) :
    Valuation p m e ↔ (0 ≤ e ∧ e.toNat = m.natAbs.factorization p.natAbs) := by
  have hprime : Nat.Prime p.natAbs := prime_natAbs_of_ledger hpi
  have hp0 : 0 ≤ p := by omega
  have hpnat : p.natAbs = p.toNat := by
    have h1 : (p.natAbs : Int) = p := Int.natAbs_of_nonneg hp0
    have h2 : (p.toNat : Int) = p := Int.toNat_of_nonneg hp0
    exact_mod_cast h1.trans h2.symm
  have hM : m.natAbs ≠ 0 := fun h => hm (Int.natAbs_eq_zero.mp h)
  have hpow : ∀ k : Nat, ((p ^ k : Int).natAbs) = p.natAbs ^ k := by
    intro k
    rw [Int.natAbs_pow, hpnat]
  have hstep : ∀ d : Int, 0 ≤ d → pow p (1 + d) = p ^ (d.toNat + 1) := by
    intro d hd
    have hto : (1 + d).toNat = d.toNat + 1 := by omega
    rw [pow_of_nonneg (by omega), hto]
  constructor
  · rintro ⟨hdvd, hnot⟩
    have he : 0 ≤ e := by
      by_contra hneg
      have hneg' : e < 0 := not_le.mp hneg
      apply hnot
      refine ⟨m, Set.mem_univ _, ?_⟩
      rw [show pow p (1 + e) = 1 from pow_of_nonpos (by omega), one_mul]
    have hdvd' : p ^ e.toNat ∣ m := (divides_iff_dvd _ _).mp (by rwa [pow_of_nonneg he] at hdvd)
    have hle : e.toNat ≤ m.natAbs.factorization p.natAbs := by
      refine (Nat.Prime.pow_dvd_iff_le_factorization hprime hM).mp ?_
      rw [← hpow e.toNat]
      exact Int.natAbs_dvd_natAbs.mpr hdvd'
    have hnot' : ¬ (p ^ (e.toNat + 1) ∣ m) := by
      intro hd
      obtain ⟨k, hk⟩ := hd
      exact hnot ⟨k, Set.mem_univ _, by rw [hstep e he]; exact hk⟩
    have hlt : m.natAbs.factorization p.natAbs < e.toNat + 1 := by
      by_contra hge
      have hge' : e.toNat + 1 ≤ m.natAbs.factorization p.natAbs := not_lt.mp hge
      apply hnot'
      apply Int.natAbs_dvd_natAbs.mp
      rw [hpow (e.toNat + 1)]
      exact (Nat.Prime.pow_dvd_iff_le_factorization hprime hM).mpr hge'
    exact ⟨he, Nat.le_antisymm hle (Nat.lt_succ_iff.mp hlt)⟩
  · rintro ⟨he, hF⟩
    have hnat : p.natAbs ^ e.toNat ∣ m.natAbs :=
      (Nat.Prime.pow_dvd_iff_le_factorization hprime hM).mpr (by omega)
    refine ⟨?_, ?_⟩
    · rw [pow_of_nonneg he]
      refine (divides_iff_dvd _ _).mpr ?_
      have h2 : ((p ^ e.toNat : Int).natAbs) ∣ m.natAbs := by
        rw [hpow e.toNat]
        exact hnat
      exact Int.natAbs_dvd_natAbs.mp h2
    · intro hd
      obtain ⟨k, -, hk⟩ := hd
      rw [hstep e he] at hk
      have hnat' : p.natAbs ^ (e.toNat + 1) ∣ m.natAbs := by
        have : ((p ^ (e.toNat + 1) : Int).natAbs) ∣ m.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
        rwa [hpow (e.toNat + 1)] at this
      have := (Nat.Prime.pow_dvd_iff_le_factorization hprime hM).mp hnat'
      omega

/-- A prime's absolute value is the ledger's irreducible. -/
private theorem ledger_irreducible_of_prime {q : Nat} (hq : Nat.Prime q) :
    Ledger.Irreducible (q : Int) := by
  have hq1 : (q : Int) ≠ 1 := by
    have h := hq.ne_one
    intro hc
    exact h (by exact_mod_cast hc)
  have hqm1 : (q : Int) ≠ 0 - 1 := by
    have h : (0 : Int) < (q : Int) := by exact_mod_cast hq.pos
    intro hc
    omega
  refine ⟨⟨hq1, hqm1⟩, ?_⟩
  intro d _ hd
  obtain ⟨k, hk⟩ := (divides_iff_dvd d (q : Int)).mp hd
  have hdvd : d.natAbs ∣ q := by
    have hcast : (q : Int).natAbs = q := Int.natAbs_natCast q
    have := Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
    rwa [hcast] at this
  have hcase := hq.eq_one_or_self_of_dvd d.natAbs hdvd
  rcases Int.natAbs_eq d with h | h
  · rcases hcase with h1 | hq'
    · exact Or.inl (Or.inl (Or.inl (by rw [h, h1]; norm_num)))
    · exact Or.inl (Or.inr (by rw [h, hq']))
  · rcases hcase with h1 | hq'
    · exact Or.inl (Or.inl (Or.inr (by rw [h, h1]; norm_num)))
    · exact Or.inr (by rw [h, hq']; ring)

/-- The product of the prime list, read as integers, is the number. -/
private theorem prod_map_natCast (l : List Nat) :
    List.prod (List.map (fun q : Nat => (q : Int)) l) = (l.prod : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show (a : Int) * List.prod (List.map (fun q : Nat => (q : Int)) t) = ((a * t.prod : Nat) : Int)
    rw [ih, Nat.cast_mul]

/-- The finite-support exponent formula: the factorisation's counts are the valuations. -/
theorem Exponent_formula :
    ∀ n : ℤ, n ∈ (Set.univ : Set ℤ) → ((1 : ℤ) < n →
      (∃ xs : List ℤ, xs ∈ (Set.univ : Set (List ℤ)) ∧
        (((List.prod xs) = n ∧ Ledger.All_irreducible xs) ∧
          (∀ p : ℤ, p ∈ (Set.univ : Set ℤ) → ((1 : ℤ) < p ∧ Ledger.Irreducible p) →
            (∀ e : ℤ, e ∈ (Set.univ : Set ℤ) → (Valuation p n e →
              (Count xs p e ∧
                (∀ e2 : ℤ, e2 ∈ (Set.univ : Set ℤ) →
                  (Count xs p e2 → e2 = e))))))))) := by
  intro n _ hn
  have hn0 : n ≠ 0 := by omega
  have hN : n.natAbs ≠ 0 := fun h => hn0 (Int.natAbs_eq_zero.mp h)
  have hncast : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (by omega)
  refine ⟨List.map (fun q : Nat => (q : Int)) (Nat.primeFactorsList n.natAbs), Set.mem_univ _,
    ⟨⟨?hprod, ?hirr⟩, ?hcount⟩⟩
  · rw [prod_map_natCast, Nat.prod_primeFactorsList hN]
    exact hncast
  · show Ledger.All (fun x => Ledger.Irreducible x) _
    rw [all_iff_mem]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact ledger_irreducible_of_prime ((Nat.mem_primeFactorsList hN).mp hq).1
  · intro p _ ⟨hp1, hpi⟩ e _ hv
    have hval := (Valuation_iff_factorization hp1 hpi hn0 e).mp hv
    obtain ⟨he0, heF⟩ := hval
    have hp0 : (0 : Int) < p := by omega
    have htoNat : p.toNat = p.natAbs := by omega
    have hpcast : (p.toNat : Int) = p := Int.toNat_of_nonneg (le_of_lt hp0)
    have hcount : (List.filter (fun x => x = p)
        (List.map (fun q : Nat => (q : Int)) (Nat.primeFactorsList n.natAbs))).length
        = n.natAbs.factorization p.natAbs := by
      rw [← List.countP_eq_length_filter]
      simp only [List.countP_map, Function.comp_def]
      have hcongr : List.countP (fun q : Nat => decide ((q : Int) = p))
            (Nat.primeFactorsList n.natAbs)
          = List.countP (fun q : Nat => q == p.toNat) (Nat.primeFactorsList n.natAbs) := by
        apply List.countP_congr
        intro q _
        rw [decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun h => by
          have hc : (q : Int) = (p.toNat : Int) := by rw [h, hpcast]
          exact Nat.cast_injective hc, fun h => by rw [h, hpcast]⟩
      rw [hcongr, ← List.count_eq_countP, htoNat]
      exact Nat.primeFactorsList_count_eq
    have heF' : (n.natAbs.factorization p.natAbs : Int) = e := by
      rw [← heF]
      exact Int.toNat_of_nonneg he0
    constructor
    · refine (Count_iff _ p e).mpr ?_
      rw [hcount, heF']
    · intro e2 _ hc2
      have h2 : (n.natAbs.factorization p.natAbs : Int) = e2 := by
        rw [← hcount]
        exact (Count_iff _ p e2).mp hc2
      rw [← h2, heF']

/-- The least of two non-negative integers, as a `Nat` index. -/
private theorem toNat_imin {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (imin a b).toNat = min a.toNat b.toNat := by
  rw [imin]
  by_cases h : a ≤ b
  · rw [ite_eq_left h, min_eq_left (by omega)]
  · rw [ite_eq_right h, min_eq_right (by omega)]

/-- The greatest of two non-negative integers, as a `Nat` index. -/
private theorem toNat_imax {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (imax a b).toNat = max a.toNat b.toNat := by
  rw [imax]
  by_cases h : b ≤ a
  · rw [ite_eq_left h, max_eq_left (by omega)]
  · rw [ite_eq_right h, max_eq_right (by omega)]

/-- The gcd's exponent is the lesser of the two exponents: the min corollary. -/
theorem Gcd_exponents :
    ∀ a : ℤ, a ∈ (Set.univ : Set ℤ) → ∀ b : ℤ, b ∈ (Set.univ : Set ℤ) →
      ((1 : ℤ) < a ∧ (1 : ℤ) < b) →
      (∀ d : ℤ, d ∈ (Set.univ : Set ℤ) → Is_gcd a b d →
        (∀ p : ℤ, p ∈ (Set.univ : Set ℤ) → ((1 : ℤ) < p ∧ Ledger.Irreducible p) →
          (∀ e1 : ℤ, e1 ∈ (Set.univ : Set ℤ) → ∀ e2 : ℤ, e2 ∈ (Set.univ : Set ℤ) →
            (Valuation p a e1 ∧ Valuation p b e2) →
            Valuation p d (imin e1 e2)))) := by
  intro a _ b _ ⟨ha1, hb1⟩ d _ hd p _ ⟨hp1, hpi⟩ e1 _ e2 _ ⟨hv1, hv2⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have haN : a.natAbs ≠ 0 := fun h => ha0 (Int.natAbs_eq_zero.mp h)
  have hbN : b.natAbs ≠ 0 := fun h => hb0 (Int.natAbs_eq_zero.mp h)
  obtain ⟨he1, he1F⟩ := (Valuation_iff_factorization hp1 hpi ha0 e1).mp hv1
  obtain ⟨he2, he2F⟩ := (Valuation_iff_factorization hp1 hpi hb0 e2).mp hv2
  obtain ⟨⟨hda, hdb⟩, huniv⟩ := hd
  have hd0 : d ≠ 0 := by
    intro h
    have hz : a = 0 := by
      obtain ⟨k, hk⟩ := (divides_iff_dvd d a).mp hda
      rw [h, zero_mul] at hk
      exact hk
    omega
  have hgcd : Nat.gcd a.natAbs b.natAbs = d.natAbs := by
    apply Nat.dvd_antisymm
    · have hca : Divides ((Nat.gcd a.natAbs b.natAbs : Nat) : Int) a :=
        (divides_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp (by
          rw [Int.natAbs_natCast]
          exact Nat.gcd_dvd_left _ _))
      have hcb : Divides ((Nat.gcd a.natAbs b.natAbs : Nat) : Int) b :=
        (divides_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp (by
          rw [Int.natAbs_natCast]
          exact Nat.gcd_dvd_right _ _))
      have hcd := huniv _ (Set.mem_univ _) ⟨hca, hcb⟩
      have := Int.natAbs_dvd_natAbs.mpr ((divides_iff_dvd _ _).mp hcd)
      rwa [Int.natAbs_natCast] at this
    · exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ((divides_iff_dvd _ _).mp hda))
        (Int.natAbs_dvd_natAbs.mpr ((divides_iff_dvd _ _).mp hdb))
  refine (Valuation_iff_factorization hp1 hpi hd0 (imin e1 e2)).mpr ⟨?_, ?_⟩
  · rw [imin]
    by_cases h : e1 ≤ e2
    · rw [ite_eq_left h]; exact he1
    · rw [ite_eq_right h]; exact he2
  · have hf : d.natAbs.factorization p.natAbs
        = min (a.natAbs.factorization p.natAbs) (b.natAbs.factorization p.natAbs) := by
      rw [← hgcd, Nat.factorization_gcd haN hbN, Finsupp.inf_apply]
    rw [hf, ← he1F, ← he2F]
    exact toNat_imin he1 he2

/-- The lcm's exponent is the greater of the two exponents: the max corollary. -/
theorem Lcm_exponents :
    ∀ a : ℤ, a ∈ (Set.univ : Set ℤ) → ∀ b : ℤ, b ∈ (Set.univ : Set ℤ) →
      ((1 : ℤ) < a ∧ (1 : ℤ) < b) →
      (∀ m : ℤ, m ∈ (Set.univ : Set ℤ) → Is_lcm a b m →
        (∀ p : ℤ, p ∈ (Set.univ : Set ℤ) → ((1 : ℤ) < p ∧ Ledger.Irreducible p) →
          (∀ e1 : ℤ, e1 ∈ (Set.univ : Set ℤ) → ∀ e2 : ℤ, e2 ∈ (Set.univ : Set ℤ) →
            (Valuation p a e1 ∧ Valuation p b e2) →
            Valuation p m (imax e1 e2)))) := by
  intro a _ b _ ⟨ha1, hb1⟩ m _ hm p _ ⟨hp1, hpi⟩ e1 _ e2 _ ⟨hv1, hv2⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have haN : a.natAbs ≠ 0 := fun h => ha0 (Int.natAbs_eq_zero.mp h)
  have hbN : b.natAbs ≠ 0 := fun h => hb0 (Int.natAbs_eq_zero.mp h)
  obtain ⟨he1, he1F⟩ := (Valuation_iff_factorization hp1 hpi ha0 e1).mp hv1
  obtain ⟨he2, he2F⟩ := (Valuation_iff_factorization hp1 hpi hb0 e2).mp hv2
  obtain ⟨⟨hma, hmb⟩, huniv⟩ := hm
  have hm0 : m ≠ 0 := by
    intro h
    have hca : Divides a (a * b) := (divides_iff_dvd _ _).mpr ⟨b, by ring⟩
    have hcb : Divides b (a * b) := (divides_iff_dvd _ _).mpr ⟨a, by ring⟩
    have hcm := huniv (a * b) (Set.mem_univ _) ⟨hca, hcb⟩
    obtain ⟨k, hk⟩ := (divides_iff_dvd m (a * b)).mp hcm
    rw [h, zero_mul] at hk
    nlinarith
  have hlcm : Nat.lcm a.natAbs b.natAbs = m.natAbs := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr ((divides_iff_dvd _ _).mp hma))
        (Int.natAbs_dvd_natAbs.mpr ((divides_iff_dvd _ _).mp hmb))
    · have hca : Divides a ((Nat.lcm a.natAbs b.natAbs : Nat) : Int) :=
        (divides_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp (by
          rw [Int.natAbs_natCast]
          exact Nat.dvd_lcm_left _ _))
      have hcb : Divides b ((Nat.lcm a.natAbs b.natAbs : Nat) : Int) :=
        (divides_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp (by
          rw [Int.natAbs_natCast]
          exact Nat.dvd_lcm_right _ _))
      have hcm := huniv _ (Set.mem_univ _) ⟨hca, hcb⟩
      have := Int.natAbs_dvd_natAbs.mpr ((divides_iff_dvd _ _).mp hcm)
      rwa [Int.natAbs_natCast] at this
  refine (Valuation_iff_factorization hp1 hpi hm0 (imax e1 e2)).mpr ⟨?_, ?_⟩
  · rw [imax]
    by_cases h : e2 ≤ e1
    · rw [ite_eq_left h]; exact he1
    · rw [ite_eq_right h]; exact he2
  · have hf : m.natAbs.factorization p.natAbs
        = max (a.natAbs.factorization p.natAbs) (b.natAbs.factorization p.natAbs) := by
      rw [← hlcm, Nat.factorization_lcm haN hbN, Finsupp.sup_apply]
    rw [hf, ← he1F, ← he2F]
    exact toNat_imax he1 he2

end Test.Seq
namespace Test.Seq

/-! ### Images

`image` is the ledger's `Image`: the value `R` pairs with each element of the sequence, and `{}`
where it pairs none, so the symbol is total. A pair is the two-element sequence `[d, c]`, and the
relation is a set of such sequences. `Image_nth` carries the totality premise the pair it names
needs: at an index `R` pairs nothing the value is `{}`, and no `y` is in `R` with it. -/

/-- The ledger's `Image`: the second component of the pair `R` holds for each element, and `{}` at
the elements `R` pairs with none. -/
noncomputable def image (R : Set (List (Set Int))) (xs : List (Set Int)) : List (Set Int) :=
  open Classical in
  xs.map (fun x => if h : ∃ y, [x, y] ∈ R then Classical.choose h else {})

/-- `Image` reads as many entries as the sequence it images. -/
theorem Image_length :
    ∀ R : Set (List (Set Int)), R ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
      ∀ xs : List (Set Int), Ledger.length (image R xs) = Ledger.length xs := by
  intro R _ xs
  rw [image, Ledger.length_eq, Ledger.length_eq, List.length_map]

/-- At an index in `Range (length xs)` that `R` pairs, `Image` reads the second component of a pair
`R` holds for the element there. The totality premise is the pair's: where `R` pairs nothing the
value is `{}` and no pair states it. -/
theorem Image_nth :
    ∀ R : Set (List (Set Int)), R ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
      ∀ xs : List (Set Int), ∀ k : Int, k ∈ Ledger.Range (Ledger.length xs) →
        (∀ j, j ∈ Ledger.Range (Ledger.length xs) →
          ∃ y : Set Int, y ∈ 𝒫 (Set.univ : Set ℤ) ∧ [Ledger.nth xs j, y] ∈ R) →
        ∃ y : Set Int, y ∈ 𝒫 (Set.univ : Set ℤ) ∧
          ([Ledger.nth xs k, y] ∈ R ∧ Ledger.nth (image R xs) k = y) := by
  intro R _ xs k hk htot
  classical
  let f : Set Int → Set Int :=
    fun x => if h : ∃ y, [x, y] ∈ R then Classical.choose h else {}
  have hnonneg : 0 ≤ k := range_nonneg hk
  have hnat : k.toNat < xs.length := by
    have hlt : k < Ledger.length xs := range_lt hk
    rw [Ledger.length_eq, Int.ofNat_eq_natCast] at hlt
    have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hnonneg
    rw [← hk'] at hlt
    exact_mod_cast hlt
  have hk_eq : Int.ofNat k.toNat = k := ofNat_toNat hnonneg
  have hx : Ledger.nth xs k = xs[k.toNat] := by
    conv_lhs => rw [← hk_eq]
    rw [nth_ofNat_eq_getElem xs k.toNat hnat]
  have himage : Ledger.nth (image R xs) k = f xs[k.toNat] := by
    conv_lhs => rw [image, ← hk_eq]
    rw [nth_ofNat_eq_getElem (xs.map f) k.toNat (by simpa using hnat), List.getElem_map]
  have hex : ∃ y, [Ledger.nth xs k, y] ∈ R := by
    obtain ⟨y, -, hpair⟩ := htot k hk
    exact ⟨y, hpair⟩
  refine ⟨Classical.choose hex, Set.subset_univ _, Classical.choose_spec hex, ?_⟩
  have hf : f xs[k.toNat] =
      (if h : ∃ y, [Ledger.nth xs k, y] ∈ R then Classical.choose h else {}) := by
    rw [hx]
  rw [himage, hf, dite_eq_left hex]

end Test.Seq

namespace Test.Seq

/-! ### Counting

The ledger's `Card_of` and three structural laws over it: two enumerations of one set have one
length, two disjoint enumerated sets enumerate by the concatenation, and a set partitioned into
`q` enumerated blocks of `m` members has `m * q` members. The laws mention `List`, `Set` and
`Ledger.nth` alone — no group, subgroup, coset, operation or divisor — because they are the
structural base `std/set/cardinality.ledger` counts with, not a fact of any algebra. -/

/-- The ledger's `Card_of`: the sequence has length `n`, every index below `n` reads a member of
`A`, every member of `A` is read, and two indices that read one element are one index. -/
abbrev Card_of {α : Type} [Inhabited α] (A : Set α) (xs : List α) (n : ℤ) : Prop :=
  (((Ledger.length xs = n ∧ ∀ k, k ∈ Ledger.Range n → Ledger.nth xs k ∈ A) ∧
      ∀ x, x ∈ A → ∃ k, k ∈ Ledger.Range n ∧ Ledger.nth xs k = x) ∧
    ∀ k, k ∈ Ledger.Range n → ∀ j, j ∈ Ledger.Range n →
      Ledger.nth xs k = Ledger.nth xs j → k = j)

/-- `length` of an appended sequence is the sum of the two lengths. The ledger states the induction
this needs over `Seq Int` (`seq_induction`), and a `Seq (Set Int)` law is not an instance of it. -/
theorem Length_append {α : Type} (xs ys : List α) :
    Ledger.length (xs ++ ys) = Ledger.length xs + Ledger.length ys := by
  induction xs with
  | nil => simp [Ledger.length]
  | cons x xs ih =>
    show 1 + Ledger.length (xs ++ ys) = (1 + Ledger.length xs) + Ledger.length ys
    rw [ih]
    ring

/-- A `length` is non-negative. -/
private theorem length_nonneg {α : Type} : ∀ xs : List α, 0 ≤ Ledger.length xs
  | [] => by simp [Ledger.length]
  | _ :: xs => by
    show 0 ≤ 1 + Ledger.length xs
    have := length_nonneg xs
    omega

/-- An index in `Range (length xs)` is a `Nat` below the length. -/
private theorem toNat_lt_of_range {α : Type} {xs : List α} {t : ℤ}
    (h : t ∈ Ledger.Range (Ledger.length xs)) : t.toNat < xs.length := by
  have hk : (t.toNat : ℤ) = t := ofNat_toNat (range_nonneg h)
  have hlt : t < (xs.length : ℤ) := by
    rw [Ledger.length_eq, Int.ofNat_eq_natCast] at h
    exact range_lt h
  have : (t.toNat : ℤ) < (xs.length : ℤ) := by rw [hk]; exact hlt
  exact_mod_cast this

/-- A `Nat` below the length is an index in `Range (length xs)`. -/
private theorem ofNat_mem_range_list {α : Type} {xs : List α} {i : Nat} (h : i < xs.length) :
    (Int.ofNat i) ∈ Ledger.Range (Ledger.length xs) := by
  have hi : (i : ℤ) ∈ Ledger.Range (Ledger.length xs) := by
    rw [Ledger.length_eq, Int.ofNat_eq_natCast]
    exact mem_Range_of_bounds (by exact_mod_cast Nat.zero_le i) (by exact_mod_cast h)
  simpa using hi

/-- An index in `Range (length xs)` reads a member of the list. -/
private theorem nth_mem_list {α : Type} [Inhabited α] {xs : List α} {j : ℤ}
    (h : j ∈ Ledger.Range (Ledger.length xs)) : Ledger.nth xs j ∈ xs := by
  have hnat := toNat_lt_of_range h
  rw [← ofNat_toNat (range_nonneg h), nth_ofNat_eq_getElem xs j.toNat hnat]
  exact List.getElem_mem hnat

/-- Two non-negative integers whose `Nat`s agree are equal. -/
private theorem eq_of_toNat_eq {t j : ℤ} (h : t.toNat = j.toNat) (ht : 0 ≤ t) (hj : 0 ≤ j) :
    t = j := by
  rw [← ofNat_toNat ht, ← ofNat_toNat hj, h]

/-- A `Nodup` list reads distinct indices as distinct elements. -/
private theorem nth_inj_of_nodup {α : Type} [Inhabited α] {zs : List α} (hnd : zs.Nodup)
    {n : ℤ} (hlen : Ledger.length zs = n) {t j : ℤ}
    (ht : t ∈ Ledger.Range n) (hj : j ∈ Ledger.Range n)
    (heq : Ledger.nth zs t = Ledger.nth zs j) : t = j := by
  have ht' : t ∈ Ledger.Range (Ledger.length zs) := by rw [hlen]; exact ht
  have hj' : j ∈ Ledger.Range (Ledger.length zs) := by rw [hlen]; exact hj
  have htn := toNat_lt_of_range ht'
  have hjn := toNat_lt_of_range hj'
  have hget : zs[t.toNat] = zs[j.toNat] := by
    rw [← nth_ofNat_eq_getElem zs t.toNat htn, ← nth_ofNat_eq_getElem zs j.toNat hjn,
      ofNat_toNat (range_nonneg ht'), ofNat_toNat (range_nonneg hj')]
    exact heq
  exact eq_of_toNat_eq ((hnd.getElem_inj_iff).mp hget) (range_nonneg ht') (range_nonneg hj')

/-- The members a `Card_of` enumeration reads are the members of the set it counts. -/
theorem Card_of_mem {α : Type} [Inhabited α] {A : Set α} {xs : List α} {n : ℤ}
    (h : Card_of A xs n) : ∀ x, x ∈ xs ↔ x ∈ A := by
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
    have hrange : (Int.ofNat i) ∈ Ledger.Range n := by
      rw [← h.1.1.1]
      exact ofNat_mem_range_list hi
    have hread := h.1.1.2 (Int.ofNat i) hrange
    rw [nth_ofNat_eq_getElem xs i hi, hget] at hread
    exact hread
  · intro hx
    obtain ⟨k, hk, hread⟩ := h.1.2 x hx
    rw [← hread]
    exact nth_mem_list (by rw [h.1.1.1]; exact hk)

/-- A `Card_of` enumeration reads distinct elements, so its list is `Nodup`. -/
theorem Card_of_nodup {α : Type} [Inhabited α] {A : Set α} {xs : List α} {n : ℤ}
    (h : Card_of A xs n) : xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : (Int.ofNat i.1) ∈ Ledger.Range n := by
    rw [← h.1.1.1]
    exact ofNat_mem_range_list i.2
  have hj : (Int.ofNat j.1) ∈ Ledger.Range n := by
    rw [← h.1.1.1]
    exact ofNat_mem_range_list j.2
  have hread : Ledger.nth xs (Int.ofNat i.1) = Ledger.nth xs (Int.ofNat j.1) := by
    rw [nth_ofNat_eq_getElem xs i.1 i.2, nth_ofNat_eq_getElem xs j.1 j.2]
    exact hij
  have heq := h.2 _ hi _ hj hread
  exact Fin.ext (Int.ofNat.inj heq)

/-- Two enumerations of one set have one length: the pigeonhole, over the two enumerations. -/
theorem Card_of_unique :
    ∀ D, D ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ xs : List (Set ℤ), ∀ ys : List (Set ℤ), ∀ n, n ∈ (Set.univ : Set ℤ) →
        ∀ k, k ∈ (Set.univ : Set ℤ) → Card_of D xs n → Card_of D ys k → n = k := by
  intro D _ xs ys n _ k _ h1 h2
  classical
  have hn : n = (xs.length : ℤ) := by rw [← h1.1.1.1, Ledger.length_eq, Int.ofNat_eq_natCast]
  have hk : k = (ys.length : ℤ) := by rw [← h2.1.1.1, Ledger.length_eq, Int.ofNat_eq_natCast]
  have hsets : xs.toFinset = ys.toFinset := by
    ext x
    rw [List.mem_toFinset, List.mem_toFinset, Card_of_mem h1, Card_of_mem h2]
  have hlen : xs.length = ys.length := by
    rw [← List.toFinset_card_of_nodup (Card_of_nodup h1),
      ← List.toFinset_card_of_nodup (Card_of_nodup h2), hsets]
  omega

/-- `nth` below the first sequence's length reads the appended sequence's first component. The
ledger states the same equation as the rule `nth_append_left`, which emits this theorem. -/
theorem Nth_append_left {α : Type} [Inhabited α] (xs ys : List α) (t : ℤ)
    (ht : t ∈ Ledger.Range (Ledger.length xs)) :
    Ledger.nth (xs ++ ys) t = Ledger.nth xs t := by
  have hnat := toNat_lt_of_range ht
  have hnat' : t.toNat < (xs ++ ys).length := by
    rw [List.length_append]
    omega
  rw [← ofNat_toNat (range_nonneg ht), nth_ofNat_eq_getElem (xs ++ ys) t.toNat hnat',
    nth_ofNat_eq_getElem xs t.toNat hnat, List.getElem_append_left hnat]

/-- `nth` at the first length plus an index of the second reads the second component. The ledger
states the same equation as the rule `nth_append_right`, which emits this theorem. -/
theorem Nth_append_right {α : Type} [Inhabited α] (xs ys : List α) (j : ℤ)
    (hj : j ∈ Ledger.Range (Ledger.length ys)) :
    Ledger.nth (xs ++ ys) (Ledger.length xs + j) = Ledger.nth ys j := by
  have hnat := toNat_lt_of_range hj
  have hlen : Ledger.length xs = Int.ofNat xs.length := Ledger.length_eq xs
  have hsum : Ledger.length xs + j = Int.ofNat (j.toNat + xs.length) := by
    rw [hlen]
    have hadd : Int.ofNat (j.toNat + xs.length) = Int.ofNat j.toNat + Int.ofNat xs.length :=
      Int.natCast_add j.toNat xs.length
    rw [hadd, ofNat_toNat (range_nonneg hj)]
    omega
  have hbound : j.toNat + xs.length < (xs ++ ys).length := by
    rw [List.length_append]
    omega
  have hstep : (xs ++ ys)[j.toNat + xs.length]'hbound = ys[j.toNat] :=
    (List.getElem_append_right' xs hnat).symm
  calc Ledger.nth (xs ++ ys) (Ledger.length xs + j)
      = Ledger.nth (xs ++ ys) (Int.ofNat (j.toNat + xs.length)) := by rw [hsum]
    _ = (xs ++ ys)[j.toNat + xs.length]'hbound := nth_ofNat_eq_getElem (xs ++ ys) _ hbound
    _ = ys[j.toNat] := hstep
    _ = Ledger.nth ys (Int.ofNat j.toNat) := (nth_ofNat_eq_getElem ys _ hnat).symm
    _ = Ledger.nth ys j := by rw [ofNat_toNat (range_nonneg hj)]

/-- Two disjoint enumerated sets enumerate by the concatenation of their enumerations. -/
theorem Card_append :
    ∀ D, D ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ C, C ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
        ∀ xs : List (Set ℤ), ∀ ys : List (Set ℤ), ∀ m, m ∈ (Set.univ : Set ℤ) →
          ∀ k, k ∈ (Set.univ : Set ℤ) → Card_of D xs m → Card_of C ys k →
            (∀ x, x ∈ D → ¬(x ∈ C)) → Card_of (D ∪ C) (xs ++ ys) (m + k) := by
  intro D _ C _ xs ys m _ k _ h1 h2 h3
  have hlen : Ledger.length (xs ++ ys) = m + k := by
    rw [Length_append, h1.1.1.1, h2.1.1.1]
  refine And.intro (And.intro (And.intro ?_ ?_) ?_) ?_
  · exact hlen
  · intro t ht
    have hmem : Ledger.nth (xs ++ ys) t ∈ xs ++ ys := by
      apply nth_mem_list
      rw [hlen]
      exact ht
    rcases List.mem_append.mp hmem with hx | hx
    · exact Or.inl ((Card_of_mem h1 _).mp hx)
    · exact Or.inr ((Card_of_mem h2 _).mp hx)
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨t, ht, hread⟩ := h1.1.2 x hx
      have ht' : t ∈ Ledger.Range (Ledger.length xs) := by rw [h1.1.1.1]; exact ht
      have ht0 : 0 ≤ t := range_nonneg ht
      have htm : t < m := range_lt ht
      have hk0 : 0 ≤ k := by rw [← h2.1.1.1]; exact length_nonneg ys
      have hread' : Ledger.nth (xs ++ ys) t = x := by
        rw [Nth_append_left xs ys t ht', hread]
      exact ⟨t, mem_Range_of_bounds ht0 (by omega), hread'⟩
    · obtain ⟨j, hj, hread⟩ := h2.1.2 x hx
      have hj' : j ∈ Ledger.Range (Ledger.length ys) := by rw [h2.1.1.1]; exact hj
      have hj0 : 0 ≤ j := range_nonneg hj
      have hjk : j < k := range_lt hj
      have hxs0 : 0 ≤ Ledger.length xs := length_nonneg xs
      have hxsm : Ledger.length xs = m := h1.1.1.1
      have hread' : Ledger.nth (xs ++ ys) (Ledger.length xs + j) = x := by
        rw [Nth_append_right xs ys j hj', hread]
      exact ⟨Ledger.length xs + j, mem_Range_of_bounds (by omega) (by omega), hread'⟩
  · intro t ht j hj heq
    have hnd : (xs ++ ys).Nodup := by
      rw [List.nodup_append]
      exact ⟨Card_of_nodup h1, Card_of_nodup h2,
        fun a ha b hb hab => h3 a ((Card_of_mem h1 a).mp ha) (hab ▸ ((Card_of_mem h2 b).mp hb))⟩
    exact nth_inj_of_nodup hnd hlen ht hj heq

/-- `xs` enumerates `A`'s blocks; each block has `m` members; the blocks are pairwise disjoint and
cover `A`. Then `A` has `m * xs.length` members, by induction on the list of blocks, the head
block appended to the tail's enumeration. -/
private theorem card_partition_list (m : ℤ) :
    ∀ (xs : List (Set (Set ℤ))) (A : Set (Set ℤ)),
      xs.Nodup →
      (∀ b ∈ xs, ∃ ys : List (Set ℤ), Card_of b ys m) →
      (∀ b ∈ xs, ∀ c ∈ xs, b ≠ c → ∀ x, x ∈ b → x ∉ c) →
      (∀ b ∈ xs, ∀ x, x ∈ b → x ∈ A) →
      (∀ x, x ∈ A → ∃ b ∈ xs, x ∈ b) →
      ∃ zs : List (Set ℤ), Card_of A zs (m * (xs.length : ℤ))
  | [], A, _, _, _, _, hcover => by
    have hempty : ∀ x, x ∈ A → False := by
      intro x hx
      obtain ⟨b, hb, -⟩ := hcover x hx
      exact List.not_mem_nil hb
    have h0 : m * ((([] : List (Set ℤ)).length : Nat) : ℤ) = 0 := by simp
    refine ⟨[], ?_⟩
    refine And.intro (And.intro (And.intro ?_ ?_) ?_) ?_
    · simp [Ledger.length]
    · intro t ht
      have hlt := range_lt ht
      have hge := range_nonneg ht
      omega
    · intro x hx
      exact (hempty x hx).elim
    · intro t ht
      have hlt := range_lt ht
      have hge := range_nonneg ht
      omega
  | b :: bs, A, hnd, hcard, hdisj, hsub, hcover => by
    obtain ⟨ys, hys⟩ := hcard b List.mem_cons_self
    have hbnot : b ∉ bs := (List.nodup_cons.mp hnd).1
    have hnd' : bs.Nodup := (List.nodup_cons.mp hnd).2
    obtain ⟨zs, hzs⟩ :=
      card_partition_list m bs {x ∈ A | x ∉ b} hnd'
        (fun c hc => hcard c (List.mem_cons_of_mem b hc))
        (fun c hc d hd => hdisj c (List.mem_cons_of_mem b hc) d (List.mem_cons_of_mem b hd))
        (fun c hc x hx =>
          ⟨hsub c (List.mem_cons_of_mem b hc) x hx,
            hdisj c (List.mem_cons_of_mem b hc) b List.mem_cons_self
              (fun h => hbnot (h ▸ hc)) x hx⟩)
        (fun x hx => by
          obtain ⟨c, hc, hxc⟩ := hcover x hx.1
          rcases List.mem_cons.mp hc with rfl | hc
          · exact absurd hxc hx.2
          · exact ⟨c, hc, hxc⟩)
    have hw : Card_of (b ∪ {x ∈ A | x ∉ b}) (ys ++ zs) (m + m * (bs.length : ℤ)) :=
      Card_append b (fun x _ y _ => Set.mem_univ y) {x ∈ A | x ∉ b}
        (fun x _ y _ => Set.mem_univ y) ys zs m (Set.mem_univ m) (m * (bs.length : ℤ))
        (Set.mem_univ _) hys hzs (fun x hx hx' => hx'.2 hx)
    have hA : b ∪ {x ∈ A | x ∉ b} = A := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hsub b List.mem_cons_self x hx
        · exact hx.1
      · intro hx
        by_cases hxb : x ∈ b
        · exact Or.inl hxb
        · exact Or.inr ⟨hx, hxb⟩
    rw [hA] at hw
    have harith : m * ((b :: bs).length : ℤ) = m + m * (bs.length : ℤ) := by
      simp only [List.length_cons]
      push_cast
      ring
    exact ⟨ys ++ zs, by rw [harith]; exact hw⟩

/-- A set partitioned into `q` disjoint blocks of `m` members each has `m * q` members. -/
theorem Card_partition :
    ∀ Blocks, Blocks ∈ 𝒫 (𝒫 (𝒫 (Set.univ : Set ℤ))) →
      ∀ xs : List (Set (Set ℤ)), ∀ A, A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
        ∀ q, q ∈ (Set.univ : Set ℤ) → ∀ m, m ∈ (Set.univ : Set ℤ) →
          Card_of Blocks xs q →
            (∀ k, k ∈ Ledger.Range q →
              ∃ ys : List (Set ℤ), ys ∈ (Set.univ : Set (List (Set ℤ))) ∧
                Card_of (Ledger.nth xs k) ys m) →
            (∀ k, k ∈ Ledger.Range q → ∀ j, j ∈ Ledger.Range q →
              k = j ∨ ∀ x, x ∈ Ledger.nth xs k → ¬(x ∈ Ledger.nth xs j)) →
            (∀ k, k ∈ Ledger.Range q → ∀ x, x ∈ Ledger.nth xs k → x ∈ A) →
            (∀ x, x ∈ A → ∃ k, k ∈ Ledger.Range q ∧ x ∈ Ledger.nth xs k) →
            ∃ zs : List (Set ℤ), zs ∈ (Set.univ : Set (List (Set ℤ))) ∧ Card_of A zs (m * q) := by
  intro Blocks _ xs A _ q _ m _ h1 h2 h3 h4 h5
  have hlen : Ledger.length xs = q := h1.1.1.1
  have hcard : ∀ b ∈ xs, ∃ ys : List (Set ℤ), Card_of b ys m := by
    intro b hb
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
    have hrange : (Int.ofNat i) ∈ Ledger.Range q := by
      rw [← hlen]
      exact ofNat_mem_range_list hi
    obtain ⟨ys, -, hread⟩ := h2 (Int.ofNat i) hrange
    rw [nth_ofNat_eq_getElem xs i hi, hget] at hread
    exact ⟨ys, hread⟩
  have hdisj : ∀ b ∈ xs, ∀ c ∈ xs, b ≠ c → ∀ x, x ∈ b → x ∉ c := by
    intro b hb c hc hne x hx hy
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
    have hni : Ledger.nth xs (Int.ofNat i) = xs[i] := nth_ofNat_eq_getElem xs i hi
    have hnj : Ledger.nth xs (Int.ofNat j) = xs[j] := nth_ofNat_eq_getElem xs j hj
    have hri : (Int.ofNat i) ∈ Ledger.Range q := by
      rw [← hlen]
      exact ofNat_mem_range_list hi
    have hrj : (Int.ofNat j) ∈ Ledger.Range q := by
      rw [← hlen]
      exact ofNat_mem_range_list hj
    rcases h3 (Int.ofNat i) hri (Int.ofNat j) hrj with heq | hdj
    · exact absurd (by rw [← hbi, ← hcj, ← hni, ← hnj, heq]) hne
    · refine hdj x ?_ ?_
      · rw [hni, hbi]; exact hx
      · rw [hnj, hcj]; exact hy
  have hsub : ∀ b ∈ xs, ∀ x, x ∈ b → x ∈ A := by
    intro b hb x hx
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
    have hri : (Int.ofNat i) ∈ Ledger.Range q := by
      rw [← hlen]
      exact ofNat_mem_range_list hi
    have hni : Ledger.nth xs (Int.ofNat i) = xs[i] := nth_ofNat_eq_getElem xs i hi
    exact h4 (Int.ofNat i) hri x (by rw [hni, hbi]; exact hx)
  have hcover : ∀ x, x ∈ A → ∃ b ∈ xs, x ∈ b := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := h5 x hx
    rw [← hlen] at hk
    exact ⟨Ledger.nth xs k, nth_mem_list hk, hxk⟩
  obtain ⟨zs, hzs⟩ := card_partition_list m xs A (Card_of_nodup h1) hcard hdisj hsub hcover
  refine ⟨zs, Set.mem_univ _, ?_⟩
  have hq : q = (((xs.length : Nat)) : ℤ) := by
    rw [← hlen, Ledger.length_eq, Int.ofNat_eq_natCast]
  rw [hq]
  exact hzs

/-- A set of subsets of a counted set is counted. The enumeration is the finite set of subsets
read as a list; the law names an enumeration, a set of subsets and their membership alone. -/
theorem Card_subsets :
    ∀ A, A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ B, B ∈ 𝒫 (𝒫 (𝒫 (Set.univ : Set ℤ))) →
        ∀ xs : List (Set ℤ), ∀ n, n ∈ (Set.univ : Set ℤ) →
          Card_of A xs n → (∀ C, C ∈ B → ∀ x, x ∈ C → x ∈ A) →
            ∃ q, q ∈ (Set.univ : Set ℤ) ∧
              ∃ ys : List (Set (Set ℤ)), ys ∈ (Set.univ : Set (List (Set (Set ℤ)))) ∧
                Card_of B ys q := by
  intro A _ B _ xs n _ hcard hsub
  classical
  have hfin : A.Finite := by
    refine (List.finite_toSet xs).subset ?_
    intro x hx
    simpa using (Card_of_mem hcard x).2 hx
  have hBfin : B.Finite := by
    refine hfin.powerset.subset ?_
    intro C hC
    exact hsub C hC
  let ys : List (Set (Set ℤ)) := hBfin.toFinset.val.toList
  have hysmem : ∀ C, C ∈ ys ↔ C ∈ B := fun C => by
    rw [Multiset.mem_toList]
    exact hBfin.mem_toFinset
  refine ⟨Ledger.length ys, Set.mem_univ _, ?_⟩
  refine ⟨ys, Set.mem_univ _, ?_⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rfl
  · intro k hk
    exact (hysmem _).1 (nth_mem_list hk)
  · intro C hC
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hysmem C).2 hC)
    refine ⟨Int.ofNat i, ?_, ?_⟩
    · exact ofNat_mem_range_list hi
    · rw [nth_ofNat_eq_getElem ys i hi, hget]
  · intro k hk j hj hread
    exact nth_inj_of_nodup (Finset.nodup_toList hBfin.toFinset) rfl hk hj hread

/-- Dropping the entry read at one index drops the count by one: the indices of `D`'s enumeration
with that index skipped enumerate the set with that entry removed. -/
theorem Card_remove :
    ∀ D, D ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ ys : List (Set ℤ),
        ∀ n, n ∈ (Set.univ : Set ℤ) → ∀ k, k ∈ (Set.univ : Set ℤ) →
          ∀ x, x ∈ 𝒫 (Set.univ : Set ℤ) →
            Card_of D ys n → k ∈ Ledger.Range n → Ledger.nth ys k = x →
              ∃ xs : List (Set ℤ), xs ∈ (Set.univ : Set (List (Set ℤ))) ∧
                Card_of {C ∈ D | ¬(C = x)} xs (n - 1) := by
  intro D _ ys n _ k _ x _ h hk hx
  have hmem : ∀ t, t ∈ Ledger.Range n → Ledger.nth ys t ∈ D := h.1.1.2
  have hcover : ∀ y, y ∈ D → ∃ t, t ∈ Ledger.Range n ∧ Ledger.nth ys t = y := h.1.2
  have hdist : ∀ t, t ∈ Ledger.Range n → ∀ j, j ∈ Ledger.Range n →
      Ledger.nth ys t = Ledger.nth ys j → t = j := h.2
  have hk0 : 0 ≤ k := range_nonneg hk
  have hkn : k < n := range_lt hk
  have hn1 : 0 ≤ n - 1 := by omega
  have hN : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg hn1
  let skip : ℤ → ℤ := fun t => if t < k then t else t + 1
  let unskip : ℤ → ℤ := fun t => if t < k then t else t - 1
  let f : Fin (n - 1).toNat → Set ℤ := fun j => Ledger.nth ys (skip ((j : ℕ) : ℤ))
  have skip_range : ∀ t, t ∈ Ledger.Range (n - 1) → skip t ∈ Ledger.Range n := by
    intro t ht
    have ht0 : 0 ≤ t := range_nonneg ht
    have htlt : t < n - 1 := range_lt ht
    simp only [skip, Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    split_ifs with hcase <;> omega
  have unskip_range : ∀ t, t ∈ Ledger.Range n → t ≠ k → unskip t ∈ Ledger.Range (n - 1) := by
    intro t ht hne
    have ht0 : 0 ≤ t := range_nonneg ht
    have htlt : t < n := range_lt ht
    simp only [unskip, Ledger.Range, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    split_ifs with hcase <;> omega
  have skip_unskip : ∀ t, t ∈ Ledger.Range n → t ≠ k → skip (unskip t) = t := by
    intro t ht hne
    have ht0 : 0 ≤ t := range_nonneg ht
    have htlt : t < n := range_lt ht
    simp only [skip, unskip]
    split_ifs with hcase1 hcase2 <;> omega
  have read : ∀ t, t ∈ Ledger.Range (n - 1) →
      Ledger.nth (List.ofFn f) t = Ledger.nth ys (skip t) := by
    intro t ht
    have ht0 : 0 ≤ t := range_nonneg ht
    have htlt : t < n - 1 := range_lt ht
    have htN : t.toNat < (List.ofFn f).length := by
      rw [List.length_ofFn]
      have hcast : (t.toNat : ℤ) < ((n - 1).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg ht0, hN]
        exact htlt
      exact_mod_cast hcast
    have htN2 : t.toNat < (n - 1).toNat := by
      have hcast : (t.toNat : ℤ) < ((n - 1).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg ht0, hN]
        exact htlt
      exact_mod_cast hcast
    have h1 : Ledger.nth (List.ofFn f) t = (List.ofFn f)[t.toNat] := by
      have hread := nth_ofNat_eq_getElem (List.ofFn f) t.toNat htN
      rwa [ofNat_toNat ht0] at hread
    have harg : (((⟨t.toNat, htN2⟩ : Fin (n - 1).toNat) : ℕ) : ℤ) = t := by
      simp [Int.toNat_of_nonneg ht0]
    rw [h1]
    simp only [List.getElem_ofFn, f]
    rw [harg]
  refine ⟨List.ofFn f, Set.mem_univ _, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Ledger.length_eq, List.length_ofFn]
    exact hN
  · intro t ht
    have hsk := skip_range t ht
    have hne : skip t ≠ k := by
      have ht0 : 0 ≤ t := range_nonneg ht
      have htlt : t < n - 1 := range_lt ht
      simp only [skip]
      split_ifs with hcase <;> omega
    rw [read t ht]
    exact ⟨hmem _ hsk, fun heq => hne (hdist (skip t) hsk k hk (by rw [heq]; exact hx.symm))⟩
  · intro y hy
    obtain ⟨hyD, hyx⟩ := hy
    obtain ⟨t, ht, hread⟩ := hcover y hyD
    have hne : t ≠ k := by
      intro heq
      exact hyx (by rw [← hread, heq]; exact hx)
    have hun := unskip_range t ht hne
    refine ⟨unskip t, hun, ?_⟩
    rw [read (unskip t) hun, skip_unskip t ht hne, hread]
  · intro t1 ht1 t2 ht2 heq
    have h1 := read t1 ht1
    have h2 := read t2 ht2
    rw [h1, h2] at heq
    have heqskip := hdist (skip t1) (skip_range t1 ht1) (skip t2) (skip_range t2 ht2) heq
    have ht1lt : t1 < n - 1 := range_lt ht1
    have ht2lt : t2 < n - 1 := range_lt ht2
    simp only [skip] at heqskip
    split_ifs at heqskip <;> omega

end Test.Seq

namespace Test.Seq

/-! ### Group powers

`powG` is the ledger's `PowG`: the left-associated product of `k` copies of `g` under the relation
`O`, and the identity `e` at `k ≤ 0`. The carrier `A` is a parameter because the product is chosen
inside it: an unbounded choice pins no member of `A`, so no membership law could be read back and no
group statement reached. Every law below mentions `Set` membership and `List` recursion alone. -/

/-- The result chosen for `p * g` inside the carrier `A`, and `e` where `A` holds none. -/
noncomputable def powStep (A : Set (Set Int)) (O : Set (List (Set Int))) (e g p : Set Int) :
    Set Int :=
  open Classical in
  if h : ∃ z : Set Int, z ∈ A ∧ [p, g, z] ∈ O then Classical.choose h else e

/-- The ledger's `PowG`: `k` left-associated copies of `g`, and `e` at `k ≤ 0`. -/
noncomputable def powG (A : Set (Set Int)) (O : Set (List (Set Int))) (e g : Set Int) :
    Int → Set Int
  | Int.ofNat n => Nat.rec e (fun _ p => powStep A O e g p) n
  | Int.negSucc _ => e

/-- `PowG` at zero is the identity. -/
theorem PowG_zero :
    ∀ A : Set (Set Int), A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ O : Set (List (Set Int)), O ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
        ∀ e : Set Int, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g : Set Int, g ∈ 𝒫 (Set.univ : Set ℤ) →
            powG A O e g 0 = e := by
  intro A _ O _ e _ g _
  rfl

/-- `PowG` at a non-positive exponent is the identity. -/
theorem PowG_nonpos :
    ∀ A : Set (Set Int), A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ O : Set (List (Set Int)), O ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
        ∀ e : Set Int, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g : Set Int, g ∈ 𝒫 (Set.univ : Set ℤ) →
            ∀ k : Int, k ∈ (Set.univ : Set ℤ) → ¬ (0 < k) → powG A O e g k = e := by
  intro A _ O _ e _ g _ k _ h
  cases k using Int.rec with
  | ofNat n =>
      have hle : (n : Int) ≤ 0 := le_of_not_gt h
      have hz : (n : Int) = 0 := le_antisymm hle (by omega)
      have hn : n = 0 := by exact_mod_cast hz
      subst hn
      rfl
  | negSucc n => rfl

/-- One step of `PowG` at a non-negative exponent is the chosen product. -/
theorem PowG_succ (A : Set (Set Int)) (O : Set (List (Set Int))) (e g : Set Int) (k : Int)
    (h : 0 < k ∨ 0 = k) : powG A O e g (k + 1) = powStep A O e g (powG A O e g k) := by
  have hle : 0 ≤ k := by
    rcases h with h | h
    · exact le_of_lt h
    · exact le_of_eq h
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hle
  show powG A O e g ((n : Int) + 1) = powStep A O e g (powG A O e g (n : Int))
  have hk : ((n : Int) + 1) = Int.ofNat (n + 1) := rfl
  rw [hk]
  rfl

/-- The step chooses the unique product in the carrier: given a product in `A` and uniqueness among
`A`'s members, `PowG` at the successor is that product. -/
theorem PowG_succ_eq :
    ∀ A : Set (Set Int), A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ O : Set (List (Set Int)), O ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
        ∀ e : Set Int, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g : Set Int, g ∈ 𝒫 (Set.univ : Set ℤ) →
            ∀ k : Int, k ∈ (Set.univ : Set ℤ) → (0 < k ∨ 0 = k) →
              (∃ u : Set Int, u ∈ A ∧ [powG A O e g k, g, u] ∈ O) →
                (∀ u : Set Int, u ∈ A → ∀ w : Set Int, w ∈ A →
                  [powG A O e g k, g, u] ∈ O → [powG A O e g k, g, w] ∈ O → u = w) →
                  (∀ z : Set Int, z ∈ A → [powG A O e g k, g, z] ∈ O →
                    powG A O e g (k + 1) = z) := by
  intro A _ O _ e _ g _ k _ h hex huniq z hz hp
  rw [PowG_succ A O e g k h]
  unfold powStep
  rw [dite_eq_left hex]
  exact huniq (Classical.choose hex) (Classical.choose_spec hex).1 z hz
    (Classical.choose_spec hex).2 hp

/-- Two equal exponents name one term: `PowG` reads its exponent alone. -/
theorem PowG_exp :
    ∀ A : Set (Set Int), A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ O : Set (List (Set Int)), O ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
        ∀ e : Set Int, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g : Set Int, g ∈ 𝒫 (Set.univ : Set ℤ) →
            ∀ k : Int, k ∈ (Set.univ : Set ℤ) →
              ∀ j : Int, j ∈ (Set.univ : Set ℤ) → k = j →
                powG A O e g k = powG A O e g j := by
  intro A _ O _ e _ g _ k _ j _ h
  rw [h]

end Test.Seq

namespace Test.Seq

/-- The chosen step product is a triple of `O` inside the carrier, and lies in the carrier: the
`Classical.choose` of the step returns a member of `A` that pairs with `p` and `g`. -/
theorem PowG_succ_mem_op :
    ∀ A : Set (Set Int), A ∈ 𝒫 (𝒫 (Set.univ : Set ℤ)) →
      ∀ O : Set (List (Set Int)), O ∈ 𝒫 (Set.univ : Set (List (Set Int))) →
        ∀ e : Set Int, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g : Set Int, g ∈ 𝒫 (Set.univ : Set ℤ) →
            ∀ k : Int, k ∈ (Set.univ : Set ℤ) → (0 < k ∨ 0 = k) →
              (∃ z : Set Int, z ∈ A ∧ [powG A O e g k, g, z] ∈ O) →
                ([powG A O e g k, g, powG A O e g (k + 1)] ∈ O ∧
                  powG A O e g (k + 1) ∈ A) := by
  intro A _ O _ e _ g _ k _ h hex
  rw [PowG_succ A O e g k h]
  unfold powStep
  rw [dite_eq_left hex]
  exact ⟨(Classical.choose_spec hex).2, (Classical.choose_spec hex).1⟩

end Test.Seq

namespace Test.Seq

/-! ### Power sequences

`powSeq` is the ledger's `PowSeq`: the powers `[g^0, …, g^(k-1)]`, and the empty sequence below
`1`. It is `List.ofFn` over `powG`, so its length and `nth` laws are structural facts about list
construction and mention no group notion. -/

/-- The ledger's `PowSeq`: the first `k` powers of `g`, and the empty sequence at `k ≤ 0`. -/
noncomputable def powSeq (A : Set (Set Int)) (O : Set (List (Set Int))) (e g : Set Int) :
    Int → List (Set Int) :=
  fun k => List.ofFn (fun i : Fin k.toNat => powG A O e g (Int.ofNat i))

/-- `PowSeq` reads exactly `k` entries at a non-negative exponent. -/
theorem PowSeq_length :
    ∀ A, A ∈ 𝒫 𝒫 (Set.univ : Set ℤ) →
      ∀ O, O ∈ 𝒫 (Set.univ : Set (List (Set ℤ))) →
        ∀ e, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g, g ∈ 𝒫 (Set.univ : Set ℤ) →
            ∀ k, k ∈ (Set.univ : Set ℤ) → (0 < k ∨ 0 = k) →
              Ledger.length (powSeq A O e g k) = k := by
  intro A _ O _ e _ g _ k _ h
  have hk : 0 ≤ k := by rcases h with h | h <;> omega
  rw [powSeq, Ledger.length_eq, List.length_ofFn, Int.ofNat_eq_natCast,
    Int.toNat_of_nonneg hk]

/-- `PowSeq` reads `PowG` at every index inside its range. -/
theorem PowSeq_nth :
    ∀ A, A ∈ 𝒫 𝒫 (Set.univ : Set ℤ) →
      ∀ O, O ∈ 𝒫 (Set.univ : Set (List (Set ℤ))) →
        ∀ e, e ∈ 𝒫 (Set.univ : Set ℤ) →
          ∀ g, g ∈ 𝒫 (Set.univ : Set ℤ) →
            ∀ k, k ∈ (Set.univ : Set ℤ) →
              ∀ i, i ∈ Ledger.Range k →
                Ledger.nth (powSeq A O e g k) i = powG A O e g i := by
  intro A _ O _ e _ g _ k _ i hi
  have hi0 : 0 ≤ i := range_nonneg hi
  have hik : i < k := range_lt hi
  have hk0 : 0 ≤ k := by omega
  have hnat : i.toNat < k.toNat := by
    have : (i.toNat : ℤ) < (k.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hk0]
      exact hik
    exact_mod_cast this
  rw [← ofNat_toNat hi0, powSeq]
  rw [nth_ofNat_eq_getElem (List.ofFn (fun j : Fin k.toNat => powG A O e g (Int.ofNat j)))
    i.toNat (by simpa using hnat)]
  simp only [List.getElem_ofFn, ofNat_toNat hi0]

end Test.Seq

namespace Test.Seq

/-! ### The finite pigeonhole

A sequence of `n + 1` members of an enumerated set of `n` members repeats one of them at two
indices. The law counts `List` entries and mentions no group, operation or divisor; the two indices
it hands over are what an exponent argument reads. -/

/-- A sequence of `n + 1` entries in a set counted `n` repeats an entry at two increasing
indices. -/
theorem Pigeonhole :
    ∀ A : Set (Set ℤ), A ∈ 𝒫 𝒫 (Set.univ : Set ℤ) →
      ∀ xs : List (Set ℤ), ∀ ys : List (Set ℤ), ∀ n, n ∈ (Set.univ : Set ℤ) →
        Card_of A xs n → Ledger.length ys = n + 1 →
          (∀ k, k ∈ Ledger.Range (n + 1) → Ledger.nth ys k ∈ A) →
            ∃ i, i ∈ Ledger.Range (n + 1) ∧
              (∃ j, j ∈ Ledger.Range (n + 1) ∧
                (i < j ∧ Ledger.nth ys i = Ledger.nth ys j)) := by
  intro A _ xs ys n _ hcard hlen hmem
  classical
  by_contra hdup
  push_neg at hdup
  have hnd : ys.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := by omega
    rcases hlt with hlt | hlt
    · have hi : (Int.ofNat i.1) ∈ Ledger.Range (n + 1) := by
        rw [← hlen]; exact ofNat_mem_range_list i.2
      have hj : (Int.ofNat j.1) ∈ Ledger.Range (n + 1) := by
        rw [← hlen]; exact ofNat_mem_range_list j.2
      have hread : Ledger.nth ys (Int.ofNat i.1) = Ledger.nth ys (Int.ofNat j.1) := by
        rw [nth_ofNat_eq_getElem ys i.1 i.2, nth_ofNat_eq_getElem ys j.1 j.2]
        exact hij
      exact hdup (Int.ofNat i.1) hi (Int.ofNat j.1) hj (by change ((i.1 : ℤ) < (j.1 : ℤ)); exact_mod_cast hlt) hread
    · have hi : (Int.ofNat j.1) ∈ Ledger.Range (n + 1) := by
        rw [← hlen]; exact ofNat_mem_range_list j.2
      have hj : (Int.ofNat i.1) ∈ Ledger.Range (n + 1) := by
        rw [← hlen]; exact ofNat_mem_range_list i.2
      have hread : Ledger.nth ys (Int.ofNat j.1) = Ledger.nth ys (Int.ofNat i.1) := by
        rw [nth_ofNat_eq_getElem ys j.1 j.2, nth_ofNat_eq_getElem ys i.1 i.2]
        exact hij.symm
      exact hdup (Int.ofNat j.1) hi (Int.ofNat i.1) hj (by change ((j.1 : ℤ) < (i.1 : ℤ)); exact_mod_cast hlt) hread
  have hsub : ys.toFinset ⊆ xs.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hrange : (Int.ofNat i) ∈ Ledger.Range (n + 1) := by
      rw [← hlen]; exact ofNat_mem_range_list hi
    have hA := hmem (Int.ofNat i) hrange
    rw [nth_ofNat_eq_getElem ys i hi] at hA
    exact (Card_of_mem hcard _).mpr hA
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (Card_of_nodup hcard)] at hle
  have hxlen : (xs.length : ℤ) = n := by
    have h := hcard.1.1.1
    rw [Ledger.length_eq] at h
    exact h
  have hylen : (ys.length : ℤ) = n + 1 := by
    rw [Ledger.length_eq] at hlen
    exact hlen
  have hnn : 0 ≤ n := by rw [← hxlen]; exact_mod_cast Nat.zero_le xs.length
  have hnatx : xs.length = n.toNat := by
    have h : (xs.length : ℤ) = (n.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]
      exact hxlen
    exact_mod_cast h
  have hnaty : ys.length = n.toNat + 1 := by
    have h : (ys.length : ℤ) = (n.toNat : ℤ) + 1 := by
      rw [Int.toNat_of_nonneg hnn]
      exact hylen
    exact_mod_cast h
  omega

end Test.Seq

namespace Test.Seq

/-- A sequence of sets has a non-negative `Ledger.length`. -/
theorem Length_nonneg_set :
    ∀ xs : List (Set ℤ), (0 : ℤ) < Ledger.length xs ∨ 0 = Ledger.length xs := by
  intro xs
  have h := length_nonneg xs
  omega

end Test.Seq
