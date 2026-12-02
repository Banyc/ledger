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

theorem Nth_succ :
    ∀ t, t ∈ (Set.univ : Set ℤ) →
      (∀ xs : List ℤ, ∀ k, k ∈ (Set.univ : Set ℤ) →
        (k ∈ Ledger.Range (Ledger.length xs) →
          ((Ledger.nth (List.cons t xs) (k + (1 : ℤ))) = (Ledger.nth xs k)))) := by
  intro t _ xs k _ hk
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
