# What is left of first-order expressiveness, after computed field indices and mutual indexing

> Historical tally: the counts in this file are those at the end of next12 (1348 declarations, 1136
> proved, 38 rules), superseded by `docs/plan/expressiveness-next13.md` §Final tally (1348
> declarations, 1136 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a field's sort at a computed index expression
(`Vec(A, Nat_succ(k))`), a recursive container field of an indexed family (`node(Seq(Tree(A, k)))`),
and mutual indexed families (`Even(A, n : Nat)` / `Odd(A, n : Nat)`). Probing the tip binary for
this plan found what the two generalisations still leave out, each measured:

- **a container field at a computed index** — with `Nat` and `Tree` over it,
  `node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)` refuses with `node's field writes Seq
  Tree(A, Nat_succ(k)) and k is neither a local index variable of the constructor nor a declaration
  parameter, so Tree's term component 0 is out of scope`: the container field's index may be a bare
  local variable (`Tree(A, k)` now checks) but not an expression over one;
- **a peer field under a container in a mutual indexed block** — `data Even(A, n : Nat) = ezero at
  n = Nat_zero | esucc(Seq(Odd(A, k))) at n = Nat_succ(k)` with `Odd` over `Even(A, k)` refuses
  (`Odd: osucc's field writes Even(A, k) and Even is refused, so Odd is not one sort either`,
  because `esucc`'s container-wrapped peer does not bind `k`).

Checking and emitting today: a declared container over an indexed occurrence (`Bag(Tree(A, k))`),
nested containers (`Seq(Seq(Tree(A, k)))`), and a mutual indexed block over `Int` (`EvenI`/`OddI`
at `n = k + 1`).

## 1. A container field at a computed index

Let a recursive container field carry the family at an index expression over local variables:
`node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)` and the `Int` form `Seq(TreeI(A, k + 1))`
— the container field binds the instance at the computed index (every element is a
`Tree(A, Nat_succ(k))`), so the constraint determines the result index, the elimination descends the
container with the index motive at the computed index, the emitted Lean is the nested indexed
`inductive Tree (A : Type) : Nat → Type` with the container helper at the computed index, and it
builds. A structural definition folding the children at the computed index checks. Refusals pinned:
an unbound variable in the container's index expression, an expression of the wrong index sort, and
a container field whose index expression is not a term at the index sort.

Fixture `tests/data/container_computed.ledger` (`Nat`, `Tree`, its laws, fibre induction, a folding
definition, and the `Int` counterpart), pinned in the CLI and certify tests with a Lean build.

## T1 measured

**Landed, complete.** A container field's index expression is sorted by
`Data::validate_dependent_fields` like S1's computed field index: local index variables are the
constructor's constraint variables, named fields and value parameters, and the expression may use
the index sort's constructors, arithmetic, and compositions (`Nat_succ(k)`, `k + 1`,
`Nat_succ(Nat_succ(k))`). The container field binds every local variable its index expression
mentions (`Data::refusal_with`), so `node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)`
determines the result index. The kernel's `bind_index_pattern` now matches a compound index pattern
structurally (`Nat_succ(k)` against `Nat_succ(t)` binds `k = t`, and arithmetic matches
`Add`/`Sub`/`Mul` structurally) before falling back to normalization. Fibre `data_induction` binds
the constraint variable over its index sort and puts the container hypothesis at the computed
index; `match` refinement, `data_inj`/`data_disjoint` and structural definitions already read the
computed index. Emission needs no new shape: the `Tree_Seq` helper stays indexed at any index and
the field is written `Tree_Seq A (Nat.succ k)`, `TreeI_Seq A (k + 1)` or `Tree2_Seq A (Nat.succ
(Nat.succ k))`; `Tree.rec` keeps `motive_2 := fun idx v => Tree_Seq_filter (fun e => P idx e) v =
v`, and `Tree_principle`'s `h_node` carries `Tree_Seq_filter (fun e0 => P (Nat.succ k) e0) x0 = x0`.

**Surface as written.** `data Nat = zero | succ(Nat)`, `data Tree(A, n : Nat) = leaf at n =
Nat_zero | node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)`, `data TreeI(A, n : Int) = leafI
at n = 0 | nodeI(Seq(TreeI(A, k + 1)), A) at n = k + 1`, and the composition `data Tree2(A, n :
Nat) = leaf2 at n = Nat_zero | node2(Seq(Tree2(A, Nat_succ(Nat_succ(k)))), A) at n =
Nat_succ(Nat_succ(k))`. Emitted:
```
mutual
inductive Tree (A : Type) : Nat → Type where
  | leaf : Tree A Nat.zero
  | node : {k : Nat} → Tree_Seq A (Nat.succ k) → A → Tree A (Nat.succ k)
inductive Tree_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Tree_Seq A «c0»
  | cons : {«c0» : Nat} → Tree A «c0» → Tree_Seq A «c0» → Tree_Seq A «c0»
end
```
with `Tree_Seq_fold`, `Tree_Seq_filter`, `Tree_node_injective`, `Tree_leaf_node_apart`,
`Tree_cases`, `Tree_principle` at the computed index, the `Int` `TreeI` form with `TreeI_Seq A (k +
1)` and `TreeI_principle`, and the composition with `Tree2_Seq A (Nat.succ (Nat.succ k))`.

**Fixture and refusals.** `tests/data/container_computed.ledger` states all three families with
their injectivity, apartness, structural `Count`/`CountI`/`Count2` folding definitions, equations,
fibre lemmas `Tree_zero`/`TreeI_zeroI`/`Tree2_zero2`, and concrete `Tree_one` (`23 checked, 0
refused`), pinned by `crates/cli/tests/data.rs::a_container_field_at_a_computed_index_checks_with_its_laws_and_structural_definition`
and with emission and Lean build in
`crates/certify/tests/data.rs::a_container_field_at_a_computed_index_emits_its_indexed_container_inductive_and_laws`
and `the_container_field_at_a_computed_index_builds_in_lean`. The three pinned refusals are
`tests/refusals/data_container_computed_unbound.ledger` (`node's field writes Seq Tree(A,
Nat_succ(j)) and j is neither a local index variable of the constructor nor a declaration parameter,
so Tree's term component 0 is out of scope`), `data_container_computed_sort.ledger` (`nodeI's field
writes Seq TreeI(A, Nat_succ(Nat_zero)) and its term Nat_succ(Nat_zero) has sort Nat, and TreeI's
term component 0 is Int`), and `data_container_computed_not_term.ledger` (`node's field writes Seq
Tree(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term at Nat, Tree's term component 0`),
all pinned beside their exact text in `crates/cli/tests/refusals.rs`.

**Measured at `05fe8b1b` (T1).** No `std/` declaration changed: `ledger check std/main.ledger` is
1348 declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, and `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Fixtures are added only under `tests/`; no rule or primitive was
added. **Reduced:** none; the `Nat` constructor-application form, the `Int` arithmetic form and the
composition all landed and build under the pin.

## 2. A peer field under a container in a mutual indexed block

Let a mutual indexed block's constructor carry the sibling sort under a container at a local index
variable: `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Seq(Odd(A, k))) at n = Nat_succ(k)`
and `data Odd(A, n : Nat) = osucc(Seq(Even(A, k))) at n = Nat_succ(k)` — the container-wrapped peer
field binds `k`, each constructor's constraint determines its own result index, the joint induction
carries both index motives with the container hypothesis at the peer field, and the emitted Lean is
the mutual indexed `inductive Even (A : Type) : Nat → Type` / `Odd (A : Type) : Nat → Type` with the
container helpers over each sibling and the joint recursor, building under the pin; a structural
mutual definition folding the peer container checks. Refusals pinned: a container-wrapped peer field
at an index the constraint leaves unresolved, and a container-wrapped peer at the wrong index sort.

Fixture `tests/data/mutual_indexed_container.ledger`, pinned in the CLI and certify tests with a
Lean build.

## T2 measured

**Landed for `Seq` before a declared container.** In a mutual indexed block a constructor field may
carry the sibling sort under one `Seq` step at a local index variable:
`data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Seq(Odd(A, k))) at n = Nat_succ(k)` beside
`data Odd(A, n : Nat) = osucc(Seq(Even(A, k))) at n = Nat_succ(k)`. The field is recognised
structurally (`Field::container_occurrence` walks the same containers `Field::recursion_with` does and
reads the sibling from `Data::mutual_siblings`; `Data::peer_indexed_field` is the one predicate), it
binds the constructor's local index variables, `Data::validate_dependent_fields` sorts the field's
index term at the peer's index sort, and each constructor's constraint determines its own result
index. The kernel binds a peer container occurrence against the actual element sort on constructor
application (`env::bind_container_field` at the peer declaration), and a structural definition
folding the peer container's entries checks through the same `collect_fold_entries` walk a self
container field uses. `match` refinement and `absurd` are unchanged. Per-sort fibre `data_induction`
binds the peer container field and its index variable; the container hypothesis belongs to the joint
principle, because the per-sort motive ranges over the target sort alone.

**Surface and laws.** `tests/data/mutual_indexed_container.ledger` states `Nat`, `Even`/`Odd` with
the container-wrapped peer fields, `Even_esucc_inj`, `Even_apart`, `Odd_osucc_inj`, the mutual folding
definitions `CountEven`/`CountOdd` over the peer `Seq` fields with their equations, the refined
`Even_at_zero` (the `esucc` arm `absurd` at `Nat_zero`), `ZeroEven`/`ZeroOdd`, and the fibre lemmas
`Even_zero`/`Odd_zero` (`16 checked, 0 refused`), pinned by
`crates/cli/tests/data.rs::a_mutual_indexed_container_block_checks_with_its_laws_and_mutual_folding`.

**Emission.** Lean 4.35 rejects both direct `List (Tree A k)` and direct `List (Odd A k)` in a
mutual indexed block for the same nested-parameter reason, so the emitter writes one auxiliary
indexed inductive per block sort inside the same `mutual` block with its `_fold` and `_filter`:

```
mutual
inductive Even (A : Type) : Nat → Type where
  | ezero : Even A Nat.zero
  | esucc : {k : Nat} → Odd_Seq A k → Even A (Nat.succ k)
inductive Odd (A : Type) : Nat → Type where
  | osucc : {k : Nat} → Even_Seq A k → Odd A (Nat.succ k)
inductive Even_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Even_Seq A «c0»
  | cons : {«c0» : Nat} → Even A «c0» → Even_Seq A «c0» → Even_Seq A «c0»
inductive Odd_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Odd_Seq A «c0»
  | cons : {«c0» : Nat} → Odd A «c0» → Odd_Seq A «c0» → Odd_Seq A «c0»
end
```

with `Even_Seq_fold`/`Even_Seq_filter` and `Odd_Seq_fold`/`Odd_Seq_filter`. The recursors carry four
motives: the two sort motives and the filter-equality motives
`fun («idx0» : Nat) (v : Even_Seq A «idx0») => Even_Seq_filter (fun e => P0 «idx0» e) v = v` /
`fun («idx0» : Nat) (v : Odd_Seq A «idx0») => Odd_Seq_filter (fun e => P1 «idx0» e) v = v`. The
per-sort `Even_principle`/`Odd_principle` hold the other sort's and helper motives at `True`, while
the joint `Even_Odd_principle` carries the container hypotheses
`(Odd_Seq_filter (fun e0 => P1 k e0) x0 = x0) → P0 (Nat.succ k) (Even.esucc x0 : Even A (Nat.succ k))`
at `esucc` and the `Even_Seq_filter` counterpart with `P0` at `osucc`; its helper `nil`/`cons` cases
close by `simp [Even_Seq_filter]` / `simp [Even_Seq_filter, ih0, ih1]` and the `Odd_Seq_filter`
counterpart. The mutual definitions emit Lean's `mutual def CountEven … def CountOdd … end`, folding
the peer helper inductives. Emission is pinned by
`crates/certify/tests/data.rs::a_mutual_indexed_container_block_emits_its_helpers_laws_and_joint_principle`
and the Lean build by `the_mutual_indexed_container_families_build_in_lean`.

**Refusals pinned.** `tests/refusals/data_mutual_container_unresolved.ledger` pins `esucc's recursive
field is at index k, and its constraint `n = Nat_zero` puts the result index outside that field's
index`; `tests/refusals/data_mutual_container_sort.ledger` pins `esucc's field writes Seq Odd(A, m)
and its term m has sort Int, and Odd's term component 0 is Nat`. Both are in
`crates/cli/tests/refusals.rs` beside their exact text.

**Measured at `2f4d2157` (T2).** No `std/` declaration changed: `ledger check std/main.ledger` is
1348 declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, and `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Fixtures are added only under `tests/`; no rule or primitive was added.
**Reduced:** the peer container is one `Seq` step before a declared container; a declared container
over a peer indexed occurrence and nested `Seq(Seq(Odd(A, k)))` are not emitted and stay outside this
item. Per-sort `data_induction` binds the peer container field without a container premise; the
container hypotheses are carried by the joint principle and emitted on its `h_esucc`/`h_osucc`.

## 3. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field, a
propositional index equality between sorts, coinduction, a decision beyond the five primitives, and
the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a function
sort, quantification over a function or a relation. The named fixtures stay and none becomes
writable. Coinduction and a propositional index equality between sorts have no surface form (an
index is a value term at `Int` or a declared-sort constructor; cross-index equality emits `False`
and the kernel reads apartness through `data_disjoint`), and no decision beyond the five primitives
exists (`rules` 38, `primitives` 5).

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**T1** a container field at a computed index → **T2** a peer field under a container in a mutual
indexed block → **T3** the boundary → **T4** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(an index expression is a term at the index sort; a container field and a mutual block are recognised
structurally), and the effect measured. If an item resists, land the smaller sound form (one
constructor application over a local variable before arithmetic/composition; the peer container at
one `Seq` step before nested containers) and record the exact statement, the obstruction and the
measurement in this file.

## Final tally

**Measured with the tip binary.** `ledger rules` prints **38** rules, `ledger primitives` prints
**5** primitives, `ledger check std/main.ledger` checks **1348 declarations, 0 refused** across its
59 files, `ledger report std/main.ledger` ends `tree: 1136 proved, 0 attributed`, and `ledger check
--audit std/main.ledger` exits 0 with **0 `unbacked`** lines. Stage measurements: T1 at `05fe8b1b`
and T2 at `2f4d2157` each measured 1348 declarations / 0 refused, 1136 proved / 0 attributed, 0
unbacked, 38 rules, 5 primitives; T3 and T4 at this tree measure the same. Arithmetic: **1348 + 0 =
1348** declarations and **1136 + 0 = 1136** proved, with 0 attributed and 0 unbacked; no `std/`
declaration changed at T1–T4. Rules stay **38** and none is retired or added: T1 sorts a container
field's index expression and T2 recognises a container-wrapped peer field in the existing `data`
strongly connected component, both reusing `data_inj`/`data_disjoint`/`data_induction` and the
existing emission, while T3 keeps the boundary and T4 is documentation. Primitives stay **5**; no
`axiom` is added and there is no `source: lean:` or `from: lean:` clause.

### T1 — a container field at a computed index: landed

The surface is as written: `data Nat = zero | succ(Nat)`, `data Tree(A, n : Nat) = leaf at n =
Nat_zero | node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)`, `data TreeI(A, n : Int) = leafI
at n = 0 | nodeI(Seq(TreeI(A, k + 1)), A) at n = k + 1`, and the composition `data Tree2(A, n : Nat)
= leaf2 at n = Nat_zero | node2(Seq(Tree2(A, Nat_succ(Nat_succ(k)))), A) at n =
Nat_succ(Nat_succ(k))`. The emitter writes the nested indexed `mutual` block at each computed index;
`ledger certify --emit-lean` gives exactly:

```lean
mutual
inductive Tree (A : Type) : Nat → Type where
  | leaf : Tree A Nat.zero
  | node : {k : Nat} → Tree_Seq A (Nat.succ k) → A → Tree A (Nat.succ k)
inductive Tree_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Tree_Seq A «c0»
  | cons : {«c0» : Nat} → Tree A «c0» → Tree_Seq A «c0» → Tree_Seq A «c0»
end
def Tree_Seq_fold {A : Type} {R : Type} (e : R) (f : («c0» : Nat) → Tree A «c0» → R → R) : {«c0» : Nat} → Tree_Seq A «c0» → R
  | _, Tree_Seq.nil => e
  | «c0», Tree_Seq.cons x xs => f «c0» x (Tree_Seq_fold e f xs)

noncomputable def Tree_Seq_filter {A : Type} {«c0» : Nat}  (p : Tree A «c0» → Prop) : Tree_Seq A «c0» → Tree_Seq A «c0»
  | Tree_Seq.nil => Tree_Seq.nil
  | Tree_Seq.cons x xs => if p x then Tree_Seq.cons x (Tree_Seq_filter p xs) else Tree_Seq_filter p xs
```

and `Tree_principle` exactly:

```lean
theorem Tree_principle {A : Type} {P : («idx0» : Nat) → Tree A «idx0» → Prop}
  (h_leaf : P Nat.zero (Tree.leaf : Tree A Nat.zero))
  (h_node : ∀ {k : Nat} (x0 : Tree_Seq A (Nat.succ k)) (x1 : A), (Tree_Seq_filter (fun e0 => P (Nat.succ k) e0) x0 = x0) → P (Nat.succ k) (Tree.node x0 x1 : Tree A (Nat.succ k)))
  : ∀ («idx0» : Nat) (u : Tree A «idx0»), P «idx0» u := by
  intro «idx0» u
  exact Tree.rec (motive_1 := P) (motive_2 := fun («idx0» : Nat) (v : Tree_Seq A «idx0») => Tree_Seq_filter (fun e => P «idx0» e) v = v) h_leaf (fun {k} x0 x1 ih0 => h_node x0 x1 ih0) (fun {«c0»} => by simp [Tree_Seq_filter]) (fun {«c0»} head tail ih_head ih_tail => by
      simp [Tree_Seq_filter, ih_head, ih_tail]) u
```

with `Tree_Seq_fold`/`Tree_Seq_filter`, `Tree_node_injective`, `Tree_leaf_node_apart`, `Tree_cases`,
the `Int` `TreeI` form with `TreeI_Seq A (k + 1)` and `TreeI_principle`, and the composition with
`Tree2_Seq A (Nat.succ (Nat.succ k))` and `Tree2_principle`. `tests/data/container_computed.ledger`
checks `23 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_container_field_at_a_computed_index_checks_with_its_laws_and_structural_definition`
and by `crates/certify/tests/data.rs::a_container_field_at_a_computed_index_emits_its_indexed_container_inductive_and_laws`
and `the_container_field_at_a_computed_index_builds_in_lean`. The pinned refusals in
`crates/cli/tests/refusals.rs` are `data_container_computed_unbound` (`node's field writes Seq
Tree(A, Nat_succ(j)) and j is neither a local index variable of the constructor nor a declaration
parameter, so Tree's term component 0 is out of scope`), `data_container_computed_sort` (`nodeI's
field writes Seq TreeI(A, Nat_succ(Nat_zero)) and its term Nat_succ(Nat_zero) has sort Nat, and
TreeI's term component 0 is Int`), and `data_container_computed_not_term` (`node's field writes Seq
Tree(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term at Nat, Tree's term component 0`).
**Reduced:** none; the `Nat` constructor-application form, the `Int` arithmetic form and the
composition all landed and build under the pin. **Measured effect:** no declaration added or
deleted, no statement changed, fixtures added only under `tests/`, counts unchanged.

### T2 — a peer field under a container in a mutual indexed block: landed for one `Seq` step, reduced

The surface is as written: `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Seq(Odd(A, k)))
at n = Nat_succ(k)` beside `data Odd(A, n : Nat) = osucc(Seq(Even(A, k))) at n = Nat_succ(k)`.
The emitter writes the mutual indexed block and both helper inductives exactly:

```lean
mutual
inductive Even (A : Type) : Nat → Type where
  | ezero : Even A Nat.zero
  | esucc : {k : Nat} → Odd_Seq A k → Even A (Nat.succ k)
inductive Odd (A : Type) : Nat → Type where
  | osucc : {k : Nat} → Even_Seq A k → Odd A (Nat.succ k)
inductive Even_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Even_Seq A «c0»
  | cons : {«c0» : Nat} → Even A «c0» → Even_Seq A «c0» → Even_Seq A «c0»
inductive Odd_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Odd_Seq A «c0»
  | cons : {«c0» : Nat} → Odd A «c0» → Odd_Seq A «c0» → Odd_Seq A «c0»
end
def Even_Seq_fold {A : Type} {R : Type} (e : R) (f : («c0» : Nat) → Even A «c0» → R → R) : {«c0» : Nat} → Even_Seq A «c0» → R
  | _, Even_Seq.nil => e
  | «c0», Even_Seq.cons x xs => f «c0» x (Even_Seq_fold e f xs)

noncomputable def Even_Seq_filter {A : Type} {«c0» : Nat}  (p : Even A «c0» → Prop) : Even_Seq A «c0» → Even_Seq A «c0»
  | Even_Seq.nil => Even_Seq.nil
  | Even_Seq.cons x xs => if p x then Even_Seq.cons x (Even_Seq_filter p xs) else Even_Seq_filter p xs

def Odd_Seq_fold {A : Type} {R : Type} (e : R) (f : («c0» : Nat) → Odd A «c0» → R → R) : {«c0» : Nat} → Odd_Seq A «c0» → R
  | _, Odd_Seq.nil => e
  | «c0», Odd_Seq.cons x xs => f «c0» x (Odd_Seq_fold e f xs)

noncomputable def Odd_Seq_filter {A : Type} {«c0» : Nat}  (p : Odd A «c0» → Prop) : Odd_Seq A «c0» → Odd_Seq A «c0»
  | Odd_Seq.nil => Odd_Seq.nil
  | Odd_Seq.cons x xs => if p x then Odd_Seq.cons x (Odd_Seq_filter p xs) else Odd_Seq_filter p xs
```

with the filter helpers `Even_Seq_filter_nil`/`_cons_of_pos` and the `Odd` counterparts, the laws
`Even_esucc_injective`, `Even_ezero_esucc_apart`, `Even_cases`, `Odd_osucc_injective`, `Odd_cases`,
the per-sort `Even_principle`/`Odd_principle` (the other sort's and helper motives at `True`), and
the joint principle exactly (its four recursor motives are those quoted in T2 measured):

```lean
theorem Even_Odd_principle {A : Type} {P0 : («idx0» : Nat) → Even A «idx0» → Prop} {P1 : («idx0» : Nat) → Odd A «idx0» → Prop}  (h_Even_ezero : P0 Nat.zero (Even.ezero : Even A Nat.zero)) (h_Even_esucc : ∀ {k : Nat} (x0 : Odd_Seq A k), (Odd_Seq_filter (fun e0 => P1 k e0) x0 = x0) → P0 (Nat.succ k) (Even.esucc x0 : Even A (Nat.succ k))) (h_Odd_osucc : ∀ {k : Nat} (x0 : Even_Seq A k), (Even_Seq_filter (fun e0 => P0 k e0) x0 = x0) → P1 (Nat.succ k) (Odd.osucc x0 : Odd A (Nat.succ k))) : (∀ («idx0» : Nat) (u : Even A «idx0»), P0 «idx0» u) ∧ (∀ («idx0» : Nat) (u : Odd A «idx0»), P1 «idx0» u) := by
  constructor
  · intro «idx0» u
    exact Even.rec (motive_1 := P0) (motive_2 := P1) (motive_3 := fun («idx0» : Nat) (v : Even_Seq A «idx0») => Even_Seq_filter (fun e => P0 «idx0» e) v = v) (motive_4 := fun («idx0» : Nat) (v : Odd_Seq A «idx0») => Odd_Seq_filter (fun e => P1 «idx0» e) v = v) h_Even_ezero  (fun {k : Nat} x0 ih0 => h_Even_esucc x0 ih0) (fun {k : Nat} x0 ih0 => h_Odd_osucc x0 ih0) (fun {«c0» : Nat} => by simp [Even_Seq_filter]) (fun {«c0» : Nat} a0 a1 ih0 ih1 => by simp [Even_Seq_filter, ih0, ih1]) (fun {«c0» : Nat} => by simp [Odd_Seq_filter]) (fun {«c0» : Nat} a0 a1 ih0 ih1 => by simp [Odd_Seq_filter, ih0, ih1]) u
  · intro «idx0» u
    exact Odd.rec (motive_1 := P0) (motive_2 := P1) (motive_3 := fun («idx0» : Nat) (v : Even_Seq A «idx0») => Even_Seq_filter (fun e => P0 «idx0» e) v = v) (motive_4 := fun («idx0» : Nat) (v : Odd_Seq A «idx0») => Odd_Seq_filter (fun e => P1 «idx0» e) v = v) h_Even_ezero  (fun {k : Nat} x0 ih0 => h_Even_esucc x0 ih0) (fun {k : Nat} x0 ih0 => h_Odd_osucc x0 ih0) (fun {«c0» : Nat} => by simp [Even_Seq_filter]) (fun {«c0» : Nat} a0 a1 ih0 ih1 => by simp [Even_Seq_filter, ih0, ih1]) (fun {«c0» : Nat} => by simp [Odd_Seq_filter]) (fun {«c0» : Nat} a0 a1 ih0 ih1 => by simp [Odd_Seq_filter, ih0, ih1]) u
```

and the mutual definitions `CountEven`/`CountOdd` fold the peer helpers. `tests/data/mutual_indexed_container.ledger`
checks `16 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_mutual_indexed_container_block_checks_with_its_laws_and_mutual_folding`
and by
`crates/certify/tests/data.rs::a_mutual_indexed_container_block_emits_its_helpers_laws_and_joint_principle`
and `the_mutual_indexed_container_families_build_in_lean`. The pinned refusals in
`crates/cli/tests/refusals.rs` are `data_mutual_container_unresolved` (`esucc's recursive field is
at index k, and its constraint `n = Nat_zero` puts the result index outside that field's index`)
and `data_mutual_container_sort` (`esucc's field writes Seq Odd(A, m) and its term m has sort Int,
and Odd's term component 0 is Nat`). **Reduced:** the peer container is one `Seq` step before a
declared container; a declared container over a peer indexed occurrence and nested
`Seq(Seq(Odd(A, k)))` are not emitted and stay outside this item. Per-sort `data_induction` binds
the peer container field without a container premise; the container hypotheses are carried by the
joint principle on its `h_esucc`/`h_osucc`. **Measured effect:** no declaration added or deleted, no
statement changed, fixtures added only under `tests/`, counts unchanged.

### T3 — the boundary: kept refused, unchanged

Verified with the tip binary, each refusing with its pinned message: `boundary_term_family` (`f is
not a set`), `boundary_quantified_relation` (`R is a Int, not a statement`),
`boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext` (`funext is not a
lemma`), `data_field_set` (``bad's field writes Set Bad(A) and Set Bad(A) is no container the
elimination descends into: a nested field is the declared sort under `Seq` steps or a declared
one-parameter data container``), `data_field_non_container` (``bad's field writes Pair(Bad(A)) and
Pair(Bad(A)) is Pair applied to the declared sort, and Pair is no declared container the elimination
descends into: a nested field is the declared sort under `Seq` steps or a declared one-parameter
data container``), `data_index_sort` (`Bad's index n is written at Seq Int, and an indexed family's
index is an Int: a sort index (a family indexed by types) stays out of scope`), and
`data_indexed_family` (`step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a
parameter varies between the declaration and its recursive field`), beside the T1 and T2 refusals
above and `data_mutual_index_unresolved`/`data_mutual_index_mixed`. The inline lambda/function-sort
test `crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` is present (parser
exit 2, `a declaration was expected`). Coinduction has no surface form: the probe `codata Stream(A)
= scons(A, Stream(A))` exits 2 with `a declaration was expected` (no fixture). A propositional
index equality between sorts likewise has no surface form: an index is a value term at `Int` or a
declared-sort constructor, an equality between index variables is an ordinary statement, and
cross-index equality of one family emits `False` with the kernel reading apartness only through
`data_disjoint` (no fixture). No decision beyond the five primitives was added: `ledger rules` 38
and `ledger primitives` 5 stay. No boundary form was added or weakened and no `std/` statement
moved.

### T4 — the final record: landed

This record, a docs-only change on `2f4d2157`: the stage labels corrected to the measured commits
`05fe8b1b` (T1) and `2f4d2157` (T2); the emitted Lean and every pinned refusal message quoted from
the tree; `docs/shape.md` verified unchanged where its computed-container-index passage, its
container-wrapped-peer mutual block passage, its refusal rows and its counts already match the
binary and fixtures; every per-file `N checked` claim in `README.md`, `docs/` and
`crates/cli/tests/tree.rs` checked against the 59 per-file totals (all equal);
`docs/plan/expressiveness-next11.md` bannered historical pointing here. No `std/`, rule, primitive,
emission path or test changed; counts stay 38 / 5 / 1348 / 1136 / 0 unbacked.
