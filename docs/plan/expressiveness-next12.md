# What is left of first-order expressiveness, after computed field indices and mutual indexing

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

**Measured at `906216bc` (T1).** No `std/` declaration changed: `ledger check std/main.ledger` is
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
close by `simp [filter, ih0, ih1]`. The mutual definitions emit Lean's `mutual def CountEven … def
CountOdd … end`, folding the peer helper inductives. Emission is pinned by
`crates/certify/tests/data.rs::a_mutual_indexed_container_block_emits_its_helpers_laws_and_joint_principle`
and the Lean build by `the_mutual_indexed_container_families_build_in_lean`.

**Refusals pinned.** `tests/refusals/data_mutual_container_unresolved.ledger` pins `esucc's recursive
field is at index k, and its constraint `n = Nat_zero` puts the result index outside that field's
index`; `tests/refusals/data_mutual_container_sort.ledger` pins `esucc's field writes Seq Odd(A, m)
and its term m has sort Int, and Odd's term component 0 is Nat`. Both are in
`crates/cli/tests/refusals.rs` beside their exact text.

**Measured at `11810d89` (T2).** No `std/` declaration changed: `ledger check std/main.ledger` is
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
sort, quantification over a function or a relation. Their fixtures stay and none becomes writable.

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
