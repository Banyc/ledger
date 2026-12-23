# What is left of first-order expressiveness, after value parameters and telescopes

> Historical tally: the counts in this file are those at the end of next11 (1348 declarations, 1136
> proved, 38 rules), superseded by `docs/plan/expressiveness-next12.md` §Final tally (1348
> declarations, 1136 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a value parameter on a `data` sort (`data Box(x :
Int) = box`), and a constructor field's sort at a local index variable (the telescope
`tcons(x : Vec(A, k), Tele(A, k)) at n = Nat_succ(k)`). Probing the tip binary for this plan found
the three remaining refusals of the `data` declaration, each measured:

- **a field's sort at a computed index expression** — with `Vec` over `Nat`,
  `tcons(x : Vec(A, Nat_succ(k)), Tele(A, k)) at n = Nat_succ(k)` refuses with `tcons's field writes
  x : Vec(A, Nat_succ(k)) and its term `Nat_succ(k)` is no local index variable or declaration
  parameter of Vec's component 0` (the recorded R2 reduction: a telescope field takes only a bare
  local variable, not an expression over it);
- **a recursive container field of an indexed family** — `data Tree(A, n : Nat) = leaf at n =
  Nat_zero | node(Seq(Tree(A, k)), A) at n = Nat_succ(k)` refuses with `node's constraint `n =
  Nat_succ(k)` mentions k, which no field's index binds, so it does not determine the constructor's
  result index`: a container field `Seq (Tree(A, k))` does not bind the index variable `k`, so an
  indexed rose tree cannot state its children's index;
- **mutual indexed families** — `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Odd(A, k)) at
  n = Nat_succ(k)` and `data Odd(A, n : Nat) = osucc(Even(A, k)) at n = Nat_succ(k)` refuse with the
  same message (`osucc's constraint `n = Nat_succ(k)` mentions k, which no field's index binds`):
  the mutual block's peer field does not bind the index variable.

Two neighbours check and are **not** gaps: a constructor constraint at a computed index
(`at n = Nat_succ(Nat_succ(k))`) and a `decreasing Size(t)` measure over an indexed family
(`Size(v : Vec(A, n))`).

## 1. A field's sort at an index expression

Let a constructor field's sort apply a family at an **index expression** over local variables (the
constructor's index variables, the declaration's parameters, value parameters): the telescope
`tcons(x : Vec(A, Nat_succ(k)), Tele(A, k)) at n = Nat_succ(k)` and the `Int` form `Vec(A, k + 1)`
and a composition `Vec(A, Nat_succ(Nat_succ(k)))`. The expression is sorted at the family's index
sort, every variable in it is a bound local (unbound/wrong-sort refused with pinned messages), the
dependent field instantiates at that index in each clause (a `Vec(A, Nat_succ(k))` field at the
clause `n = Nat_succ(k)`), `data_inj`/`data_disjoint`/fibre `data_induction` quantify it at the
computed index, and the emitted Lean writes the field at the computed index
(`tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)`) and builds under
the pin. Refusals pinned: an expression naming an unbound variable, one of the wrong sort, and a
field sort whose index expression is not a term at the index sort.

## S1 measured

**Landed, complete.** A constructor field's sort applies an indexed family at a term over the
constructor's local variables, sorted at the family's component sort: a local index variable, a
constructor application at a declared index sort, arithmetic at `Int`, and compositions. The parser
and `normalize_declaration` already carried the field's term arguments in `SortName::Indexed`;
`Data::validate_dependent_fields` now sorts each term structurally over the local index variables,
declaration value parameters and declared index constructors instead of accepting only a bare
variable or a nullary constructor constant. The kernel's constructor application matches dependent
fields after the recursive and implicit index fields have bound the local index variables, so a
computed pattern resolves against the actual index (`Tele_tcons(v, Tele_tnil)` fixes `k = Nat_zero`
and expects `v : Vec(A, Nat_succ(Nat_zero))`; `TeleI_ticons(v, TeleI_tinil)` fixes `k = 0` and
expects `v : VecI(A, 1)`). `data_inj`, `data_disjoint`, fibre `data_induction` and structural
definitions instantiate and quantify the dependent field at its computed index, and emission already
writes the term at that index.

**Surface.** `data Tele(A, n : Nat) = tnil at n = Nat_zero | tcons(x : Vec(A, Nat_succ(k)),
Tele(A, k)) at n = Nat_succ(k)`, `data VecI(A, n : Int) = vinil at n = 0 | vconsI(A, VecI(A, k))
at n = k + 1` with `data TeleI(A, n : Int) = tinil at n = 0 | ticons(x : VecI(A, k + 1),
TeleI(A, k)) at n = k + 1`, and the composition `x : Vec(A, Nat_succ(Nat_succ(k)))` in `Tele2`.
The emitted Lean for `tcons` is
`| tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)`; the `Int`
form is `| ticons : {k : ℤ} → (x : VecI A (k + 1)) → TeleI A k → TeleI A (k + 1)` and the
composition is `| t2cons : {k : Nat} → (x : Vec A (Nat.succ (Nat.succ k))) → Tele2 A k → Tele2 A
(Nat.succ (Nat.succ k))`.

**Fixtures and refusals.** `tests/data/telescope_computed.ledger` states `Tele`, `TeleI` and `Tele2`
with injectivity, apartness, structural `Count`/`CountI`/`Count2` definitions, fibre induction
`Tele_count`/`TeleI_count`/`Tele2_count`, and concrete `Tele_one`/`TeleI_one`; it checks `22 checked,
0 refused`, pinned in `crates/cli/tests/data.rs::a_computed_telescope_checks_with_its_index_expressions_and_laws`
and in `crates/certify/tests/data.rs::a_computed_telescope_emits_its_index_expression_inductive_and_laws`
and `the_computed_telescope_family_builds_in_lean`. `tests/data/telescope.ledger` is unchanged (`9
checked, 0 refused`). **Conversion:** `tests/refusals/data_telescope_computed.ledger` was the reduced
boundary fixture for a well-sorted computed field; it is now repurposed to a malformed computed
expression, the wrong-arity application `Vec(A, Nat_succ(k, k))`, pinned as `data_telescope_computed`
with `c's field writes x : Vec(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term at Nat,
Vec's term component 0`. New fixtures pin the computed-expression forms of the other two refusals:
`tests/refusals/data_telescope_computed_unbound.ledger` (`data_telescope_computed_unbound`: `c's
field writes x : Vec(A, Nat_succ(j)) and j is neither a local index variable of the constructor nor
a declaration parameter, so Vec's term component 0 is out of scope`) and
`tests/refusals/data_telescope_computed_sort.ledger` (`data_telescope_computed_sort`: `c's field
writes x : VecI(A, Nat_succ(k) + 1) and its term Nat_succ(k) has sort Nat, and VecI's term
component 0 is Int`). The existing `data_telescope_unbound` and `data_telescope_sort` messages are
unchanged, all pinned in `crates/cli/tests/refusals.rs`.

**Measured at `79934071` (S1).** No `std/` declaration changed: `ledger check std/main.ledger` is 1348
declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, and `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Fixtures are added only under `tests/`; no rule or primitive was
added. **Reduced:** none; the `Nat` constructor-application form, the `Int` arithmetic form and the
composition all landed and build under the pin.

## 2. A container field of an indexed family

A recursive field under a declared container (`Seq`, or a declared container) at an index term:
`data Tree(A, n : Nat) = leaf at n = Nat_zero | node(Seq(Tree(A, k)), A) at n = Nat_succ(k)` — the
container field's index `k` is bound by the field (every element of the container is a `Tree(A, k)`),
so the constraint `n = Nat_succ(k)` determines the result index; the elimination descends the
container (K3's nested-container induction) with the index motive (the O2 fibre induction), the
emitted Lean is the nested `inductive Tree (A : Type) : Nat → Type` with its recursor and builds
under the pin. A structural definition over the tree (e.g. a node count folding the children)
checks. Refusals pinned: a container field at an index the constraint does not bind, and a container
field whose element family is at the wrong index sort.

## S2 measured

**Landed for `Seq` before a declared container.** A recursive field of an indexed family may sit under
one `Seq` step at a local index variable: `data Nat = zero | succ(Nat)`,
`data Tree(A, n : Nat) = leaf at n = Nat_zero | node(Seq(Tree(A, k)), A) at n = Nat_succ(k)`. The
occurrence under the container is recognised structurally (`Field::recursive_index_terms` walks the
same container steps `Field::recursion_with` does; `Data::has_seq_container` is the one predicate
for the form), its index terms bind the constructor's local index variables, and the existing
constraint check determines the result index. The kernel binds the occurrence's index against the
actual element sort in `env::bind_container_field`, so `Tree_node(c, a)` infers `Tree(A,
Nat_succ(k))` from `c : Seq(Tree(A, k))`. Fibre `data_induction` combines the nested container step
with the fibre motive: the `node` given binds `k` over `Nat`, `c` over `Seq(Tree(A, k))`, assumes
`filter(c, x, P(x, k)) = c` at the field's index, and concludes at `Nat_succ(k)`; the reflection in
formula canonicalisation also renames an index variable carried inside a `Term::Seq` sort. `match`
refinement and `absurd` are unchanged. `tests/data/indexed_container.ledger` states `Tree`,
`Tree_node_inj`, `Tree_apart`, the structural `Count` folding the children with `fold`, its equation
`Count_node`, `Zero`, and the fibre lemma `Tree_zero` (`8 checked, 0 refused`), pinned in
`crates/cli/tests/data.rs::an_indexed_container_family_checks_with_its_laws_and_structural_definition`
and in `crates/certify/tests/data.rs::an_indexed_container_family_emits_its_indexed_container_inductive_and_laws`
and `the_indexed_container_family_builds_in_lean`.

**Emission obstruction and reduction.** Lean 4.35 rejects the direct nested indexed inductive:
`List (Tree A k)` fails the kernel with `invalid nested inductive datatype 'List', nested
inductive datatypes parameters cannot contain local variables`. The emitter therefore writes the
container as a mutually defined indexed auxiliary inductive: `mutual inductive Tree (A : Type) :
Nat → Type where | leaf : Tree A Nat.zero | node : {k : Nat} → Tree_Seq A k → A → Tree A
(Nat.succ k)` beside `inductive Tree_Seq (A : Type) : Nat → Type where | nil : {«c0» : Nat} →
Tree_Seq A «c0» | cons : {«c0» : Nat} → Tree A «c0» → Tree_Seq A «c0» → Tree_Seq A «c0»`, with
`Tree_Seq_filter`, `Tree_Seq_fold`, and the surface `Seq(Tree(A, k))` sort, `nil`/`cons`, `filter`
and `fold` translating to that container. `Tree.rec` gets `motive_1 := P` and `motive_2 := fun
(«idx0» : Nat) (v : Tree_Seq A «idx0») => Tree_Seq_filter (fun e => P «idx0» e) v = v`;
`Tree_principle`'s `h_node` carries
`(Tree_Seq_filter (fun e0 => P k e0) x0 = x0) →` and is discharged at those two motives, and the
structural `Count` folds through a local `let rec` over `Tree_Seq` in its definition so Lean accepts
the entry call. **Reduced:** exactly the `Seq`-before-a-declared-container form landed;
`Bag(Tree(A, k))` at a declared container and nested `Seq(Seq(Tree(A, k)))` are not emitted (the
emitter's auxiliary container is one `Seq` step) and stay outside this item.

**Refusals pinned.** `tests/refusals/data_container_index_undetermined.ledger` pins `node's constraint
`n = Nat_succ(j)` mentions j, which no field's index binds, so it does not determine the
constructor's result index`; `data_container_index_outside.ledger` pins `node's recursive field is at
index k, and its constraint `n = Nat_zero` puts the result index outside that field's index`; and
`data_container_index_sort.ledger` pins `node's field writes Seq Tree(A, m) and its term m has sort
Int, and Tree's term component 0 is Nat`. All three are in `crates/cli/tests/refusals.rs`.

**Measured at `a0bc9699` (S2).** No `std/` declaration changed: `ledger check std/main.ledger` is 1348
declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Fixtures are added only under `tests/`; no rule or primitive added.

## 3. Mutual indexed families

A mutual block of indexed families (`data Nat = zero | succ(Nat)`,
`data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Odd(A, k)) at n = Nat_succ(k)`,
`data Odd(A, n : Nat) = osucc(Even(A, k)) at n = Nat_succ(k)`): in a mutual block, a peer field
(a field of the sibling sort at a local index variable) binds that index variable as a self
recursive field does, so each constructor's constraint determines its own result index. The block
is the existing strongly connected component of the `data` field-reference graph; no keyword is
added. Per-sort `data_inj` and `data_disjoint` hold at the constrained constructors, `data_induction`
builds each sort's fibre principle, and a mutual definition recurses on the peer field. Emission
writes Lean's mutual indexed inductives with per-sort indexed principles and the joint principle
carrying both sorts' index motives. Refusals pinned: a peer field at an index the constraint leaves
unresolved (`esucc's recursive field is at index k, and its constraint `n = Nat_zero` puts the
result index outside that field's index`), and a mutual block mixing an indexed and an unindexed
family at an index without a constraint (`esucc's constraint `n = Nat_succ(k)` mentions k, which no
field's index binds, so it does not determine the constructor's result index`).

## S3 measured

**Landed, complete for the single-index mutual block.** A mutual block of indexed families is
recognised by the existing SCC of the `data` field-reference graph (`Data::mutual_siblings` in
`crates/ast/src/decl.rs`; `kernel::check::import` and `Checker::declare_sorts` declare the file's
sorts together so a sibling is in scope while its peer is materialized). A peer indexed field
(`Odd(A, k)` in `Even` and `Even(A, k)` in `Odd`) binds `k` exactly as a self recursive field does;
the constructor's constraint determines its own result index, and `validate_dependent_fields` reads
the peer's index sort for the local variable. The kernel and emitter treat the peer field as a
block-sort field (`Datatypes::mutual_field`), so `match` refinement, the mutual structural
definition check, and Lean's mutual recursor all read it.

**Surface and laws.** `tests/data/mutual_indexed.ledger` states `Nat`, `Even`, `Odd` (`esucc` and
`osucc` constrain `n = Nat_succ(k)`), `Even_esucc_inj`, `Even_apart`, `Odd_osucc_inj`, the mutual
definitions `CountEven`/`CountOdd` over the peer field, their equations, and the fibre lemmas
`Even_count` and `Odd_count` (`13 checked, 0 refused`). `data_induction` on either sort binds the
constructor's local index variable `k` at the peer field's index and concludes at the variable fibre;
the joint principle is the emitted `Even_Odd_principle` carrying both sorts' indexed motives
`{P0 : («idx0» : Nat) → Even A «idx0» → Prop} {P1 : («idx0» : Nat) → Odd A «idx0» → Prop}` over `Even.rec`/`Odd.rec`.

**Emission.** Lean 4.35 accepts the direct mutual indexed block, so no obstruction arose:

```
mutual
inductive Even (A : Type) : Nat → Type where
  | ezero : Even A Nat.zero
  | esucc : {k : Nat} → Odd A k → Even A (Nat.succ k)
inductive Odd (A : Type) : Nat → Type where
  | osucc : {k : Nat} → Even A k → Odd A (Nat.succ k)
end
```

with `Even.esucc`/`Odd.osucc` injectivity, `Even.ezero_esucc_apart`, `Even_cases`, `Odd_cases`,
per-sort `Even_principle`/`Odd_principle` at their indexed motives (the other sort's motive constant
at `True` over `(a : Nat) → (Odd A a) → Prop`), and the joint `Even_Odd_principle`:

```
theorem Even_Odd_principle {A : Type}
  {P0 : («idx0» : Nat) → Even A «idx0» → Prop}
  {P1 : («idx0» : Nat) → Odd A «idx0» → Prop}
  (h_Even_ezero : P0 Nat.zero (Even.ezero : Even A Nat.zero))
  (h_Even_esucc : ∀ {k : Nat} (x0 : Odd A k), P1 k x0 → P0 (Nat.succ k) (Even.esucc x0 : Even A (Nat.succ k)))
  (h_Odd_osucc : ∀ {k : Nat} (x0 : Even A k), P0 k x0 → P1 (Nat.succ k) (Odd.osucc x0 : Odd A (Nat.succ k)))
  : (∀ («idx0» : Nat) (u : Even A «idx0»), P0 «idx0» u) ∧
    (∀ («idx0» : Nat) (u : Odd A «idx0»), P1 «idx0» u) := by
  constructor
  · intro «idx0» u
    exact Even.rec (motive_1 := P0) (motive_2 := P1) h_Even_ezero
      (fun {k : Nat} x0 ih0 => h_Even_esucc x0 ih0)
      (fun {k : Nat} x0 ih0 => h_Odd_osucc x0 ih0) u
  · intro «idx0» u
    exact Odd.rec (motive_1 := P0) (motive_2 := P1) h_Even_ezero
      (fun {k : Nat} x0 ih0 => h_Even_esucc x0 ih0)
      (fun {k : Nat} x0 ih0 => h_Odd_osucc x0 ih0) u
```

The emitted mutual definitions are Lean's `mutual def CountEven … def CountOdd … end`; the module
builds under the pin in `crates/certify/tests/data.rs::the_mutual_indexed_families_build_in_lean`, with
emission pinned by `a_mutual_indexed_block_emits_its_indexed_inductives_laws_and_joint_principle` and
checking by `crates/cli/tests/data.rs::a_mutual_indexed_block_checks_with_its_laws_and_mutual_definition`.

**Refusals pinned.** `tests/refusals/data_mutual_index_unresolved.ledger` pins `esucc's recursive
field is at index k, and its constraint `n = Nat_zero` puts the result index outside that field's
index`; `tests/refusals/data_mutual_index_mixed.ledger` pins `esucc's constraint `n = Nat_succ(k)`
mentions k, which no field's index binds, so it does not determine the constructor's result index`.
Both are in `crates/cli/tests/refusals.rs`.

**Measured at `54beeed0` (S3).** No `std/` declaration changed: `ledger check std/main.ledger` is 1348
declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, and `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Fixtures are added only under `tests/`; no rule or primitive added.
**Reduced:** the mutual indexed block is emitted directly (Lean 4.35 has no restriction here); the
fixture exercises one declared-sort index (`Nat`) and the peer field is a direct indexed field of a
sibling (a peer under a container or a mutual block mixing indexed and unindexed sorts with a
well-formed constraint is not emitted).

## Final tally

Measured at the S5 tree (this docs-only change on `54beeed0`): `ledger check std/main.ledger` is
**1348 declarations, 0 refused**; `ledger report std/main.ledger` ends `tree: 1136 proved, 0
attributed`; `ledger rules` lists **38**; `ledger primitives` lists **5**; `ledger check --audit
std/main.ledger` exits 0 with **0 `unbacked`** lines. No `std/` file changed at S1–S5, so every stage
measured 1348 declarations and 1136 proved: S1 at `79934071`, S2 at `a0bc9699`, S3 at `54beeed0`,
S4 and S5 at this tree. `std/` declares no `axiom` and carries no `source: lean:` or `from: lean:`
clause.

### S1 — a field's sort at a computed index expression: landed

The surface is as written: `Tele` with `tcons(x : Vec(A, Nat_succ(k)), Tele(A, k)) at n =
Nat_succ(k)`, `TeleI` with `ticons(x : VecI(A, k + 1), TeleI(A, k)) at n = k + 1`, and `Tele2` with
`t2cons(x : Vec(A, Nat_succ(Nat_succ(k))), Tele2(A, k)) at n = Nat_succ(Nat_succ(k))`. The emitted
Lean field at the computed index is exactly
`| tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)`, with
`| ticons : {k : ℤ} → (x : VecI A (k + 1)) → TeleI A k → TeleI A (k + 1)` and
`| t2cons : {k : Nat} → (x : Vec A (Nat.succ (Nat.succ k))) → Tele2 A k → Tele2 A (Nat.succ (Nat.succ k))`.
`tests/data/telescope_computed.ledger` checks **22 checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::a_computed_telescope_checks_with_its_index_expressions_and_laws` and by
`crates/certify/tests/data.rs::a_computed_telescope_emits_its_index_expression_inductive_and_laws`
and `the_computed_telescope_family_builds_in_lean`; `tests/data/telescope.ledger` is unchanged at
9 checked, 0 refused. Refusals pinned in `crates/cli/tests/refusals.rs`, each exact message:
`data_telescope_computed` (the converted malformed `Vec(A, Nat_succ(k, k))` fixture):
``c's field writes x : Vec(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term at Nat, Vec's term component 0``;
`data_telescope_computed_unbound`:
`c's field writes x : Vec(A, Nat_succ(j)) and j is neither a local index variable of the constructor nor a declaration parameter, so Vec's term component 0 is out of scope`;
`data_telescope_computed_sort`:
`c's field writes x : VecI(A, Nat_succ(k) + 1) and its term Nat_succ(k) has sort Nat, and VecI's term component 0 is Int`;
and the existing `data_telescope_unbound`:
`c's field writes x : Vec(A, j) and j is neither a local index variable of the constructor nor a declaration parameter, so Vec's term component 0 is out of scope`,
and `data_telescope_sort`:
`c's field writes x : VecI(A, k) and its term k has sort Nat, and VecI's term component 0 is Int`.
**Reduced / kept refused:** none; the `Nat` constructor-application form, the `Int` arithmetic form
and the composition all landed and build under the pin.

### S2 — a recursive container field of an indexed family: landed for one `Seq` step, reduced

The surface is `data Tree(A, n : Nat) = leaf at n = Nat_zero | node(Seq(Tree(A, k)), A) at n =
Nat_succ(k)`. `tests/data/indexed_container.ledger` checks **8 checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::an_indexed_container_family_checks_with_its_laws_and_structural_definition`
and by `crates/certify/tests/data.rs::an_indexed_container_family_emits_its_indexed_container_inductive_and_laws`
and `the_indexed_container_family_builds_in_lean`. The emitted Lean is the mutual indexed block:

```
mutual
inductive Tree (A : Type) : Nat → Type where
  | leaf : Tree A Nat.zero
  | node : {k : Nat} → Tree_Seq A k → A → Tree A (Nat.succ k)
inductive Tree_Seq (A : Type) : Nat → Type where
  | nil : {«c0» : Nat} → Tree_Seq A «c0»
  | cons : {«c0» : Nat} → Tree A «c0» → Tree_Seq A «c0» → Tree_Seq A «c0»
end
```

with `Tree_Seq_fold`, `Tree_Seq_filter`, and the recursor principle quoted exactly:

```
theorem Tree_principle {A : Type} {P : («idx0» : Nat) → Tree A «idx0» → Prop}
  (h_leaf : P Nat.zero (Tree.leaf : Tree A Nat.zero))
  (h_node : ∀ {k : Nat} (x0 : Tree_Seq A k) (x1 : A), (Tree_Seq_filter (fun e0 => P k e0) x0 = x0) → P (Nat.succ k) (Tree.node x0 x1 : Tree A (Nat.succ k)))
  : ∀ («idx0» : Nat) (u : Tree A «idx0»), P «idx0» u := by
  intro «idx0» u
  exact Tree.rec (motive_1 := P) (motive_2 := fun («idx0» : Nat) (v : Tree_Seq A «idx0») => Tree_Seq_filter (fun e => P «idx0» e) v = v) h_leaf (fun {k} x0 x1 ih0 => h_node x0 x1 ih0) ...
```

Refusals pinned in `crates/cli/tests/refusals.rs`: `data_container_index_undetermined`:
``node's constraint `n = Nat_succ(j)` mentions j, which no field's index binds, so it does not determine the constructor's result index``;
`data_container_index_outside`:
``node's recursive field is at index k, and its constraint `n = Nat_zero` puts the result index outside that field's index``;
`data_container_index_sort`:
`node's field writes Seq Tree(A, m) and its term m has sort Int, and Tree's term component 0 is Nat`.
**Reduced:** only `Seq` at one step before a declared container landed; a declared container over an
indexed occurrence (`Bag(Tree(A, k))`) and nested `Seq(Seq(Tree(A, k)))` stay outside this item and
are not emitted (the emitter's auxiliary container is one `Seq` step).

### S3 — mutual indexed families: landed for a single-index peer block, reduced

The surface is `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Odd(A, k)) at n = Nat_succ(k)`
and `data Odd(A, n : Nat) = osucc(Even(A, k)) at n = Nat_succ(k)`.
`tests/data/mutual_indexed.ledger` checks **13 checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::a_mutual_indexed_block_checks_with_its_laws_and_mutual_definition` and by
`crates/certify/tests/data.rs::a_mutual_indexed_block_emits_its_indexed_inductives_laws_and_joint_principle`
and `the_mutual_indexed_families_build_in_lean`. The emitted mutual indexed block is:

```
mutual
inductive Even (A : Type) : Nat → Type where
  | ezero : Even A Nat.zero
  | esucc : {k : Nat} → Odd A k → Even A (Nat.succ k)
inductive Odd (A : Type) : Nat → Type where
  | osucc : {k : Nat} → Even A k → Odd A (Nat.succ k)
end
```

The joint principle is quoted exactly:

```
theorem Even_Odd_principle {A : Type} {P0 : («idx0» : Nat) → Even A «idx0» → Prop} {P1 : («idx0» : Nat) → Odd A «idx0» → Prop}  (h_Even_ezero : P0 Nat.zero (Even.ezero : Even A Nat.zero)) (h_Even_esucc : ∀ {k : Nat} (x0 : Odd A k), P1 k x0 → P0 (Nat.succ k) (Even.esucc x0 : Even A (Nat.succ k))) (h_Odd_osucc : ∀ {k : Nat} (x0 : Even A k), P0 k x0 → P1 (Nat.succ k) (Odd.osucc x0 : Odd A (Nat.succ k))) : (∀ («idx0» : Nat) (u : Even A «idx0»), P0 «idx0» u) ∧ (∀ («idx0» : Nat) (u : Odd A «idx0»), P1 «idx0» u) := by
  constructor
  · intro «idx0» u
    exact Even.rec (motive_1 := P0) (motive_2 := P1) h_Even_ezero  (fun {k : Nat} x0 ih0 => h_Even_esucc x0 ih0) (fun {k : Nat} x0 ih0 => h_Odd_osucc x0 ih0) u
  · intro «idx0» u
    exact Odd.rec (motive_1 := P0) (motive_2 := P1) h_Even_ezero  (fun {k : Nat} x0 ih0 => h_Even_esucc x0 ih0) (fun {k : Nat} x0 ih0 => h_Odd_osucc x0 ih0) u
```

Refusals pinned in `crates/cli/tests/refusals.rs`: `data_mutual_index_unresolved`:
``esucc's recursive field is at index k, and its constraint `n = Nat_zero` puts the result index outside that field's index``;
`data_mutual_index_mixed`:
``esucc's constraint `n = Nat_succ(k)` mentions k, which no field's index binds, so it does not determine the constructor's result index``.
**Reduced:** the mutual indexed block is emitted directly (Lean 4.35 has no restriction here); the
fixture exercises one declared-sort index (`Nat`) and the peer field is a direct indexed field of a
sibling; a peer under a container and a mutual block mixing indexed and unindexed sorts with a
well-formed constraint are not emitted.

### S4 — the first-order boundary: kept refused, unchanged

All four boundary fixtures refuse as pinned in `crates/cli/tests/refusals.rs`:
`boundary_term_family` (`f is not a set`), `boundary_quantified_relation` (`R is a Int, not a
statement`), `boundary_quantified_function` (`f is a Int, not a statement`), and `boundary_funext`
(`funext is not a lemma`). The `data` boundary refusals refuse with their existing messages:
`data_field_set` (``bad's field writes Set Bad(A) and Set Bad(A) is no container the elimination descends into: a nested field is the declared sort under `Seq` steps or a declared one-parameter data container``),
`data_field_non_container` (``bad's field writes Pair(Bad(A)) and Pair(Bad(A)) is Pair applied to the declared sort, and Pair is no declared container the elimination descends into: a nested field is the declared sort under `Seq` steps or a declared one-parameter data container``),
`data_index_sort` (`Bad's index n is written at Seq Int, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope`), and `data_indexed_family`
(`step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a parameter varies between the declaration and its recursive field`),
beside the telescope, container and mutual refusals above. The inline lambda/function-sort test
`crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` is present (parser exit
2, `a declaration was expected`). No boundary form was added or weakened.

### S5 — the final record: landed

This record: each stage section is labelled with its measured commit (`79934071`, `a0bc9699`,
`54beeed0`); every touched claim in `docs/shape.md` is checked against the tree (the computed field
index expression, the indexed container field, the mutual indexed families, the refusal rows and
every count); every per-file `N checked` line in `README.md`, `docs/` and
`crates/cli/tests/tree.rs` agrees with the binary's 59 per-file totals, with historical plan tallies
bannered (`docs/plan/expressiveness-next10.md` now points here); and no `std/`, rule, primitive or
emission path changed.

### Counts and arithmetic

**1348 + 0 = 1348** declarations and **1136 + 0 = 1136** proved, 0 attributed and 0 unbacked. No
`std/` file changed at S1–S5, so neither total moves. Rules stay **38** and no rule is retired or
added: S1 sorts a field's index expression and reuses `data_inj`/`data_disjoint`/`data_induction`;
S2 recognises a container occurrence structurally and reuses the container elimination and fibre
induction; S3 reads the existing `data` SCC as a mutual block and reuses the indexed laws and
induction; S4 keeps the boundary refused; S5 records. Primitives stay **5**, no `axiom` is added,
and there is no `source: lean:`/`from: lean:`.
