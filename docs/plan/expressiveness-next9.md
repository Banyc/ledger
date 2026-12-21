# What is left of first-order expressiveness, after the declared-sort index

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan gave indexed `data` families an index at a declared
sort, the `absurd` arm on a contradictory index, and conjoined refinements in a nested match.
Probing the tip binary for this plan found the next constraints, each measured:

- **a family takes one value index only** — `data Pair(A, n : Nat, m : Nat)` and
  `data Id(A, x : Nat, y : Nat) = refl at x = y` are refused with `Pair declares 2 index
  parameters, and a family takes one value index`; so the equality family (identity type) and
  every two-index family are unwritable;
- **an index sort applied to parameters is no index sort** — `data Vec(A, n : Bag A)` where
  `Bag(A)` is a declared parameterised sort is a parse error (`a declaration was expected`): an
  index sort is `Int` or a parameterless declared `data` sort;
- **a relation's column cannot be an indexed sort** — `relation All(A, n : Nat, v : Vec(A, n))`
  is refused with `A has no sort, and a relation's column declares the sort it holds`: a relation
  cannot speak of indexed values.

Two parameters plus one index (`data Vec(A, B, n : Nat)`) check, and the `Int` and declared-sort
families, their fibre induction, `match` refinement and `absurd` arm work as before.

## 1. More than one value index (the tuple index and the equality family)

Let a family take a **tuple of value indices** (`data Pair(A, n : Nat, m : Nat) = …`, and the
equality family `data Id(A, x : Nat, y : Nat) = refl at x = y` where the constructor's constraint
equates one index with the other — a constraint over the index variables, not only over a
constructor applied to a field's index). A tuple index is one index at a product sort: each
constructor constrains each component, the constraint must determine each component from the
fields' indices (the equality family's `x = y` determines `y` from `x` and the family's result at
`(x, x)`), the sort at an index tuple is a sort (`Pair(A, 0, 1)`), fibre induction binds the
index tuple in the motive and each step carries the component constraints, `match` refines each
component, and emission writes Lean's multi-index `inductive Id (A : Type) : Nat → Nat → Type with
| refl (x : Nat) : Id A x x` and its recursor, building under the pin. A constraint that does not
determine a component (e.g. `n = m`) is refused with a pinned message naming the component.

Fixture: `tests/data/indexed_multi.ledger` with `Pair` (two components) and `Id` (`refl at x = y`,
its `Id_eq`/`data_inj`/`data_disjoint` facts, a `the` or a lemma by fibre induction), pinned in the
CLI and certify tests with a Lean build.

## 2. A relation whose column is an indexed sort

A `relation` may take a column at an indexed sort, with the index tied to the value in the same
column list: `relation All(A, n : Nat, v : Vec(A, n)) = | all_nil: All(A, Nat_zero, Vec_vnil) | …`
— the relation's column sorts instantiate at the declaration's index variables, its clauses
check, and `relation_induction` runs with the indexed column (the motive over `n` and `v`), the
emitted Lean is an inductive indexed by its columns or a plain `Prop` (`All : (n : Nat) → Vec A n
→ Prop`) that builds. If the column-index tie needs the index variable bound in the relation's
header, that is the form; a relation column whose index the clauses cannot determine is refused
with a pinned message. Fixture `tests/data/relation_indexed.ledger`, pinned in CLI and certify
tests.

## 3. An index sort applied to the family's parameters

An index sort may be a declared `data` sort applied to the family's own sort parameters:
`data Vec(A, n : Bag A)` where `Bag` is a declared parameterised sort — the index sort is now
`Bag(A)` and the constructors' constraints are `Bag`'s constructor terms at `A`. If the surface
needs the parameter application written differently, choose what reads naturally and record it;
the index sort must still be a declared sort (a sort index such as `Seq Int` stays refused with its
message). Fixture in `tests/data/indexed_bag.ledger`, pinned in CLI and certify tests. If this
cannot be made sound before items 1–2 (it is the smallest of the three), record the exact statement
and obstruction and land the rest.

## 4. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field,
coinduction, a propositional index equality between *sorts* (an index equality between terms is
item 1), a decision beyond the five primitives, and the first-order boundary unchanged: term-family
parameter (`f/1`), lambdas, `funext`, function sort, quantification over a function or a relation.
Their fixtures stay and none becomes writable.

## 5. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**Q1** the tuple index and the equality family → **Q2** a relation at an indexed sort → **Q3** an
index sort at the family's parameters → **Q4** the boundary → **Q5** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a tuple index is a sort position recognised structurally), and the effect measured. If an item
resists, land the smaller sound form (the two-component tuple before the equality constraint; the
relation column at one index before an index tuple) and record the exact statement, the obstruction
and the measurement in this file.
