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

## Q1 measured

**Landed.** A `data` family now takes a tuple of value indices, each at `Int` or a declared
parameterless data sort. Each constructor writes one constraint per component (`at n = Nat_zero, m =
Nat_zero`), a recursive field writes its index tuple of local variables (`Pair(A, k, j)`), and an
equation between two index components (`refl at x = y`) unifies them into the diagonal result `(x, x)`
whose common index is an implicit index field (`Id_refl(x)` takes one `Nat` field). `SortName::Indexed`
and the kernel's `Sort::Indexed` carry the index term tuple; constructor application infers every
component, `data_inj`/`data_disjoint` read the constrained constructors, `data_induction` binds each
index component in the motive and each step carries its component constraints, and `match` refines
every component (`Id_diag` matches `refl` at `Id(A, a, b)` and returns `Id(A, a, a)`).

**Emission.** Lean writes `inductive Pair (A : Type) : Nat → Nat → Type` with `| pair_nil : Pair A
Nat.zero Nat.zero` and `| pair : {k : Nat} → {j : Nat} → A → Pair A k j → Pair A (Nat.succ k)
(Nat.succ j)`, and `inductive Id (A : Type) : Nat → Nat → Type` with `| refl : (x : Nat) → Id A x x`
plus `Id_refl_injective`, `Id_cases`, `Id_principle`, `Pair_pair_injective`, `Pair_pair_nil_pair_apart`
(closing on `exact Nat_zero_succ_apart k hn0`), `Pair_cases` and `Pair_principle` at the two-component
motive. The fixture builds under the pin (`the_indexed_multi_family_builds_in_lean`).

**Fixtures and refusals.** `tests/data/indexed_multi.ledger` declares `Nat`, `Pair` with
`Pair_pair_inj`, `Pair_apart`, `Count`, `Count_pair`, fibre lemma `Pair_count`, `Id` with `Id_left`,
`Id_left_refl`, `Id_left_fibre`, `Id_diag`, `Id_diag_refl`, and `Int`-tuple `IPair` with `IPair_self`
and `IPair_at`; it checks `16 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::an_indexed_multi_family_checks_with_its_laws_and_structural_definition`
and in `crates/certify/tests/data.rs::an_indexed_multi_family_emits_its_multi_index_inductives_and_laws`
and `the_indexed_multi_family_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`:
`data_multi_index_undetermined` (`c writes no constraint for component m, so its result index
component m is undetermined`), `data_multi_index_tuple` (`c's recursive field index tuple binds j, and
its constraints do not mention it, so they do not determine component m`), and
`data_multi_index_malformed` (`c's recursive field writes Bad(A, k), and a recursive field is at a
local index variable tuple of 2 component(s)`). The single-index `Int` and declared-sort fixtures are
unchanged.

**Measured.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations / 0
refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38, `ledger primitives` is
5, and `check --audit` reports 0 unbacked; no `axiom`, no `source: lean:`/`from: lean:`. Witnesses are
added only under `tests/`; no rule or primitive was added. **Reduced:** none; the equality family
landed with the tuple index. Cross-index equality of one family remains emitted as `False` (the kernel
reads apartness through `data_disjoint`), and because Lean forces the `refl` constructor's index
parameter, `Id_refl_injective` is emitted as the trivial law at that forced index rather than an
`injEq` law.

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

## Q2 measured

**Landed.** A relation column may be at an indexed sort whose index terms name earlier value columns
of the same relation. The chosen surface omits an explicit sort parameter from the tuple (as every
relation does): `relation All(n : Nat, v : Vec(A, n)) = | all_nil: All(Nat_zero, Vec_vnil) |
all_cons(a : A, n : Nat, v : Vec(A, n)): All(n, v) => All(Nat_succ(n), Vec_vcons(a, v))`, where
`A` is the inferred sort parameter of `Vec(A, n)` and the columns are `n` and `v`. The equality
family works the same way: `relation Same(x : Nat, y : Nat, v : Id(A, x, y)) = | refl_case(k : Nat):
Same(k, k, Id_refl(k))`.

**Kernel.** An indexed column's value index variables are checked at declaration to be earlier
columns at the family's index sort, and a clause substitutes the earlier column arguments into the
later column's written sort before unifying the value's inferred sort, for both its conclusion and a
recursive premise. Relation application substitutes the applied tuple's earlier arguments into each
column's index terms and compares the indices structurally; `relation_induction` extends the
conclusion scope with each `all` binder at its binder set's element sort before instantiating the
declaration's sort parameters, so a later binder set (`Vec(A, n)`) sees the earlier index binder
(`n`). The sort-parameter match walks the written sort on an indexed family (`match_written`), so
`Vec(A, n)` binds `A` and checks the index.

**Emission.** The relation is a `Prop`-valued inductive whose codomain binds every column a later
index mentions dependently: `inductive All {α0 : Type} : (n : Datatype.Nat) → Datatype.Vec α0 (n) →
Prop where | all_nil : Datatype.All Datatype.Nat.zero (Datatype.Vec.vnil : Datatype.Vec α0
(Datatype.Nat.zero)) | all_cons : ∀ (a : α0) (n : Datatype.Nat) (v : Datatype.Vec α0 (n)),
Datatype.All n v → Datatype.All (Datatype.Nat.succ n) (Datatype.Vec.vcons a v)`, and
`inductive Same {α1 : Type} : (x : Datatype.Nat) → (y : Datatype.Nat) → Datatype.Id α1 (x) (y) → Prop
where | refl_case : ∀ (k : Datatype.Nat), Datatype.Same k k ((Datatype.Id.refl k : Datatype.Id α1 (k)
(k)))`. `relation_induction` emits `Datatype.All.rec (motive := fun n v _ => Datatype.All n v)` at the
motive over the index and indexed value; `Same.rec` does the same over the two index columns and the
indexed value. Both build under the pin.

**Fixtures and refusals.** `tests/data/relation_indexed.ledger` declares `Nat`, `Vec`, `All`,
`All_intro` (by `data_induction`), `All_refl` (by `relation_induction`), `Id`, `Same`,
`Same_refl`; it checks `8 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::a_relation_at_an_indexed_column_checks_with_induction` and, for emission
and the Lean build, in
`crates/certify/tests/data.rs::the_relation_indexed_fixture_emits_its_indexed_inductive_and_clauses`
and `the_relation_indexed_fixture_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`:
`relation_index_undetermined` (`Bad's column v is written at Vec(A, n), whose index `n` names n, and n
is no earlier column of Bad: an indexed column's index is one of the relation's own columns`) and
`relation_index_wrong` (`All's clause bad closes at `Vec_vnil`, which is Vec[Nat_zero], and its column
v is written at Vec(A, n): the value's index does not match the clause's index`).

**Measured.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations / 0
refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38, `ledger primitives` is
5, and `check --audit` reports 0 unbacked; no `axiom`, no `source: lean:`/`from: lean:`. Witnesses are
added only under `tests/`; no rule or primitive was added. **Reduced:** the relation header has no
explicit sort-parameter position, so `A` is inferred from `Vec(A, n)` and the relation tuple is
`All(n, v)` rather than the plan sketch's `All(A, n, v)`; a concrete element-sort instantiation is
carried by the elaboration's sort parameters rather than a separate relation argument.

## 3. An index sort applied to the family's parameters

An index sort may be a declared `data` sort applied to the family's own sort parameters:
`data Vec(A, n : Bag A)` where `Bag` is a declared parameterised sort — the index sort is now
`Bag(A)` and the constructors' constraints are `Bag`'s constructor terms at `A`. If the surface
needs the parameter application written differently, choose what reads naturally and record it;
the index sort must still be a declared sort (a sort index such as `Seq Int` stays refused with its
message). Fixture in `tests/data/indexed_bag.ledger`, pinned in CLI and certify tests. If this
cannot be made sound before items 1–2 (it is the smallest of the three), record the exact statement
and obstruction and land the rest.

## Q3 measured

**Landed.** An index sort may be a declared `data` sort applied to the family's own sort parameters.
The surface writes the application in a sort position by juxtaposition or parentheses
(`n : Bag A`, the same as `n : Bag(A)`), and a constructor field may be named (`x : A`) so a
constraint can name the field it places in the index. The fixture's exact declarations are:
`data Bag(A) = bempty | badd(A, Bag(A))` and `data Vec(A, n : Bag A) = vnil at n = Bag_bempty |
vcons(x : A, Vec(A, k)) at n = Bag_badd(x, k)`. `Bag A` is a sort, `Vec(A, n)` and `Bag(A)` bind
its sorts normally, the constructor constraints are `Bag`'s constructor terms at `A`, and
`data_disjoint`/`data_inj` read them through `Bag`'s own promoter laws; the constraint must still
mention the recursive field's local index variable (`k`), and every variable it mentions is a
constructor field (`x`) or that index variable. A constraint naming a constructor of the wrong sort
uses the declared-sort message with the index sort `Bag` named.

**Kernel and emission.** A field a constructor's result index names is forced by Lean's homogeneous
indexed equality, so the constructor's injectivity law binds that field once and concludes all
field equalities (the forced field's own equality is `f0 = f0` at the shared fibre, matching the
kernel's `data_inj` conjunction). The emitted Lean is `inductive Vec (A : Type) : Bag A → Type
where | vnil : Vec A Bag.bempty | vcons : {k : Bag A} → (x : A) → Vec A k → Vec A (Bag.badd x k)`,
its `Vec_vcons_injective`, `Vec_vnil_vcons_apart` (closed by `Bag_bempty_badd_apart g0 k hn`),
`Vec_cases`, `Vec_principle` with `P : (idx0 : Bag A) → Vec A idx0 → Prop` and
`Vec.rec` at the full index motive, plus `Length`, `Elements : Vec A n → Bag A` and the fibre lemma
`Vec_elements` by `data_induction` (binder `n : Bag A`, step binds `k` over `Bag(A)`). All build
under the pin (`the_indexed_bag_family_builds_in_lean`). The parameterless declared-sort (`Nat`,
`Flag`) and `Int` families are unchanged, and `Seq Int`/`Seq A` stay refused with their existing
message; `Bag B` (an applied sort whose arguments are not the family's parameters) is refused with
`Bad's index n is written at Bag(B), and an indexed family's index is an Int or a declared data sort
applied to the family's own parameters: a sort index (a family indexed by types) stays out of
scope`.

**Fixtures and refusals.** `tests/data/indexed_bag.ledger` declares `Bag`, `Vec`, `Vec_vcons_inj`,
`Vec_apart`, `Length`/`Length_vcons`, `Elements`/`Elements_vcons` and `Vec_elements`; it checks `9
checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::an_indexed_bag_family_checks_with_its_laws_and_structural_definition`,
and for emission and the Lean build in
`crates/certify/tests/data.rs::an_indexed_bag_family_emits_its_indexed_inductive_and_laws` and
`the_indexed_bag_family_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`:
`data_index_sort_parameters` (above), `data_index_sort_sequence` (`Bad's index n is written at Seq
A, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of
scope`), and `data_index_constraint_constructor_applied` (`Bad's constraint `n = Nat_zero` names
Nat_zero, which constructs Nat, and the index sort Bag is not Nat: a declared-sort index compares
constructors of its own sort`). `data_index_sort` (`Seq Int`) keeps its exact existing message.

**Measured.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations / 0
refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38, `ledger primitives` is
5, and `check --audit` reports 0 unbacked; no `axiom`, no `source: lean:`/`from: lean:`. Witnesses are
added only under `tests/`; no rule or primitive was added. **Reduced:** the kernel's term-sort table
still erases a declared sort's parameters (`Sort::Opaque`), so the applied index sort is recognised
structurally in the `data` declaration and emitted over the family's parameter, and the fixture
shares the parameter name `A` between `Bag` and `Vec`; the parameter substitution is not threaded
through `Sort::Indexed` for a differently named instantiation. Named constructor fields are the one
surface addition (`x : A`), read wherever a field sort is written.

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
