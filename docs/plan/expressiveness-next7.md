# What is left of first-order expressiveness, after match, carriers and mutual measures

> Historical tally: the counts in this file are those at the end of next7 (1348 declarations, 1136
> proved, 38 rules), superseded by `docs/plan/expressiveness-next8.md` §Final tally (1348
> declarations, 1136 proved, 38 rules).

The rule list is **38** and stays there (36 core rules plus `comprehend_in`/`comprehend_out`, the base
of the definition form). The last plan closed the `match` term, plural carriers and mutual recursion
with a measure. Probing the tip binary for this plan found that the remaining refusals of the
language are the **indexed inductive family** in every shape, and the boundary that is first-order
itself:

- `data Vec(A, n : Int) = vnil | vcons(A, Vec(A, n))` is a parse error (`a declaration was
  expected`): a `data` declaration takes sort parameters only, no value index;
- `data Pair(A, B) = stop | step(Pair(B, A), A, B)` (the pinned `tests/refusals/data_indexed_family.ledger`)
  is refused because `step`'s recursive field writes the parameters in another order — the message
  says the parameter varies, which is an index, not a parameter;
- a `Set` field of the recursive sort stays refused (a set has no induction to descend through), the
  same reason a non-container nested field is refused.

Two things are **not** gaps and need no work: a predicate parameter of any arity (`lemma t(P/2, x, y)`
checks) and several predicate parameters (`lemma t(P/1, Q/1, x)` checks).

## 1. A value-indexed `data` family

Add a `data` declaration indexed by a **term** (an `Int` expression or a declared sort value): the
index is written at the sort — the syntax the probes show missing, e.g.

```
data Vec(A, n : Int) = vnil | vcons(A, Vec(A, n))
```

with each constructor allowed to **constrain** the index (the index equations of the declaration:
`vnil` at `n = 0`, `vcons` at `n = m + 1` or `n - 1` — choose the surface that reads naturally and
record it). A declaration whose constructors write the same index at the same parameters is the
present family; one that varies it is the indexed family the refusal above names. Requirements:

- The sort at its index is a sort: `Vec(A, 3)` is a sort, `vcons(x, xs) : Vec(A, k + 1)` when
  `xs : Vec(A, k)`, an index that does not match a constructor's constraint is a refused term.
- `data_inj`/`data_disjoint` at the index-constrained constructors, and `data_induction(P/…, i)` is
  the **fibre** induction: the motive may mention the index, and the hypothesis at each constructor
  carries that constructor's index constraint (e.g. for `vnil` the index is `0`; for `vcons` the
  index is the tail's plus one). The emitted Lean is an indexed `inductive Vec (A : Type) : Int →
  Type` and its recursor, and it builds under the pin.
- `match` on an indexed value refines the index: in the `vnil` arm `n = 0`, in the `vcons` arm
  `n = k + 1` for the tail's index `k`; a `match` whose arm needs a refinement the constructor does
  not give is refused with a pinned message. Nested `match`, `match` in a statement and a definition
  recursing structurally through a `match` keep working as they do today.
- A structural definition over an indexed sort (`Length` on `Vec`, a `Head` at the positive index)
  checks and its emitted Lean builds.
- Refusals pinned, each with its exact message: an index-constraint that does not determine the
  constructor's result index, a recursive field whose index is not the constructor's constrained
  index, an index sort that is not `Int` or a declared sort (a sort index — an indexed family over
  types — stays out), and a `data` whose index is not written at the sort as the surface requires.

## 2. Index elimination: `match`, induction and `the` at the fibre

The indexed sort's own elimination has three uses that follow from item 1 and must each be stated
and checked on a fixture:

- the **induction principle over the fibre** (`all v : Vec(A, n): P(v)` by `data_induction` with the
  constructor index constraints in the step hypotheses), with the emitted recursor taking the index
  (Lean's `Vec.rec` has the index motive);
- **`match` refinement** in a definition and in a proof statement (the equality of the index with
  the constructor's index is available in the arm), including a `match` on two indexed values whose
  indices are the same variable in both (the dependent pair case);
- a description `the(v, R(...))` at the fibre, and `fold` where the container is an indexed sort
  whose index the step does not need, or a pinned refusal where a fold's step would need the index.

## 3. What stays refused and is the boundary

A `Set` field of the recursive sort (no induction through a set), a nested field through a
non-container application (the K3 refusal), an indexed family over **sorts** (a type index, not a
term index), coinduction, a construction whose index equality is a proposition rather than a term
equation, and the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`,
a function sort, quantification over a function or a relation, a decision procedure beyond the five
primitives. Their fixtures stay (including `tests/refusals/data_indexed_family.ledger`, which the
indexed family converts or keeps as the record says) and none becomes writable.

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, pinned refusals); `ledger rules` stays **38**;
`primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0 unbacked; every count equal
to the binary or labelled historical.

## Order and acceptance

**O1** the value-indexed `data` declaration with its laws and emission → **O2** the fibre
elimination (induction, `match` refinement, description) → **O3** the boundary and refusals →
**O4** the record.

Each item: a fixture that states the form (a `Vec`/`Fin`-shaped family, a definition over it, a lemma
by fibre induction), a pinned refusal for what stays refused, the emitted Lean builds under the pin
(the release gate runs), no statement weakened, no per-name or per-file branch (an index is a term
sort position, recognised structurally), and the effect measured. If an item resists, land the
smaller sound form (the index over `Int` only before a declared sort index; constructor constraints
only at the index itself before a computed index; fibre induction before `match` refinement) and
record the exact statement, the obstruction and the measurement in this file.

## O1 measured

**Landed.** A `data` declaration may take one value index written at the parameter list as
`name : Int`, and each constructor writes its result index with an `at index = term` clause:
`data Vec(A, n : Int) = vnil at n = 0 | vcons(A, Vec(A, k)) at n = k + 1`. The surface accepts
`Vec(A, 3)` and `Vec(A, k + 1)` as sorts (`SortName::Indexed`); a recursive field is written at a
local index variable (`Vec(A, k)`), which the constraint must both mention and put in the result
index (`k` appears in `k + 1`). Constructor application infers the result index from its recursive
fields (`vcons(x, xs) : Vec(A, k + 1)` for `xs : Vec(A, k)`) and refuses a mismatched index at
sort unification. `tests/data/indexed_vec.ledger` checks `5 checked, 0 refused` (`data Vec`,
`Vec_vcons_inj`, `Vec_apart`, `Length`, `Length_vcons`) and certifies under the pin.

**Laws and emission.** `data_inj` and `data_disjoint` read indexed constructors from the declaration
as before. Lean emission writes `inductive Vec (A : Type) : ℤ → Type` with
`| vnil : Vec A 0` and `| vcons : {k : ℤ} → A → Vec A k → Vec A (k + 1)`, `Vec_vcons_injective`,
`Vec_vnil_vcons_apart` (with the index-equality hypothesis and `HEq` premise, proved by solving the
linear index equation and eliminating the constructor equality), `Vec_cases` (fibre disjunction with
`HEq`), and `Vec_principle` as `Vec.rec` over the full index motive
`P : (n : ℤ) → Vec A n → Prop`. A structural definition `Length(v : Vec(A, n)) : Int` emits with
`{n : ℤ}` and recurses on the constrained tail index; `the_indexed_family_builds_in_lean` and the
release gate build it.

**Refusals pinned.** `tests/refusals/data_index_undetermined.ledger` (constraint mentions an index
no field binds), `data_index_field_outside.ledger` (recursive field's index left out of the
result index), `data_index_sort.ledger` (index written at `Seq Int` rather than `Int`) and
`data_index_malformed.ledger` (recursive field index is not a local index variable), with exact
messages in `crates/cli/tests/refusals.rs`. `tests/refusals/data_indexed_family.ledger` (`Pair(A, B)`
with `Pair(B, A)`) stays the pinned refusal: the landed surface reindexes an `Int` term on fixed sort
parameters and does not reinterpret parameter reordering as an index.

**Reduced.** The index is over `Int` only; an index over a declared sort value is refused with the
same sort-index message, so the index over a declared sort is the recorded next step. `data_induction`
in the kernel and the emitter's structure rule do not yet thread the fibre constraint and motive
through the rule-formula interface (the declaration's recursor principle is emitted and builds, but
the O2 rule-level fibre induction is not landed). `match` refinement at the fibre is not landed
(O2). Cross-index equality of one family is translated as `False` in Lean, matching the kernel's
`data_disjoint` reading of disjoint fibres; same-index equality emits ordinary Lean equality.

**Head at the positive index: kept refused, recorded.** The attempted statement is
`def Head(v : Vec(A, k + 1)) : A = match v with | vnil => … | vcons(x, xs) => x` (written with
the arm body `Vec_vnil` because no absurd term exists). `ledger check
tests/refusals/head_positive_index.ledger` refuses it with exactly `the vnil arm of match on Vec
has sort Vec[0], and Head's result is A: the constructor's index constraint is 0, so the arm does
not refine the fibre index`. The obstruction is both the arm result sort and the index equation:
`match` checks every arm at the function's result sort, the `vnil` arm binds no field of `A`, and
`0 = k + 1` is **not** a contradiction over the `Int` index — `k = -1` satisfies it, and `vnil`
inhabits `Vec(A, k + 1) = Vec(A, 0)` there. The arm is therefore reachable and no absurd-arm
exemption can be sound; Lean's dependent `match` at an indexed fibre also rejects the impossible
`Vec.vnil` pattern (`Vec.vnil` has type `Vec ?m 0`, not `Vec A (k + 1)`), and a `Vec.rec`
emission would need a noncomputable body carrying an equality premise the statement cannot supply.
Pinned in `crates/cli/tests/refusals.rs` as `head_positive_index`; no `std/` declaration moves.

**Measured at `0f55671d`.** `std/main.ledger` unchanged: `ledger check` 1348 declarations / 0
refused, `report` 1136 proved / 0 attributed, `rules` 38, `primitives` 5, audit 0 unbacked; no
axiom, no `source: lean:`/`from: lean:`. Fixtures added: `tests/data/indexed_vec.ledger` (5 checked) and the
four refusal fixtures above; tests added in `crates/cli/tests/data.rs`,
`crates/certify/tests/data.rs` and `crates/cli/tests/refusals.rs`.

## O2 measured

**Landed.** `data_induction` over an indexed family reads the conclusion's variable fibre index and
builds each given at the constructor's constraint: the constructor's local index variables are bound
over `Int` (`all k in Z`), the conclusion is the motive at the constraint (`vnil` at `0`, `vcons` at
`k + 1`), and each recursive hypothesis is the motive at the field's index. A given that does not
discharge the constraint is refused by `same` (`the given for Vec_vnil is \`0 = 0\`, and the step
says \`0 = n\``). The emitted step applies `Vec_principle` at the index motive
`fun (m : ℤ) (v : Vec α m) => …` and supplies the conclusion's index. `match` on an indexed
scrutinee refines the index variable from each constructor's constraint in sort unification and in
`arms_at_the_result`; a definition arm and a match term may return the scrutinee's fibre, and an arm
whose body does not fit the constraint is refused (`the vcons arm of match on Vec has sort Vec[0],
and Bad's result is Vec[n]: the constructor's index constraint is k + 1, so the arm does not refine
the fibre index`). Nested matches and recursion through a match keep working, and indexed match
emission leaves field-constrained constructors unannotated so Lean's dependent match refines the
index. A fibre description `the(v, R(…))` sorts at the fibre and emits that fibre's constructor as
its fallback. `fold` over an indexed family checks: `Data::fold_shape` recognises the constrained
recursive field, `fold_element` reads the declaration's parameter, and the emitted helper
`Vec_fold` takes `{n : ℤ}` and recurses on the tail, its step binding only the payload and
accumulator (no varying index enters the surface step).

**Fixtures and refusals.** `tests/data/indexed_fibre.ledger` checks `8 checked, 0 refused`
(`data Vec`, `Length`, `Vec_length` by fibre induction, `Reindex` with arm refinement,
`Reindex_vnil`, `SumCount` by fold over the indexed family, `SumCount_self`, `Desc_at_fibre`),
pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs`, with
`the_indexed_fibre_builds_in_lean` building under the pin. Refusals pinned in
`crates/cli/tests/refusals.rs`: `tests/refusals/data_fibre_step.ledger` (undischarged index
constraint in a step) and `tests/refusals/match_index_refinement.ledger` (unrefinable match arm).
Fold at the fibre is not refused; its step's surface binders do not include the varying index.
`rules` stays 38, no rule added, no `axiom`, no `source: lean:`/`from: lean:`.

**Dependent-pair match: kept refused, recorded.** The attempted definition matches two indexed
values whose indices are the same variable:

```
def Swap(a : A, v : Vec(A, n), w : Vec(A, n)) : Vec(A, n) =
  match v with
  | vnil => (match w with | vnil => Vec_vnil | vcons(y, ys) => Vec_vcons(a, ys))
  | vcons(x, xs) => (match w with | vnil => Vec_vnil | vcons(y, ys) => Vec_vcons(a, ys))
```

`ledger check` on this definition refuses it with exactly `the vcons arm of
match on Vec has sort Vec[k + 1], and the constructor's index constraint is k + 1, so the arm does
not refine the fibre index` (`exit 1`, `1 checked, 1 refused`). The outer `vnil` arm refines `n` to
`0`; the inner match's `vcons` arm keeps its own constraint `k + 1` in place instead of conjoining
`n = 0` with `n = k + 1`, so its result sort `Vec[k + 1]` does not fit the fibre `Vec[n]` refined to
`Vec[0]`. Pinned inline by `crates/cli/tests/refusals.rs::a_dependent_pair_match_is_refused`;
`tests/refusals/match_index_refinement.ledger` keeps its own pinned refusal (an arm refining to
neither `Vec[n]` nor the constructor's constraint), and no dependent-pair fixture is added.

**Reduced.** The index remains over `Int` only (an index over a declared sort value stays O1's
refusal). A nested match whose scrutinee index is a variable already refined by an enclosing arm
keeps the inner constraint in place rather than conjoining the equations; no dependent-pair data
fixture is added. `Sort::Indexed` still carries the index term without the declaration's
sort-parameter arguments (O1's shape), so a fold over a family instantiated at a concrete element
sort is read at the declaration's parameter.

**Measured at `ea4ab6d1`.** `std/main.ledger` unchanged: `ledger check` 1348 declarations / 0
refused, `report` 1136 proved / 0 attributed, `rules` 38, `primitives` 5, audit 0 unbacked; no
axiom, no `source: lean:`/`from: lean:`. Fixtures added: `tests/data/indexed_fibre.ledger` (8 checked) and the
two refusal files above; tests added in `crates/cli/tests/data.rs`,
`crates/certify/tests/data.rs` and `crates/cli/tests/refusals.rs`.

## Final tally

Measured at the tip, `ea4ab6d1` plus this docs-and-refusal-pin record (O4 changes no `std/` file and
adds no rule, primitive or Lean emission path): `ledger check std/main.ledger` is **1348** declarations and
0 refused; `ledger report std/main.ledger` ends `tree: 1136 proved, 0 attributed`; `ledger rules`
lists **38**; `ledger primitives` lists **5**; `ledger check --audit std/main.ledger` has **0**
unbacked; no `axiom`, no `source: lean:` and no `from: lean:`.

### The four items

| item | state | measured effect |
| --- | --- | --- |
| O1 | landed, with the Int-only reduction and the recorded positive-index refusal | The surface is as written: `data Vec(A, n : Int) = vnil at n = 0 \| vcons(A, Vec(A, k)) at n = k + 1`, `Vec(A, 3)` and `Vec(A, k + 1)` are `SortName::Indexed` sorts, and constructor application infers the result index from its recursive fields. `tests/data/indexed_vec.ledger` checks `5 checked, 0 refused` (`data Vec`, `Vec_vcons_inj`, `Vec_apart`, `Length`, `Length_vcons`). Emission writes the indexed `inductive`, `Vec_vcons_injective`, `Vec_vnil_vcons_apart`, `Vec_cases`, `Vec_principle` at the full index motive, and `Length` with `{n : ℤ}`, and `the_indexed_family_builds_in_lean` builds it under the pin. Refusals pinned in `crates/cli/tests/refusals.rs`: `data_index_undetermined` (`c's constraint `n = k + 1` mentions k, which no field's index binds, so it does not determine the constructor's result index`), `data_index_field_outside` (`c's recursive field is at index k, and its constraint `n = 0` puts the result index outside that field's index`), `data_index_sort` (`Bad's index n is written at Seq Int, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope`), `data_index_malformed` (`c's recursive field writes Bad(A, k + 1), and a recursive field is at a local index variable`), and `data_indexed_family` stays refused (`step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a parameter varies between the declaration and its recursive field`). **Reduced:** the index is over `Int` only (an index over a declared sort value is refused with the same sort-index message), parameter reordering is not reinterpreted as an index, and the fibre elimination below is O2. **Head kept refused, recorded:** the attempted `def Head(v : Vec(A, k + 1)) : A = match v with | vnil => … | vcons(x, xs) => x` (written with `Vec_vnil` for the `vnil` arm) refuses with `the vnil arm of match on Vec has sort Vec[0], and Head's result is A: the constructor's index constraint is 0, so the arm does not refine the fibre index`; the obstruction is that the arm must have the result sort `A`, and `0 = k + 1` is not false for `Int` (`k = -1` gives the inhabited fibre `Vec(A, 0)`), so the arm is reachable and no absurd-arm exemption is sound; pinned as `tests/refusals/head_positive_index.ledger` in `crates/cli/tests/refusals.rs`, with no `std/` declaration moved (`ledger check` 1348 declarations / 0 refused). |
| O2 | landed, with the recorded reductions | `data_induction` over an indexed family builds the fibre principle: local index variables are bound over `Int`, each hypothesis and conclusion sits at the constructor's constraint, and the emitted step applies `Vec_principle` at the index motive and supplies the conclusion's index. `match` on an indexed scrutinee refines the index variable from each constructor's constraint in sort unification and returns the scrutinee's fibre; an arm outside the refinement is refused. A fibre description `the(v, R(…))` sorts at the fibre and its fallback is that fibre's constructor. `fold` over the indexed family checks; its helper `Vec_fold` takes `{n : ℤ}`, recurses on the constrained tail, and its step binds only payload and accumulator. `tests/data/indexed_fibre.ledger` checks `8 checked, 0 refused` (`data Vec`, `Length`, `Vec_length`, `Reindex`, `Reindex_vnil`, `SumCount`, `SumCount_self`, `Desc_at_fibre`), with `the_indexed_fibre_builds_in_lean` building it under the pin. Refusals pinned: `data_fibre_step` (`the given for Vec_vnil is `0 = 0`, and the step says `0 = n``) and `match_index_refinement` (`the vcons arm of match on Vec has sort Vec[0], and Bad's result is Vec[n]: the constructor's index constraint is k + 1, so the arm does not refine the fibre index`). **Reduced:** the index remains over `Int`; a nested match on an already refined index keeps the inner constraint rather than conjoining equations, and `Sort::Indexed` carries the index term without the declaration's sort-parameter arguments. **Dependent-pair match kept refused, recorded:** `def Swap(a : A, v : Vec(A, n), w : Vec(A, n)) : Vec(A, n) = match v with | vnil => (match w with | vnil => Vec_vnil | vcons(y, ys) => Vec_vcons(a, ys)) | vcons(x, xs) => (match w with | vnil => Vec_vnil | vcons(y, ys) => Vec_vcons(a, ys))` refuses with `the vcons arm of match on Vec has sort Vec[k + 1], and the constructor's index constraint is k + 1, so the arm does not refine the fibre index` (the outer `vnil` refinement `n = 0` is not conjoined with the inner `vcons` constraint); pinned inline by `crates/cli/tests/refusals.rs::a_dependent_pair_match_is_refused`, no dependent-pair fixture added, `std/` unchanged at 1348 / 0 refused. |
| O3 | kept-refused, unchanged | The boundary fixtures all refuse at exit 1: `tests/refusals/boundary_term_family.ledger` (`f is not a set`), `boundary_funext.ledger` (`funext is not a lemma`), `boundary_quantified_function.ledger` (`f is a Int, not a statement`) and `boundary_quantified_relation.ledger` (`R is a Int, not a statement`); `data_field_set.ledger` (`Set Bad(A) is no container the elimination descends into`), `data_field_non_container.ledger` (`Pair is no declared container the elimination descends into`), `data_index_sort.ledger` (an index over sorts stays out) and `data_indexed_family.ledger` (parameter reordering stays the old refusal). The inline lambda/function-sort test `crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` remains and requires parser exit 2 with `a declaration was expected`. |
| O4 | landed | This record: the counts measured against the tip binary, the O1/O2 stage labels at `0f55671d`/`ea4ab6d1`, the shape refusal rows corrected and extended to the indexed refusals, the per-file `N checked` lines verified against `ledger check std/main.ledger`, and the next6 tally bannered historical. The positive-index projection and dependent-pair match are recorded as refused with their exact statements, messages and obstructions, pinned by `tests/refusals/head_positive_index.ledger` and `crates/cli/tests/refusals.rs::a_dependent_pair_match_is_refused`. No declaration, rule, primitive or `std/` statement moved. |

### Exact Lean emission of the indexed inductive and recursor

Copied from `ledger certify tests/data/indexed_vec.ledger --emit-lean <dir>` and matching
`crates/certify/tests/data.rs::an_indexed_family_emits_its_indexed_inductive_and_laws`:

```lean
inductive Vec (A : Type) : ℤ → Type where
  | vnil : Vec A 0
  | vcons : {k : ℤ} → A → Vec A k → Vec A (k + 1)
```

```lean
theorem Vec_principle {A : Type} {P : (n : ℤ) → Vec A n → Prop}
  (h_vnil : P (0) (Vec.vnil : Vec A 0))
  (h_vcons : ∀ {k : ℤ} (x0 : A) (x1 : Vec A k), P (k) x1 → P ((k + 1)) (Vec.vcons x0 x1 : Vec A (k + 1)))
  : ∀ (n : ℤ) (u : Vec A n), P n u := by
  intro n u
  exact Vec.rec h_vnil (fun {k} x0 x1 ih1 => h_vcons x0 x1 ih1) u
```

### The arithmetic

**1348 + 0 = 1348** declarations and **1136 + 0 = 1136** proved, 0 attributed and 0 unbacked; no
`std/` file changed, so neither total moves. Rules stay **38**: no item turns a rule into a
definition — O1 adds a value-indexed declaration form whose laws are still the existing `data_inj`,
`data_disjoint` and `data_induction`, O2 threads the fibre index through the existing `data_induction`,
`match`, `fold` and `the`, O3 keeps the boundary refused, and O4 records. Primitives stay **5**.
