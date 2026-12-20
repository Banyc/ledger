# What is left of first-order expressiveness, after the indexed family

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added the value-indexed `data` family over `Int`
(`data Vec(A, n : Int) = vnil at n = 0 | vcons(A, Vec(A, k)) at n = k + 1`), the fibre induction,
`match` refinement, indexed `fold` and the fibre description, and it recorded two reductions and two
refusals that are the shortest list of the next work:

- **the index is over `Int` only** — an index written at a declared sort (`data Bad(A, n : Seq Int)`,
  `tests/refusals/data_index_sort.ledger`) is refused: `Bad's index n is written at Seq Int, and an
  indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope`;
- **the positive-index projection is refused** — `def Head(v : Vec(A, k + 1)) : A = match v with |
  vnil => … | vcons(x, xs) => x` refuses at the `vnil` arm because `0 = k + 1` is satisfiable over
  `Int` (`k = -1`), so the arm is reachable and the arm result sort `A` is not met (`the vnil arm of
  match on Vec has sort Vec[0], and Head's result is A: the constructor's index constraint is 0, so
  the arm does not refine the fibre index`, pinned as `tests/refusals/head_positive_index.ledger`);
- **a dependent-pair match is refused** — matching two indexed values whose indices are the same
  variable refuses because the outer `vnil` refinement `n = 0` is not conjoined with the inner
  `vcons` constraint `n = k + 1` (pinned inline as `a_dependent_pair_match_is_refused`).

The refusal of `Head` is a real consequence of the index sort being `Int`; with an index that is a
declared sort, a constructor's constraint is a constructor apartness (`Nat_zero ≠ Nat_succ(k)`),
which is exactly what makes the unreachable arm unreachable.

## 1. An index at a declared sort

Let an indexed family's index be a **declared sort** value as well as an `Int`: `data Vec(A, n : Nat)
= vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)` where `Nat` is a declared `data`
sort (as in `std/data/nat.ledger`). The index constraint then compares **constructors** (an apartness
from `data_disjoint`, an injectivity from `data_inj`) instead of `Int` positions: a constructor's
constraint `n = Nat_succ(k)` and the scrutinee's index `Nat_succ(k)` determine the result index by
`data_inj`/constructor matching; a constraint `n = Nat_zero` against `Nat_succ(k)` is a
contradiction from the apartness, not an arithmetic `arith` call. Requirements:

- the surface is the existing one with the index sort written at a declared sort; the index terms are
  constructor applications at that sort (`Nat_zero`, `Nat_succ(k)`), and the constraint must still
  determine the result index from the fields' indices;
- the kernel's `SortName::Indexed`/fibre machinery reads the index at its declared sort: `data_inj`
  and `data_disjoint` for the index sort discharge the index equalities and apartnesses, and the
  emitted Lean uses the index sort's `inductive` (`inductive Vec (A : Type) : Datatype.Nat → Type`
  or whatever the emitted nat type is named) with its recursor, building under the pin;
- the `Int`-indexed family keeps working unchanged.

Fixture: `tests/data/indexed_nat_vec.ledger` with the `Nat`-indexed `Vec`, its laws and a structural
definition; pinned in the CLI and certify tests with a Lean build. A sort index (an index whose
"sort" is a family over types, the `Seq Int` probe) stays refused with its message unchanged.

## P1 measured

**Landed.** A `data` index may now be written at a declared parameterless `data` sort as well as at
`Int`; the index constraints are read structurally as constructor applications at that sort over the
fields' local index variables. The fixture uses a custom declared sort (not `Nat` by name) to pin the
structural path: `data Flag = on | off(Flag)` and
`data Vec(A, n : Flag) = vnil at n = Flag_on | vcons(A, Vec(A, k)) at n = Flag_off(k)`.

**Surface, kernel and emission.** `SortName::Indexed` carries the constructor term (`Vec(A,
Flag_off(k))`); constructor application infers the result index by substituting the recursive field's
index into the constraint (`Vec_vcons(x, xs) : Vec(A, Flag_off(k))` for `xs : Vec(A, k)`); `data_inj`
and `data_disjoint` at the family's constructors read the declaration as before; `match`/arm
refinement substitutes the constructor constraint for the index variable and compares constructor
terms structurally; `data_induction` binds the constraint's local index variables over the index
sort (`all k in Flag`) and writes the motive at the constraint. Lean emits
`inductive Vec (A : Type) : Flag → Type where` with
`| vnil : Vec A Flag.on` and `| vcons : {k : Flag} → A → Vec A k → Vec A (Flag.off k)`,
the injectivity law at the shared index, `Vec_vnil_vcons_apart` proved from the index sort's
`Flag_on_off_apart` law (with the index-equality and `HEq` premises), `Vec_cases`, `Vec_principle` as
`Vec.rec` at `P : (n : Flag) → Vec A n → Prop`, and `{n : Datatype.Flag}` binders on definitions and
lemmas.

**Fixtures and tests.** `tests/data/indexed_nat_vec.ledger` declares `Flag`, the `Flag`-indexed `Vec`,
`Vec_vcons_inj`, `Vec_apart`, `Length` with `Length_vcons`, `Code` with `Code_vcons`, and the fibre
lemma `Vec_code`; it checks `9 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::an_indexed_nat_vec_checks_with_its_laws_and_structural_definition` and, for
emission and the Lean build, in `crates/certify/tests/data.rs::an_indexed_nat_vec_emits_its_indexed_inductive_and_laws`
and `the_indexed_nat_vec_builds_in_lean`. The `Int`-indexed fixtures and Lean tests are unchanged.

**Refusals pinned.** `tests/refusals/data_index_constraint_undetermined.ledger`: `c's constraint
`n = Flag_off(k)` mentions k, which no field's index binds, so it does not determine the constructor's
result index`. `tests/refusals/data_index_constraint_constructor.ledger`: `Bad's constraint `n =
Other_here` names Other_here, which constructs Other, and the index sort Flag is not Other: a
declared-sort index compares constructors of its own sort`. `tests/refusals/data_index_sort.ledger`
(`Seq Int` as the index) keeps its existing message; `data_index_undetermined`,
`data_index_field_outside`, `data_index_malformed` and `data_indexed_family` are unchanged.

**Measured.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations / 0
refused, `report` is 1136 proved / 0 attributed, `rules` 38, `primitives` 5, audit 0 unbacked; no
`axiom`, no `source: lean:`/`from: lean:`. Witnesses added only under `tests/`; no rule or primitive
added. **Reduced:** none for P1; the positive-index projection (P2) and conjoined nested refinements
(P3) remain the separate items below.

## 2. The positive-index projection

With the declared-sort index the recorded refusal becomes a proof: `def Head(v : Vec(A,
Nat_succ(k))) : A = match v with | vnil => … | vcons(x, xs) => x` checks, because the `vnil` arm's
constraint `n = Nat_zero` contradicts the scrutinee's `Nat_succ(k)` by the index sort's apartness —
the arm is unreachable, so the absurd arm (written as the language's existing false-elimination form
in an absurd context) is accepted and emitted so Lean closes it (an `absurd`/`nomatch`/`False.elim`
of the apartness). Convert `tests/refusals/head_positive_index.ledger` into an accepted fixture
(`Head`, its defining equation `Head_vcons`), keep the `Int`-indexed `Head` refused with its
existing pinned message, and pin the new refusal for an absurd arm whose index is *not* contradictory
(`k = -1` over `Int` stays refused).

## P2 measured

**Landed.** The positive-index projection checks on the declared-sort indexed family. The surface
adds one term, `absurd`, accepted only as the body of a match arm whose constructor's index constraint
contradicts the scrutinee's index by the index sort's own `data_disjoint` (different constructors) or
injectivity down a shared constructor (`data_inj` on the field); the same arm closes inside a nested
`match` in a definition arm and in a lemma statement, not only a top-level `match`. The contradiction
is structural over the index sort's constructor applications, with no index-sort name test. An
`absurd` arm whose index is not contradictory is refused, and `absurd` outside a match arm is
refused. On emission the unreachable arm is omitted, so Lean's pattern-coverage check closes it from
the indexed inductive's own constructor disjointness; the nested-index apartness theorem is proved by
the index sort's apartness and injectivity laws rather than `cases h`.

**Fixtures and tests.** `tests/data/head_positive_index.ledger` declares `Flag`, the `Flag`-indexed
`Vec`, `Head` with its `vnil => absurd` arm, `Head_vcons` (`Head(Vec_vcons(x, xs)) = x`), the nested
forms `Pick`, `Pick_right`, `Head_match`, and the injectivity case `Nest`, `Take`, `Take_none`; it
checks `11 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::a_head_positive_index_checks_its_absurd_arm` and, for emission and the
Lean build, `crates/certify/tests/data.rs::a_head_positive_index_emits_the_indexed_projection` and
`the_head_positive_index_builds_in_lean`. The emitted `Head` is
`def Head {α1 : Type} {k : Datatype.Flag} (v : Datatype.Vec α1 (Datatype.Flag.off k)) : α1 :=
match v with | Datatype.Vec.vcons x xs => x`.

**Refusals pinned.** `tests/refusals/head_positive_index.ledger` keeps its `Int`-indexed refusal with
its existing message. `tests/refusals/head_int_not_absurd.ledger` pins the absurd arm whose index is
not contradictory: `the vnil arm of match on Vec writes an absurd body, and the arm's index
constraint 0 does not contradict the scrutinee's index k + 1 by the index sort's apartness`.

**Measured.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations / 0
refused, `report` is 1136 proved / 0 attributed, `rules` 38, `primitives` 5, audit 0 unbacked; no
`axiom`, no `source: lean:`/`from: lean:`. Witnesses added only under `tests/`; no rule or primitive
added. **Reduced:** Lean rejects an explicit impossible constructor pattern when the scrutinee's index
is a constructor application, so the emitted `match` omits the unreachable arm and lets Lean's
coverage check close it; the kernel's apartness proof is not emitted as text. Conjoined nested
refinements (P3) remain the separate item below.

## 3. Conjoined index refinements in a match

`def Swap(a : A, v : Vec(A, n), w : Vec(A, n)) = match v with | vnil => (match w with | vnil => … |
vcons(y, ys) => …) | vcons(x, xs) => …` — inside the outer `vnil` arm the index is `n = 0`, and the
inner match on `w : Vec(A, n)` must see that `w` is at index `0` too, so its `vcons` arm is
unreachable and its `vnil` arm is the only one. Conjoin the outer arm's index substitution with the
inner scrutinee's index when sorts are unified, so the inner match's constraints are checked against
the refined index; an arm that contradicts the conjoined refinement is unreachable (as in item 2 if
the index sort is a declared sort). Convert `a_dependent_pair_match_is_refused` into an accepted
fixture with its lemma; keep a pinned refusal for a dependent pair whose indices genuinely differ.

## P3 measured

**Landed.** A nested `match`'s arm refinement is conjoined with the scrutinee's already-refined
index. `kernel::datatype::refine_index_arm` computes the scrutinee index with every enclosing arm's
substitution applied; a declared-sort constraint apart at the index sort makes the arm unreachable
(`absurd`), a same-constructor constraint structurally binds its local index variables to the
scrutinee's fields (`conjoin_constraint`), and the expected fibre index is the conjunction. A
nullary index constructor is no longer mistaken for an index variable (it is a `Term::Var` of a
declared constructor). Both `arms_at_the_result` and the term `match` checker use the one helper
(`kernel::check::enter_arm_refinement`), restoring the enclosing refinements after each arm; the
emitter's function-arm walk enters the same refinement before sorting and translating each arm.

**Accepted form.** The declared-sort family (`data Flag = on | off(Flag)`, `data Vec(A, n : Flag) =
vnil at n = Flag_on | vcons(A, Vec(A, k)) at n = Flag_off(k)`) accepts
`Swap(a : A, v : Vec(A, n), w : Vec(A, n)) : Vec(A, n)` with `absurd` in the contradictory inner
arms: inside the outer `vnil` arm `n = Flag_on` is apart from the inner `vcons` constraint
`Flag_off(k)`, and inside the outer `vcons` arm `n = Flag_off(k)` joins the inner `vcons` constraint
while the inner `vnil` constraint `Flag_on` is apart. `tests/data/dependent_pair.ledger` declares
`Flag`, `Vec`, `Swap`, `Swap_nil` and `Swap_vcons` (`5 checked, 0 refused`), pinned in
`crates/cli/tests/data.rs::a_dependent_pair_conjoins_its_nested_refinements` and, for emission and
the Lean build, `crates/certify/tests/data.rs::a_dependent_pair_emits_its_conjoined_nested_matches`
and `the_dependent_pair_builds_in_lean`.

**Kept refused.** The `Int`-indexed `Swap` (`data Vec(A, n : Int) = vnil at n = 0 | vcons(A,
Vec(A, k)) at n = k + 1`) stays refused because `0 = k + 1` is satisfiable at `k = -1` and the
index sort has no apartness: its body keeps the message `the vcons arm of match on Vec has sort
Vec[k + 1], and the constructor's index constraint is k + 1, so the arm does not refine the fibre
index`. Two indexed values at genuinely distinct indices stay refused, naming the sort mismatch:
`tests/refusals/dependent_pair_indices.ledger` states `Zip(a : A, v : Vec(A, m), w : Vec(A, n)) :
Vec(A, m)` and pins `the vnil arm of match on Vec has sort Vec[n], and Zip's result is Vec[m]: the
constructor's index constraint is Flag_on, so the arm does not refine the fibre index` in
`crates/cli/tests/refusals.rs`; `tests/refusals/match_index_refinement.ledger` keeps its message.

**Measured.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations / 0
refused, `report` is 1136 proved / 0 attributed, `rules` 38, `primitives` 5, audit 0 unbacked; no
`axiom`, no `source: lean:`/`from: lean:`. Witnesses added only under `tests/`; no rule or primitive
added. **Reduced:** none beyond the recorded `Int`-indexed pair refusal (no arithmetic apartness) and
the distinct-index refusal; the emitted `Swap` omits the unreachable arms, as for `Head`.

## 4. What stays refused and is the boundary

A sort/type index (`Seq Int` as an index), a `Set` field of the recursive sort, a non-container
nested field, coinduction, a propositional index equality, a decision beyond the five primitives, and
the first-order boundary unchanged: term-family parameter (`f/1`), lambdas, `funext`, function sort,
quantification over a function or a relation. Their fixtures stay and none becomes writable.

## 5. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**P1** the declared-sort index → **P2** the positive-index projection with its absurd arm →
**P3** conjoined index refinements in a nested match → **P4** the boundary → **P5** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a declared sort index is a sort position recognised structurally), and the effect measured. If an
item resists, land the smaller sound form (declared-sort index without the absurd arm; the absurd
arm without conjoining nested refinements) and record the exact statement, the obstruction and the
measurement in this file.
