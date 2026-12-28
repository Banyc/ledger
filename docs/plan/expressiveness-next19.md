# What is left of first-order expressiveness, after concrete sort arguments, value parameters, multi-position containers and affine integer fresh indices

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed a declared sort's concrete sort arguments and
ordinary applied-sort fields (W1), a value parameter at any first-order sort (W2), a nested field
under a container at several recursive or fixed declared-sort positions (W3), and a
constructor-introduced fresh index variable at an `Int` index in the affine form (W4), recording
**63 files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0
unbacked** at `2e6859a2`. Probing the tip binary for this plan found four remaining first-order
shapes, each measured:

- **a multi-index constructor cannot introduce a fresh index variable** —
  `data PairIdx(A, x : Nat, y : Nat) = mk at x = Nat_succ(k), y = Nat_succ(j)` refuses `mk's
  constraint for component x mentions k, which no field's index binds, so it does not determine
  component x`; using the same fresh variable in both components refuses the same way, and
  `data IPair(n : Int, m : Int) = ip at n = k * 2, m = k + 1` refuses `ip's constraint for component
  n mentions k, which no field's index binds, so it does not determine component n`. The next13 U1
  declared-sort form and W4 affine `Int` form both land for one `index` component only; a tuple of
  indices cannot introduce a variable in any component;
- **a declared data sort applied to concrete sort arguments cannot be an index sort** —
  `data Bag(A) = bempty | badd(A, Bag(A))` with `data Bad(A, n : Bag(Int)) = bad at n =
  Bag_bempty` refuses `Bad's index n is written at Bag(Int), and an indexed family's index is an
  Int or a declared data sort applied to the family's own parameters: a sort index (a family
  indexed by types) stays out of scope`; `Bag(A)` indexed at the family's own parameter works, and
  W1 now carries concrete sort arguments through declared sorts, so a family indexed by `Bag(Int)`
  (a declared data sort at concrete arguments) stays unwritable;
- **a dependent match cannot take a constructor-headed compound scrutinee** —
  `(match Nat_succ(k) with | zero => Vec_vnil | succ(j) => Vec_vcons(x, Vec_vnil))` refuses `match
  on Nat_succ(k) refines the result sort, and the scrutinee is no variable`, and writing the
  impossible `zero` arm as `absurd` refuses `the zero arm of match on Nat writes an absurd body, and
  Nat carries no index constraint to contradict`. A match term on a compound scrutinee already
  checks at a constant result sort; only the dependent result sort and the unreachable-arm reading
  need the scrutinee's constructor head;
- **a definition call cannot be an index term in a declared-sort constraint or field** — with
  `def Flip(n : Nat) : Nat = Nat_succ(n)`, `data Even(n : Nat) = ezero at n = Flip(k) | esucc(Even(k))
  at n = Flip(k)` refuses `Even's constraint n = Flip(k) names Flip, which is no constructor of the
  index sort Nat: a declared-sort index compares constructors of its own sort`, and with
  `def Double(n : Nat) : Nat = match n with | zero => Nat_zero | succ(k) => Nat_succ(Nat_succ(Double(k)))`,
  `data Box(A, n : Nat) = box(A)` with `data Wrap(A) = wrap(Box(A, Double(Nat_zero)))` refuses
  `wrap's field writes Box(A, Double(Nat_zero)) and its term Double(Nat_zero) is no term at Nat,
  Box's term component 0`. Function signatures and arguments already normalize a definition call in
  an index term (`Add(m, n)`); data index constraints and computed field indices still accept only
  constructor terms.

Already working at the baseline (so not gaps): nested container composition
`Bag(Two(Tree(A), Tree(A)))`; a definition over a concrete `Tree(Int)` with a nested pattern;
a value-parameter-indexed field `data Tag(n : Nat) = tag(Vec(Int, n))`; mutual concrete data
(`Even(Int)`/`Odd(Int)`); and the W1–W4 concrete sort, value-parameter, multi-position container
and affine fresh-index fixtures.

## 1. Fresh index variables in every component of a multi-index family

Extend the declared-sort fresh-variable form (`Fin`) and the affine `Int` fresh-variable form (W4)
from one index component to every component of a tuple-indexed family: a variable in one component's
constraint that no field's index binds is introduced at that component's index sort; a constructor
application allocates a fresh term metavariable per introduced variable and unifies it with the
expected index tuple; `data_inj`, `data_disjoint`, match refinement/`absurd` and fibre
`data_induction` read each component's constraint independently. Then `data PairIdx(A, x : Nat, y :
Nat) = mk at x = Nat_succ(k), y = Nat_succ(j)` (two fresh declared-sort variables, and a shared
variable if written) and `data IPair(n : Int, m : Int) = ip at n = k * 2, m = k + 1` (affine fresh
`Int` variables across components) check, with emitted Lean indexed inductives carrying each fresh
implicit index argument and building under the pin. A component with no determining constraint, a
variable used at two component sorts, a cancelling constraint and a non-affine `Int` fresh
constraint stay refused with pinned messages. Fixture `tests/data/multi_index_fresh.ledger` pinned
in the CLI and certify tests with a Lean build.

## X1 measured

**Measured at `7ed5a912`.**

**Landed.** `ast::constructor_fresh_vars` now reads every component constraint independently, each
fresh variable typed at that component's index sort; `Data::refusal_with` validates each component
through `check_declared_index_term` / `check_carrier_index_term` / `int_index_affine` with one
shared fresh-variable sort table; `resolve_multi_constraints` keeps fresh terms in the resolved
constraints, and the emitter allocates a fresh term metavariable per fresh variable, solves the
`Int` component equations component by component, and writes each solved implicit argument
(`IPair.ip (k := 3)`), while declared-sort fresh variables stay implicit in each component's Lean
index binder. Kernel constructor application, `data_inj`, `data_disjoint`, match
refinement/`absurd` and fibre `data_induction` already read the index tuple component by component
and now receive every component's fresh variables from `constructor_fresh_vars`.

**Fixture.** `tests/data/multi_index_fresh.ledger` checks `19 checked, 0 refused, 0 attributed`:
`PairIdx` (two fresh declared-sort variables), `PairShared` (one shared fresh declared-sort
variable), `IPair` (affine fresh `Int` variables across components, including shared `k`),
`PairRec` (fresh base component, recursive step binding both components, `data_inj`,
`data_disjoint`, match refinement, impossible arm, structural definition and fibre induction), and
applications at symbolic and concrete indices. It is pinned by
`crates/cli/tests/data.rs::a_multi_index_fresh_family_checks_with_its_laws_and_fibre`, emitted by
`crates/certify/tests/data.rs::a_multi_index_fresh_family_emits_its_indexed_inductives_and_laws`,
and builds under the pin in
`crates/certify/tests/data.rs::the_multi_index_fresh_family_builds_in_lean`.

**Refusals pinned.** `tests/refusals/data_multi_fresh_sort.ledger`: `c's constraint `m = k + 1`
uses k at both Nat and Int: a constructor-introduced index variable has one sort`.
`tests/refusals/data_multi_fresh_non_affine.ledger`: `c's constraint `n = k * k` is not affine, and
an Int index constraint is affine over Int variables and numerals`.
`tests/refusals/data_multi_fresh_cancelling.ledger`: `c's constraint for component n mentions k,
which no field's index binds, so it does not determine component n`. The existing missing/unbound
component fixtures (`data_multi_index_undetermined`, `data_multi_index_tuple`,
`data_multi_index_malformed`) are unchanged.

**Counts.** No `std/` file changed and no law was added or weakened: after the change the binary
still reports `63 files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5
primitives, 0 unbacked` (baseline `2e6859a2`, next19 plan `cb682d35`), so `README.md`, `docs/` and
`crates/cli/tests/tree.rs` counts are unchanged. `certify: run` (the changed emitter and fixture
Lean build run under the pin).

## 2. A declared data index sort at concrete sort arguments

Generalize `Data::index_data`: a declared data sort applied to any first-order sort arguments
(its own parameters, concrete built-in sorts, `Set`/`Seq`/product sorts, or another declared sort
applied to arguments) is a valid index sort, not only the declaration's own sort parameters. Then
`data Bag(A) = bempty | badd(A, Bag(A))` with `data Bad(A, n : Bag(Int)) = bad at n = Bag_bempty`
checks, its `data_induction` binds the index at `Bag(Int)` and its pattern clauses read
`Bag(Int)`'s constructors at `Int`; a family indexed by a sequence of a declared sort used as the
argument of a declared data sort also checks, and the emitted Lean indexed inductive builds under
the pin. The literal compound-sort boundary stays exactly: an index sort written directly as `Seq
Int`, `Set Int` or a product `Int * Rat` is still refused with the existing messages, and an
unknown or malformed sort argument is refused with a pinned message. The `Bag(A)` own-parameter
fixture stays unchanged. Fixture `tests/data/index_applied_sort.ledger` pinned in the CLI and
certify tests with a Lean build.

## X2 measured

**Measured at `1bc86e59`.**

**Landed.** `Data::index_data` now accepts a declared data sort applied to any first-order sort
arguments: the family's own parameters, concrete built-in sorts, `Set`/`Seq`/product sorts, and
another non-indexed declared data sort applied to such arguments at its arity. `index_field_sort`
substitutes the applied arguments recursively through every field sort former, including nested
applied sorts, `Seq`/`Set`/product and the index sort's own recursive fields, so `Bag_badd`'s payload
reads `Int` at `Bag(Int)` and `Seq(Nat)` at `Bag(Seq(Nat))`. `Data::refusal_with` still refuses a
literal compound index sort (`Seq Int`, `Seq A`, `Set Int`, `Int * Rat`) with the existing Int
message, and refuses an unknown or malformed sort argument (`Bag B`, `Bag(Int, Int)`) with the
applied-sort message. The emitter keeps a premise's written formula for the theorem signature when
it elaborates, so a definition unfolded during normalization does not lose the concrete index sort
its application fixed (`Bag ℤ`, `Bag (List Nat)`, `Bag (Box ℤ)`); premises with a free carrier in a
quantifier set keep the normalized form.

**Fixture.** `tests/data/index_applied_sort.ledger` checks `18 checked, 0 refused`: `Bad(A, n :
Bag(Int)) = bad at n = Bag_bempty`, the recursive `BagVec` over `Bag(Int)` with `data_disjoint`,
`data_inj`, pattern clauses (`BagIntSum` reading `badd`'s payload at `Int`), structural `BagVec_code`
and fibre `data_induction` at `Bag(Int)`, `SeqBag` over `Bag(Seq(Nat))`, and `BoxBag` over
`Bag(Box(Int))`. It is pinned by
`crates/cli/tests/data.rs::an_applied_index_sort_family_checks_with_its_laws_and_fibre_induction`,
emitted by
`crates/certify/tests/data.rs::an_applied_index_sort_family_emits_its_indexed_inductives_and_laws`,
and builds under the pin in
`crates/certify/tests/data.rs::the_applied_index_sort_family_builds_in_lean`. The existing
`tests/data/indexed_bag.ledger` own-parameter fixture stays unchanged at `9 checked, 0 refused`.

**Refusals pinned.** `tests/refusals/data_index_sort.ledger` (`Seq Int`), `data_index_sort_sequence.ledger`
(`Seq A`), `data_index_set.ledger` (`Set Int`) and `data_index_product.ledger` (`Int * Rat`):
`Bad's index n is written at <sort>, and an indexed family's index is an Int: a sort index (a family
indexed by types) stays out of scope`. `data_index_sort_parameters.ledger` (`Bag B`) and
`data_index_sort_argument.ledger` (`Bag(Int, Int)`): `Bad's index n is written at <sort>, and an
indexed family's index is an Int or a declared data sort applied to first-order sort arguments: a
sort index (a family indexed by types) stays out of scope`. `data_index_carrier.ledger` keeps the
carrier refusal with the updated first-order-argument wording.

**Counts.** No `std/` file changed and no law was added or weakened: the binary still reports `63
files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked`
(baseline after X1 `7ed5a912`), so `README.md`, `docs/` and `crates/cli/tests/tree.rs` counts are
unchanged. `certify: run` (the changed emitter's fixture Lean build and the `std/main.ledger` release gate both passed under the pin; the full certify profile is the X5 record).

## 3. A dependent match on a constructor-headed compound scrutinee

Let a match term whose scrutinee is a constructor-headed term (`Nat_succ(k)`, `pair(a, b)`,
`Vec_vcons(x, xs)`) refine the result sort through the constructor's equality with each arm's
pattern: the arm whose pattern constructor matches the scrutinee head is read at the pattern's
fields unified with the scrutinee's fields (`succ(j)` on `Nat_succ(k)` has `j = k`), and an arm whose
pattern constructor differs is unreachable and accepts `absurd` (the absurd-body rule reads the
constructor discrepancy as the contradiction, as an indexed arm reads index apartness). Then
`(match Nat_succ(k) with | zero => absurd | succ(j) => Vec_vnil)` checks at a dependent result sort,
a non-dependent compound match keeps checking, and the emitted Lean is a `match`/`nomatch` over the
normalized scrutinee building under the pin. A genuinely unreachable arm that is not `absurd`, and
a pattern that does not determine the result sort, stay refused with pinned messages. The old
`dependent_match_scrutinee`/`absurd_outside_arm` fixtures are updated only where the new form
accepts them; the first-order boundary stays unchanged. Fixture
`tests/data/compound_scrutinee_match.ledger` pinned in the CLI and certify tests with a Lean build.

## X3 measured

**Measured at `4dffcd4a`.**

**Landed.** `kernel::env` reads a match scrutinee's constructor head with `Clauses::of_term` for a
declared sort, the sequence (`nil`/`cons`), and the product (`pair`) — including a nullary
constructor — and excludes the integer clauses (`Int` literals and `t + 1`) from that reading
because `t + 1` is not a guaranteed-positive constructor and the `Int` index and affine apartness
forms stay as before. For an arm whose pattern constructor matches the head,
`pattern::match_arm_values` unifies the pattern's fields with the scrutinee's fields (binding
`succ(j)` on `Nat_succ(k)` as `j = k`), refines the arm's result sort through the field equation,
generalizes the field binders back to the enclosing scope, and refuses a binder that stands
outside its pattern with the existing `does not determine the result sort` message. An arm whose
pattern constructor differs at the head or a known nested constructor is unreachable: `absurd`
closes it regardless of index apartness, while a non-absurd body at another result sort is refused
with `the <ctor> arm of match on <sort> is unreachable, and an unreachable arm writes absurd`. A
non-dependent compound match with an unreachable arm at the same result sort keeps checking. The
emitter applies the same head field unification and emits `match` over the normalized scrutinee,
with a `nomatch` form for an all-absurd arm set.

**Fixture.** `tests/data/compound_scrutinee_match.ledger` checks `17 checked, 0 refused`: the exact
`(match Nat_succ(k) with | zero => absurd | succ(j) => Vec_vnil)` dependent-sort form, `Shift_arm`
using `j = k` in `IdVec`'s index, product `pair(k, Nat_succ(k))` in `PairKeep_arm`, sequence `[k]`,
nullary `Nat_zero`, indexed `Vec_vcons(a, xs)`, the enclosing-scope result `Box(k)`, and a non-dependent
nested compound match whose emitted Lean is `(match Datatype.Nat.succ k with | Datatype.Nat.zero
=> (1 : ℤ) | Datatype.Nat.succ Datatype.Nat.zero => (2 : ℤ) | Datatype.Nat.succ (Datatype.Nat.succ
«match.0») => (3 : ℤ) : ℤ)`. It is pinned by
`crates/cli/tests/data.rs::a_dependent_match_on_a_compound_scrutinee_refines_the_result_sort`,
emitted by
`crates/certify/tests/data.rs::a_compound_scrutinee_match_emits_lean_match_over_the_normalized_scrutinee`,
and builds under the pin in
`crates/certify/tests/data.rs::the_compound_scrutinee_match_builds_in_lean`.

**Refusals pinned.** `tests/refusals/dependent_match_scrutinee.ledger` now refuses with `the zero arm
of match on Nat is unreachable, and an unreachable arm writes absurd` (the old compound-scrutinee
fixture stays refused because its unreachable `zero` arm writes a non-absurd body at another sort).
`tests/refusals/dependent_match_nonconstructor_scrutinee.ledger` pins `match on NatId(k) refines the
result sort, and the scrutinee is no variable`; `tests/refusals/dependent_match_pattern.ledger`
keeps `the fsucc arm of match on Fin has sort Fin[Nat_succ(Fin_to_nat(xs))], and its pattern
Fin_fsucc(xs) does not determine the result sort: xs stands outside the pattern`;
`tests/refusals/dependent_match_compound_pattern.ledger` pins `the succ arm of match on Nat has sort
Box[j], and its pattern Nat_succ(Nat_succ(j)) does not determine the result sort: j stands outside
the pattern`; and `tests/refusals/absurd_outside_arm.ledger` is unchanged. All are pinned in
`crates/cli/tests/refusals.rs`.

**Counts.** No `std/` file changed and no law was added or weakened: the binary still reports `63
files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked`
(baseline after X2 `1bc86e59`), so `README.md`, `docs/` and `crates/cli/tests/tree.rs` counts are
unchanged. `certify: run` (the changed emitter's fixture Lean build and the `std/main.ledger`
release gate run under the pin).

## 4. A definition call as an index term in declared-sort constraints and field indices

Let an index term in a declared-sort constructor constraint and in a computed field index be any
well-sorted term at the target index sort, including a call to a defined function: normalize the
term by unfolding definitions before reading it as a constructor term (so a definition whose body
reduces to constructors, such as `def Flip(n : Nat) : Nat = Nat_succ(n)`, works in `data Even(n :
Nat) = ezero at n = Flip(k) | esucc(Even(k)) at n = Flip(k)` and `Box(A, Double(Nat_zero))`), and
carry the normalized index term through match refinement, `data_inj`/`data_disjoint`, fibre
`data_induction` and Lean emission. A definition call that still does not reduce to a constructor
term where an index constraint or apartness is required, a recursive definition call on a symbolic
variable, and a non-term/ill-sorted call stay refused with pinned messages. Fixture
`tests/data/definition_index_term.ledger` pinned in the CLI and certify tests with a Lean build.
If the symbolic recursive form is blocked, take the smaller sound form where normalization reaches
a constructor term and record the exact statement, obstruction and measurement in this file.

## X4 measured

**Measured at `079a0c59`.**

**Landed.** `kernel::schedule::IndexNormalizer` normalizes the index terms of every local and
imported `data` declaration before the index validation and the kernel's `materialize_data` read
them: a `Def` macro substitutes its value parameters into its term body, and a recursive
`Function` rewrites a constructor-headed matched argument through the arm its clause picks (with
nested pattern binders instantiated), recursing with a step budget so a symbolic call terminates.
The normalization runs after numeral normalization, so an ill-sorted definition call that unfolds
to an integer literal is still refused rather than read as a declared-sort numeral, and it
recursively normalizes field sorts (`SortName::Indexed` terms under every former). The normalized
constraints and field index terms are what `ordered.declarations` and the kernel's `Datatype`
registry carry into `data_inj`/`data_disjoint`, match refinement, fibre `data_induction` and Lean
emission. `check::import` normalizes imported `data` declarations with the imported definitions too.

**Fixture.** `tests/data/definition_index_term.ledger` checks `19 checked, 0 refused`: `Flip`
normalizing to `Nat_succ` in `Even`'s two constraints (fresh `k` at `ezero`, bound `k` at `esucc`),
`Even_esucc_inj`/`Even_apart`, `Even_count`, `Even_keep` match refinement, `Even_empty`'s impossible
arms, `Even_fibre` induction, `Double` normalizing `Double(Nat_zero)` to `Nat_zero` in `Wrap`,
`Flip(Nat_zero)` in `WrapFlip` and `Double(Nat_succ(Nat_zero))` in `WrapDouble`, and `Unwrap` at
`Box(A, Nat_zero)`. It is pinned by
`crates/cli/tests/data.rs::a_definition_call_index_term_checks_in_constraints_fields_and_laws`,
emitted by
`crates/certify/tests/data.rs::a_definition_index_term_emits_the_normalized_constraints_and_fields`,
and builds under the pin in
`crates/certify/tests/data.rs::the_definition_index_term_fixture_builds_in_lean`. The emitter also
binds a non-indexed sort's value parameters in its injectivity/apartness laws and ascribes the
constructor equality (`Box_box_injective {A : Type} {n : Nat}`) so the normalized `Box A Nat.zero`
field builds.

**Reduced / kept out.** The sound form is the one where normalization reaches a constructor term or
a local variable; a recursive definition call on a symbolic variable (`Double(k)`) cannot be
decided without reducing a variable's clause, so it stays as written and is refused with
`Bad's constraint `n = Double(k)` names Double, which is no constructor of the index sort Nat: a
declared-sort index compares constructors of its own sort`. A definition unfolding to a symbol call
(`Stay(k)` → `Raw(k)`) is refused with the same wording naming `Raw`; a wrong-arity call
(`Flip(k, k)`) stays as written and is refused naming `Flip`; a call at another sort in a constraint
(`BadN(Nat_zero)` → `3`) is refused with `Bad's constraint `n = 3` writes 3, which is no constructor
application at the index sort Nat: a declared-sort index compares constructors of its own sort`; and
at a computed field index (`Three(Nat_zero)` → `3`) with `bad's field writes Box(A, 3) and its term 3
has sort Int, and Box's term component 0 is Nat`. The residual symbolic form is a documented
refusal, not a weakened statement.

**Refusals pinned.** `tests/refusals/data_definition_index_symbol.ledger`,
`data_definition_index_symbolic.ledger`, `data_definition_index_arity.ledger`,
`data_definition_index_ill_sorted.ledger` and `data_definition_index_constraint_sort.ledger` are
pinned in `crates/cli/tests/refusals.rs` both by their exact messages and as data refusals naming
`Bad`.

**Counts.** No `std/` file changed and no law was added or weakened: after the change the binary
reports `63 files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0
unbacked` (baseline after X3 `4dffcd4a`), so `README.md`, `docs/` and `crates/cli/tests/tree.rs`
counts are unchanged. `certify: run` (the changed emitter's fixture Lean build runs under the pin).

## 5. The boundary and the record

Unchanged and still refused with their fixtures: a function sort, lambdas, `funext`, a term-family
parameter (`f/1`), quantification over a function or a relation; a sort/type index written at a
literal compound sort (`Seq Int`, `Set Int`, `Int * Rat`); coinduction; a `Set` field of a recursive
sort; a propositional index equality between sorts; a general termination prover; a decision beyond
the five primitives. The W4 reduced affine parity-absurd emission boundary is recorded and kept as
the kernel-side affine form; nothing in this plan weakens a `std/` statement. `ledger rules` stays
**38**, `ledger primitives` **5**, no `axiom`, no `source: lean:`/`from: lean:`, no name-keyed
branch. `docs/plan/expressiveness-next19.md` records each item's landed / reduced / kept outcome with
its exact statement, refusal message and measured effect: counts before (at `2e6859a2`: 63 files,
1404 declarations, 1168 proved, 38 rules, 5 primitives, 0 unbacked) and after with the arithmetic,
the fixtures and refusals, and the library map in `docs/shape.md`. Every count in `README.md`,
`docs/` and `crates/cli/tests/tree.rs` equals the binary. The full certify profile
(`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`)
is run to completion at the tip and recorded.

## Order and acceptance

**X1** fresh index variables in every component of a multi-index family → **X2** a declared data
index sort at concrete sort arguments → **X3** a dependent match on a constructor-headed compound
scrutinee → **X4** a definition call as an index term in declared-sort constraints and field indices
→ **X5** the boundary, record and release gate. X1 builds on the W4 affine fresh form and the
declared-sort fresh form; X2 builds on W1 concrete sort arguments; X3 is independent; X4 builds on
the existing index normalization.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, the emitted Lean
builds under the pin, existing statements are unchanged, and any law that resists is recorded with
its exact statement and obstruction rather than weakened. `ledger rules` stays **38** and
`primitives` **5** unless a fact becomes a definition, which is recorded with its arithmetic.

## Final tally

**Measured at `02a31e09` (the X4 tree plus this record).** `ledger rules` prints **38**
rules — the same 38 before and after: no rule was added or retired in X1–X4; `ledger primitives`
prints **5** (`arith`, `rat_arith`, `ring`, `nlinarith`, `well_ordering`). `ledger check
std/main.ledger` checks **1404 declarations, 0 refused** across its **63 files**, `ledger report
std/main.ledger` ends `tree: 1168 proved, 0 attributed`, and `ledger check --audit std/main.ledger`
exits 0 with **0 `unbacked`** lines; no `axiom`, no `source: lean:`/`from: lean:`, and no `opaque`
in `std/`.

Stage measurements: **X1 at `7ed5a912`** measured 63 files, 1404 declarations / 0 refused, 1168
proved / 0 attributed; **X2 at `1bc86e59`** measured the same 63 files, 1404 / 0, 1168 / 0; **X3 at
`4dffcd4a`** measured the same 63 files, 1404 / 0, 1168 / 0; **X4 at `079a0c59`** measured the same
63 files, 1404 / 0, 1168 / 0. Baseline at **`2e6859a2`**: 63 files, 1404 declarations, 1168 proved,
38 rules, 5 primitives, 0 unbacked. Arithmetic: files **63 → 63** (no `std/` file changed or added
in X1–X4); declarations **1404 → 1404** and proved **1168 → 1168** (the four items add kernel/emitter
forms, fixtures and refusals, not library declarations). Every stage kept `ledger rules` **38**,
`primitives` **5**, 0 refused, 0 attributed and 0 unbacked.

**X5 — the boundary.** All boundary fixtures still exit 1 with their pinned messages:
`boundary_term_family` (`f is not a set`), `boundary_quantified_relation` (`R is a Int, not a
statement`), `boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext`
(`funext is not a lemma`), `data_field_set`, `data_field_non_container`, `data_index_sort`,
`data_index_sort_sequence`, `data_index_set`, `data_index_product`, `data_indexed_family`,
`data_index_sort_parameters` and the inline `the_first_order_boundary_has_no_surface_form` test
(parser exit 2, `a declaration was expected`); coinduction and a propositional index equality
between sorts have no surface form, and no decision beyond the five primitives was added. Every
X1–X4 refusal fixture (including X4's symbolic recursive `Double(k)` boundary and X3's unreachable
non-`absurd` arm boundary) still exits 1 with its pinned message. Nothing became writable, no
`std/` statement was weakened, and `docs/shape.md` carries the library map and the X1–X4 forms and
refusal rows. Every count in `README.md`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` equals the binary.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at the tree of
`02a31e09`: **89 tests run, 89 passed, 619 skipped** (wall 3248 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`, the X1–X4 ignored Lean build tests
(`the_multi_index_fresh_family_builds_in_lean`, `the_applied_index_sort_family_builds_in_lean`,
`the_compound_scrutinee_match_builds_in_lean`, `the_definition_index_term_fixture_builds_in_lean`),
and the cross-module tree test. Alongside it at the tip: `cargo fmt --all` 0, `cargo clippy
--workspace --all-targets -- -D warnings` 0, `cargo nextest run --test-threads 50` 619 passed (179 s),
`ledger rules` 38, `ledger primitives` 5, `ledger check std/main.ledger` 1404 checked / 0 refused
across 63 files, `ledger report` 1168 proved / 0 attributed, `ledger check --audit` 0 unbacked, `ax
comments .` 0, `ax gate` 0, and `ledger certify std/main.ledger` exit 0.
