# What is left of first-order expressiveness, after the product, nested patterns, multi-parameter containers and carrier parameters

> Historical tally: the counts in this file are those at the end of next18 (1404 declarations,
> 1168 proved, 38 rules), superseded by `docs/plan/expressiveness-next19.md` §Final tally (1404
> declarations, 1168 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed the product sort's `pair` elimination (Z1),
nested constructor patterns (Z2), nested fields under a multi-parameter declared container (Z3),
and a value parameter or index at a declaration's carrier sort with the carrier equality library
(Z4), recording **63 files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5
primitives, 0 unbacked** at `4450fc47`. Probing the tip binary for this plan found four remaining
first-order shapes, each measured:

- **a declared sort at a concrete sort argument loses its arguments in matching and induction** —
  with `data List2(A) = nil | cons(A, List2(A))`, `def Head(xs : List2(Int)) : Int = match xs with
  | nil => 0 | cons(a, rest) => a` refuses `cons's arm is a A, and Head's result is Int`;
  `data Pair2(A, B) = mk(A, B)` with `def Fst(p : Pair2(Int, Rat)) : Int = match p with | mk(a, b)
  => a` refuses `mk's arm is a A, and Fst's result is Int`; `data Tree(A) = leaf(A) |
  node(Tree(A), A, Tree(A))` with `def Pay(t : Tree(Int)) : Int = match t with | leaf(a) => a |
  node(l, x, r) => x` refuses `leaf's arm is a A, and Pay's result is Int`; and
  `data Vec(A, n : Nat)` with `def Head(v : Vec(Int, Nat_succ(n))) : Int = match v with | vnil =>
  0 | vcons(x, xs) => x` refuses `the vcons arm of match on Vec has sort A, and Head's result is
  Int: the constructor's index constraint is Nat_succ(k), so the arm does not refine the fibre
  index`. `data_induction` over `all xs in List2(Int): xs = xs` likewise refuses `List2 is applied
  to Int, and List2's parameter A is written for the declaration's own`. Constructor terms at the
  concrete sort already check (`def Single : List2(Int) = List2_cons(1, List2_nil)` checks), so the
  argument substitution is missing from field and arm sorts and elimination, not from construction;
- **a field of another declared parameterized sort at concrete arguments is refused as a malformed
  nested container** — `data List2(A) = nil | cons(A, List2(A))` with `data Wrap = wrap(List2(Int))`
  refuses `wrap's field writes List2(Int) and List2 has no parameter carrying the declared sort, and
  a nested field is one parameter position of a declared container carrying it at the declaration's
  own parameters`, and `data Pair2(A, B) = mk(A, B)` with `data Wrap = w(Pair2(Int, Rat))` refuses
  the same way; the field does not mention `Wrap` at all, so it is an ordinary non-recursive field,
  while `data Nest(A, B) = nest(List2(B))` and `data Wrap(A) = wrap(List2(A))` check;
- **a value parameter is limited to `Int`, a declared data sort at the family's own parameters, or
  the declaration's own carrier parameter** — `data Box(x : Rat) = box` refuses `Box's value
  parameter x is written at Rat, and a value parameter is an Int or a declared data sort applied to
  the family's own parameters`; the same refusal appears at `Set Int`, `Seq Int` and `Int * Int`, and
  at a second carrier `B` (`Box's value parameter x is written at B, and a value parameter is an
  Int, a declared data sort applied to the family's own parameters, or the declaration's own
  carrier parameter`);
- **a constructor cannot introduce a fresh index variable at an `Int` index** — `data Step(n : Int)
  = here at n = k * 2 | next(Step(k)) at n = k + 1` refuses `here's constraint n = k * 2 mentions k,
  which no field's index binds, so it does not determine the constructor's result index`, and
  `data Window(n : Int) = win at n = k + k` refuses the same way: the fresh-variable form exists
  for a declared-sort index (`Fin`), and `Int` arithmetic still requires every variable to be bound
  by a field;
- **a nested field under a container with several recursive positions, or with another declared
  sort as a fixed argument, is refused** — `data Two(A, B) = two(A, B)` with `data List2(A) = nil |
  cons(A, List2(A))` and `data Tree(A) = leaf | node(Two(Tree(A), Tree(A)))` refuses `node's field
  writes Two(Tree(A), Tree(A)) and Two has 2 parameter(s) carrying the declared sort, and a nested
  field is one parameter position of a declared container carrying it`; with `data Tree2(A) = leaf |
  node(Two(Tree2(A), List2(A)))` it refuses `node's field writes Two(Tree2(A), List2(A)) and List2
  has no parameter carrying the declared sort, and a nested field is one parameter position of a
  declared container carrying it at the declaration's own parameters`.

Already working at the baseline (so not gaps): container composition `data Tree(A) = leaf |
node(Bag(Two(Tree(A), A)))`, `Seq(Bag(Tree(A)))` and `Seq(Two(Tree(A), A))`; constructor terms at a
concrete sort (`List2_cons(1, List2_nil)` at `List2(Int)`); `data Nest(A, B) = nest(List2(B))` and
`data Wrap(A) = wrap(List2(A))`; nested patterns on a product (`pair(a, pair(b, c))`); a value
parameter at `Int` or the declaration's own carrier; and the Z4 carrier equality and `Fresh` family.

## 1. A declared sort at a concrete sort argument

Carry a declared sort's sort arguments through the kernel sort and substitute them wherever a
declared sort's fields, constructors or principle are read: a scrutinee or parameter at
`List2(Int)` has fields at `Int`, a match arm's field binders are at the instantiated sorts, a
nested pattern's clause field sorts are instantiated, and `data_induction`'s constructor fields and
container hypotheses are at the instantiation. Then `Head` over `List2(Int)`, `Fst` over
`Pair2(Int, Rat)`, `Pay` over `Tree(Int)`, `Head` over `Vec(Int, Nat_succ(n))`, nested patterns on
`List2(Int)` and `data_induction` over `List2(Int)` check, and the emitted Lean builds under the pin
(Lean's `Datatype.List2 α` and `Datatype.Vec α (n)` are already instantiated). A citation or a
definition at a concrete argument carries the same substitution where its fields are read.

A field of another declared parameterized sort at concrete sort arguments is an ordinary
non-recursive field when it does not carry the declaring sort: `data Wrap = wrap(List2(Int))` and
`data Wrap2 = w(Pair2(Int, Rat))` check, while a field that really carries the declaring sort under
a declared container remains the Z3 nested form. The existing non-container recursion refusal
(`data_field_non_container`, `Pair(Bad(A))`) and the wrong-argument-arity refusal stay pinned.
Fixture `tests/data/concrete_sort_argument.ledger` with `List2(Int)` head/length, `Pair2(Int, Rat)`
projection, `Tree(Int)` payload, `Vec(Int, n)` head, a nested pattern over `List2(Int)`, concrete
`data_induction` and an ordinary applied-sort field; pinned in the CLI and certify tests with a
Lean build, with the remaining applied-sort refusals pinned.

## 2. A value parameter at any first-order sort

Let a value parameter be written at any first-order sort: a number sort (`Rat`, `Real`, `Complex`),
`Any`, any carrier (the declaration's own or another), `Set T`, `Seq T`, `T * U`, and a declared
data sort applied to sort arguments (own parameters or concrete ones, as item 1 carries them); the
value parameter is fixed per sort instance and takes no constructor constraint, apartness or index
refinement. `data Box(x : Rat) = box`, `Box(x : Set Int)`, `Box(x : Seq Int)`,
`Box(x : Int * Int)` and `data Tag(A, x : B) = tag` with readers and `data_induction` check; the
emitted Lean `inductive Box (x : Rat)` and the polymorphic forms build under the pin. The index
boundary stays: an index written at a literal compound sort or a second carrier is still refused
with its existing messages (`data_index_sort`, `data_index_carrier`, `data_index_set`), and a sort
expression naming no sort is refused. Convert the old value-parameter refusal fixtures
(`data_value_parameter_compound`, `data_value_parameter_set`, `data_value_parameter_carrier`) to
accepted statements; keep the existing value-parameter/definition-sort refusals pinned. Fixture
`tests/data/value_parameter_sorts.ledger` pinned in the CLI and certify tests with a Lean build.

## 3. A container nested field at several recursive or fixed declared-sort positions

Generalize the Z3 nested-field form from exactly one parameter position carrying the declared sort
and only declaration parameters/built-in sorts elsewhere to any nonempty set of parameter positions
carrying the declared sort at the declaration's own parameters, with every other position carrying
any first-order sort (a declaration parameter, a built-in sort, or another declared sort applied to
its arguments as item 1 reads them). Then `data Two(A, B) = two(A, B)` with `data Tree(A) = leaf |
node(Two(Tree(A), Tree(A)))` and with `data Tree2(A) = leaf | node(Two(Tree2(A), List2(A)))` check:
the container's induction assumes the motive at each recursive position and no recursive
assumption at a fixed non-recursive declared-sort field, `data_inj`/`data_disjoint`, structural
recursion through a nested pattern on both positions and the emitted Lean nested inductive with
multiple occurrences build under the pin. The container with no recursive position keeps its
refusal (`data_container_without_occurrence`); a malformed or unknown fixed argument stays refused
with a pinned message. Convert `data_container_double_occurrence` to an accepted fixture; keep the
`Seq` and one-parameter container fixtures unchanged. Fixture
`tests/data/container_multi_occurrence.ledger` pinned in the CLI and certify tests with a Lean
build.

## 4. A constructor-introduced fresh index variable at an `Int` index

Let a constructor's `Int` index constraint name a fresh variable that no field's index binds, as
the declared-sort fresh-variable form (`Fin`) already does at a declared sort: the constructor
introduces it at `Int`, an application allocates a fresh term metavariable per introduced variable
and unifies it with the expected index, and `data_inj`, `data_disjoint`, match refinement and fibre
`data_induction` read the arithmetic constraint. `data Step(n : Int) = here at n = k * 2 |
next(Step(k)) at n = k + 1` and `data Window(n : Int) = win at n = k + k` check at their symbolic
`k` indices, and the emitted Lean `inductive Step : ℤ → Type` / `inductive Window : ℤ → Type` with
the fresh implicit index arguments builds under the pin. The form is affine where the kernel can
solve the index equation without adding a decision procedure beyond the five primitives; a
constraint that cannot be solved or a variable used outside the index arithmetic stays refused with
a pinned message. Fixture `tests/data/int_fresh_index.ledger` pinned in the CLI and certify tests
with a Lean build, with the remaining `Int`-constraint refusals pinned.

## 5. The boundary and the record

Unchanged and still refused with their fixtures: a function sort, lambdas, `funext`, a term-family
parameter (`f/1`), quantification over a function or a relation; a sort/type index written at a
literal compound sort; coinduction; a `Set` field of a recursive sort; a propositional index
equality between sorts; a general termination prover; a decision beyond the five primitives. `ledger
rules` stays **38**, `ledger primitives` **5**, no `axiom`, no `source: lean:`/`from: lean:`, no
name-keyed branch; existing `std/` statements are unchanged and none is weakened.
`docs/plan/expressiveness-next18.md` records each item's landed / reduced / kept outcome with its
exact statement, refusal message and measured effect: counts before (at `4450fc47`: 63 files, 1404
declarations, 1168 proved, 38 rules, 5 primitives, 0 unbacked) and after with the arithmetic, the
fixtures and refusals, and the library map in `docs/shape.md`. Every count in `README.md`, `docs/`
and `crates/cli/tests/tree.rs` equals the binary. The full certify profile
(`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`)
is run to completion at the tip and recorded.

## Order and acceptance

**W1** a declared sort's concrete sort arguments (and ordinary applied-sort fields) → **W2** a
value parameter at any first-order sort → **W3** a container nested field at several recursive or
fixed declared-sort positions → **W4** a constructor-introduced fresh index variable at an `Int`
index → **W5** the boundary, record and release gate. W1 supports W2's declared-sort value
parameter arguments and W3's fixed declared-sort arguments; W2/W3/W4 are otherwise independent.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, the emitted Lean
builds under the pin, existing statements are unchanged, and any law that resists is recorded with
its exact statement and obstruction rather than weakened. `ledger rules` stays **38** and
`primitives` **5** unless a fact becomes a definition, which is recorded with its arithmetic.

## W1 measured

**Measured at `4277c585`.**

**Landed.** A declared sort now carries its sort arguments through the kernel `Sort` (an applied
non-indexed sort as `Sort::Applied(name, args)`, an indexed family as
`Sort::Indexed(name, args, terms)`), and every read of a declaration's fields, match-arm binders,
nested-pattern clause field sorts, elimination and induction instantiates those arguments. A field
of another declared parameterized sort at concrete sort arguments that does not carry the declaring
sort is an ordinary non-recursive field; a genuine non-container recursion, a container with no
recursive position, and wrong-argument arity keep their refusals.

`tests/data/concrete_sort_argument.ledger` checks 20 declarations with 0 refused and pins:

- `List2(Int)` head, length and nested patterns, with concrete `data_induction` over `List2(Int)`;
- `Pair2(Int, Rat)` projection, `Tree(Int)` payload and `Vec(Int, Nat_succ(n))` head;
- ordinary applied-sort fields `Wrap = wrap(List2(Int))` and `Wrap2 = w(Pair2(Int, Rat))`, with
  definitions projecting through them.

The fixture emits instantiated Lean types (`def Head (xs : Datatype.List2 ℤ) : ℤ`,
`def Fst (p : Datatype.Pair2 ℤ ℚ)`, `def Pay (t : Datatype.Tree ℤ)`,
`def HeadV {n : Datatype.Nat} (v : Datatype.Vec ℤ (Datatype.Nat.succ n))`,
`inductive Wrap`, `inductive Wrap2`) and builds under the pin.

**Refusals pinned.** `tests/refusals/data_applied_field_arity.ledger`:

```text
wrap's field writes Tree(Int, Rat) and Tree takes 1 parameter(s), which this field supplies 2
```

The existing applied-sort and non-container refusals (`data_field_non_container`,
`data_field_arguments`, `data_field_parameters`, `data_parameter_arguments`,
`data_container_without_occurrence`, `data_container_double_occurrence`,
`data_container_fixed_argument`, `set_constant_parameter`, `set_constant_arity`) stay pinned and
unchanged.

**Measured.** No `std/` change and no emitted library change: still **63 files, 1404 declarations /
0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked**; `ledger check
std/main.ledger`, `ledger check --audit std/main.ledger` and `ledger report std/main.ledger` all
exit 0. The CLI and certify fixtures pin the emission, and the ignored Lean build test of
`concrete_sort_argument.ledger` builds under the pin.

## W2 measured

**Measured at `7fdf22e9`.**

**Landed.** A value parameter may be written at any first-order sort: `Rat`, `Real`, `Complex`,
`Any`, any declared carrier (the declaration's own or a second `carrier B`), `Set T`, `Seq T`,
`T * U`, and a declared data sort applied to sort arguments (own parameters or concrete ones, as W1
carries them). Its sort expression must still name declared sorts and apply a declared sort at its
arity, and a sort naming no sort is refused. Index sorts keep their boundary exactly: `Int`, a
declared data sort at the family's own parameters, or the declaration's own carrier parameter.

`tests/data/value_parameter_sorts.ledger` checks 30 declarations with 0 refused: `Box(x : Rat)`,
`BoxSet(x : Set Int)`, `BoxSeq(x : Seq Int)`, `BoxProd(x : Int * Rat)`, `Tag(A, x : B)` at the
second carrier `B`, `BoxPair(x : Pair2(Int, Rat))` and `BoxOwn(A, x : Pair2(A, A))`, each with its
reader and `data_induction` principle. It emits `inductive Box (x : ℚ) where`, `inductive BoxSet (x
: _root_.Set ℤ)`, `inductive BoxSeq (x : _root_.List ℤ)`, `inductive BoxProd (x : ℤ × ℚ)`,
`inductive Tag (A : Type) (x : B)`, `inductive BoxPair (x : Pair2 ℤ ℚ)` and `inductive BoxOwn (A :
Type) (x : Pair2 A A)`, with their laws, readers and principles (`theorem Tag_principle {A : Type}
{x : B}`), and builds under the pin. Pinned in `crates/cli/tests/data.rs` and
`crates/certify/tests/data.rs` (emission and ignored Lean build).

The old refusal fixtures `data_value_parameter_compound`, `data_value_parameter_set` and
`data_value_parameter_carrier` are removed (refusal fixture count 222 → 219) with their entries in
`crates/cli/tests/refusals.rs`. The index refusals keep their exact messages:

```text
Bad's index n is written at Seq Int, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope
Bad's index n is written at Seq A, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope
Bad's index n is written at Set Int, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope
Bad's index n is written at B, and an indexed family's index is an Int, a declared data sort applied to the family's own parameters, or the declaration's own carrier parameter: a sort index (a family indexed by types) stays out of scope
```

`data_field_sort` stays refused (`step's field writes D(B) and the declared sort is D(A), so a
parameter varies between the declaration and its recursive field`), and the value-parameter and
definition-sort refusals stay pinned (`data_value_parameter_sort`:
`definition Use argument 1 has sort Box[3], and its signature says Box[4]`;
`set_constant_value_parameter`: `Tag's value parameter 0 `Nat_zero` is Nat, and a value parameter
is Int`). A value parameter sort naming no sort is still refused (`... is written at <sort> and no
sort is declared by <name>: a value parameter writes a sort`).

**Measured.** No `std/` change and no emitted library change: still **63 files, 1404 declarations /
0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked**; `ledger check
std/main.ledger`, `ledger check --audit std/main.ledger`, `ledger report std/main.ledger`, `ledger
rules` and `ledger primitives` all exit 0. `cargo nextest run --test-threads 50`: 607 passed, 83
skipped; `cargo clippy --workspace --all-targets -- -D warnings`, `ax comments .` (0 over budget) and
`ax gate` (0 findings, 0 unmeasurable) exit 0. **Certify: run** — the ignored Lean build of
`value_parameter_sorts.ledger` passes under the pin.

## W3 measured

**Measured at `c53cb895`.**

**Landed.** A field under a declared container may carry the declared sort at any nonempty set of
the container's parameter positions at the declaration's own parameters; every other position is a
first-order sort — a declaration parameter, a built-in sort, or another declared sort applied to its
arguments (including a nullary declared sort). `Recursion` now carries a tree of container steps and
position children, so the occurrence walk, match-arm and nested-pattern binder sorts, structural
recursion, `data_inj`/`data_disjoint`, `data_induction` entries at every recursive position, and the
emitted Lean nested inductive and auxiliary motives all read the same tree. A container with no
recursive position still refuses; malformed or unknown fixed arguments and a fixed sort applied at
the wrong arity still refuse. The emitter's bare container set constant resolves at its own set
position when a container has more than one instantiation in the file, so `Tree` and `Tree2` emit
their respective `Two (Tree A) (Tree A)` and `Two (Tree2 A) (List2 A)` binders under the pin.

`tests/data/container_multi_occurrence.ledger` checks **17 declarations, 0 refused**: `data
Two(A, B) = two(A, B)`, `data List2(A) = nil | cons(A, List2(A))`, `data Tree(A) = leaf |
node(Two(Tree(A), Tree(A)))` and `data Tree2(A) = leaf | node(Two(Tree2(A), List2(A)))`; their
`data_inj`/`data_disjoint` lemmas (`Tree_node_inj`, `Tree_leaf_apart`, `Tree2_node_inj`,
`Tree2_leaf_apart`); `Tree_refl` and `Tree2_refl` by `data_induction` with the container hypothesis
assuming the motive at both recursive positions (no recursive assumption at the fixed `List2(A)`
field); and structural definitions `Count` (calls both `Tree` positions) and `Count2` (calls the
recursive position and reads the fixed `List2(A)` field through `Len`) with their equations. It is
pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` with emission assertions and
an ignored Lean build (`the_multi_occurrence_container_fixture_builds_in_lean`, passing under the
pin).

The refusal fixture `tests/refusals/data_container_double_occurrence.ledger` and its entry in
`crates/cli/tests/refusals.rs` are removed. `tests/refusals/data_container_without_occurrence.ledger`
keeps its pinned message:

```text
node's field writes Two(A, Int) and Two has no parameter carrying the declared sort, and a nested
field is one parameter position of a declared container carrying it at the declaration's own
parameters
```

`tests/refusals/data_container_fixed_argument.ledger` now pins an unknown fixed sort:

```text
node's field writes Two(Tree(A), Flag) and Flag is no parameter of the declaration and no built-in
sort, so a container's other parameter carries a declaration parameter, a built-in sort, or a
declared sort applied to its arguments
```

A fixed declared sort applied at the wrong arity refuses as:

```text
node's field writes Two(Tree2(A), List2(A, A)) and List2(A, A) supplies 2 argument(s) to List2, and
List2 takes 1 parameter(s)
```

The existing `data_field_parameters`/`data_applied_field_arity` wrong-arity refusals and the `Seq`
and one-parameter container fixtures (`nested_rose`, `nested_bag`, `nested_multi_container`) are
unchanged.

**Measured.** No `std/` change and no emitted library change: **63 files, 1404 declarations / 0
refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked**; `ledger check
std/main.ledger`, `ledger check --audit std/main.ledger`, `ledger report std/main.ledger`, `ledger
rules` and `ledger primitives` all exit 0. `cargo nextest run --test-threads 50`: 609 passed, 84
skipped; `cargo clippy --workspace --all-targets -- -D warnings`, `ax comments .` (0 over budget) and
`ax gate` (0 findings, 0 unmeasurable) exit 0. **Certify: run** — the ignored Lean build of
`container_multi_occurrence.ledger` passes under the pin.

## W4 measured

**Measured at `9a2c1f7b`.**

**Landed (affine `Int` fresh index).** A constructor whose `Int` index constraint names a variable
that no field's index binds introduces it at `Int` when the constraint is affine over `Int`
variables and numerals. `data Step(n : Int) = here at n = k * 2 | next(Step(k)) at n = k + 1` and
`data Window(n : Int) = win at n = k + k` check, with `here : Step(k * 2)`, `next : Step(k) →
Step(k + 1)` and `win : Window(k + k)` at their fresh implicit index variables. The declaration check
reads the constraint as an affine form (`ast::decl::int_index_affine`), the kernel constructor
application allocates a fresh term metavariable per introduced variable, and `Sorts::unify_term`
solves one term metavariable over the integers (`k * 2 = 6` binds `k = 3`, `k * 2 = j * 2` binds
`k = j`); `index_equal` also compares affine forms up to ring equality, so `k * 2` and `k + k` are one
index. `data_inj`, `data_disjoint`, match refinement, fibre `data_induction` (binding the fresh
variable over `Int` in each step) and a structural definition all read the declaration as before.
The emitter writes the fresh implicit constructor arguments explicitly when the solved term is closed
or in a local Lean scope (`Datatype.Step.here (k := 3) : Step 6`), and its apartness proof solves a
shared-variable `Int` index equation with `omega` before closing the heterogeneous equality.

`tests/data/int_fresh_index.ledger` checks **18 declarations, 0 refused**: `Step` and `Window`;
applications `Step_here_at(k) : Step(k * 2)`, `Step_here_six : Step(6)`, `Window_win_at(k) :
Window(k + k)`, `Window_win_double(k) : Window(k * 2)` and `Step_next_at`; concrete and symbolic
application lemmas `Step_here_six_at`, `Step_double_here_at`, `Window_double_win_at` and
`Window_six`; `Step_next_inj` by `data_inj`; `Step_apart` by `data_disjoint`; match refinement
`Step_keep` and `Window_keep`; structural `Step_code` with `Step_code_next`; and fibre induction
`Step_fibre`. It is pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` with
emission assertions (`inductive Step : ℤ → Type`, `inductive Window : ℤ → Type`, fresh `{k : ℤ}`
binders, `Step_here_injective`/`Step_next_injective`/`Step_here_next_apart`/`Step_cases`/
`Step_principle`, `Window_win_injective`/`Window_cases`/`Window_principle`, explicit `(k := 3)` and
`(k := k)`) and an ignored Lean build (`the_int_fresh_index_builds_in_lean`, passing under the pin).

**Refusals pinned.** The old `tests/refusals/data_index_undetermined.ledger` constraint
`at n = k + 1` is now a legal affine fresh constraint, so the fixture pins a fresh variable whose
coefficient cancels (`data Bad(A, n : Int) = c(A) at n = k - k`), keeping the exact message:

```text
c's constraint `n = k - k` mentions k, which no field's index binds, so it does not determine the
constructor's result index
```

A non-affine fresh constraint (`tests/refusals/data_index_fresh_non_affine.ledger`, `k * k`) and a
variable used outside the index arithmetic (`tests/refusals/data_index_fresh_outside.ledger`,
`Box_box(k)`) are pinned in `crates/cli/tests/refusals.rs`:

```text
c's constraint `n = k * k` is not affine, and an Int index constraint is affine over Int variables
and numerals
c's constraint `n = Box_box(k)` writes Box_box(k), and an Int index constraint is integer
arithmetic over Int variables and numerals
```

`data_index_fresh_sort` and `data_index_fresh_inconsistent` at declared-sort indices stay pinned and
unchanged, as do the other index-sort, recursive-index and arithmetic refusals.

**Reduced / boundary.** Match refinement and fibre induction are landed for the affine form, but an
`absurd` arm whose `Int` affine constraint has no integer solution (`2k = 1` at `Step(1)`) is accepted
by the kernel (`kernel::sort::affine_conflict`, the gcd divisibility test) and skipped by the
emitter; Lean cannot prove that parity-impossible coverage obligation by its own unification
(`Dependent elimination failed: Failed to solve equation ...`), so such a file is not in the Lean
fixture and that `absurd` form is kernel-side only. A constructor application whose expected index is
not solvable by the affine integer equation (for example `here` at an odd `Step(1)`, or `win` at a
symbolic `Window(k)` whose doubled form does not syntactically unify in Lean) stays refused at sort
unification or Lean elaboration; the fixture uses the symbolic doubled index Lean accepts.

**Measured.** No `std/` change and no emitted library change: still **63 files, 1404 declarations /
0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked**; `ledger check
std/main.ledger`, `ledger check --audit std/main.ledger`, `ledger report std/main.ledger`, `ledger
rules` and `ledger primitives` all exit 0. `cargo nextest run --test-threads 50`: 611 passed, 85
skipped; `cargo clippy --workspace --all-targets -- -D warnings`, `ax comments .` (0 over budget) and
`ax gate` (0 findings, 0 unmeasurable) exit 0. **Certify: run** — `the_int_fresh_index_builds_in_lean`
passes under the pin.

## Final tally

**Measured at `5bbad890` (the W4 tree plus this record).** `ledger rules` prints
**38** rules — the same 38 before and after: no rule was added or retired in W1–W4; `ledger
primitives` prints **5** (`arith`, `rat_arith`, `ring`, `nlinarith`, `well_ordering`). `ledger check
std/main.ledger` checks **1404 declarations, 0 refused** across its **63 files**, `ledger report
std/main.ledger` ends `tree: 1168 proved, 0 attributed`, and `ledger check --audit
std/main.ledger` exits 0 with **0 `unbacked`** lines; no `axiom`, no `source: lean:`/`from: lean:`,
and no `opaque` in `std/`.

Stage measurements: **W1 at `4277c585`** measured 63 files, 1404 declarations / 0 refused, 1168
proved / 0 attributed; **W2 at `7fdf22e9`** measured the same 63 files, 1404 / 0, 1168 / 0;
**W3 at `c53cb895`** measured the same 63 files, 1404 / 0, 1168 / 0; **W4 at `9a2c1f7b`** measured
the same 63 files, 1404 / 0, 1168 / 0. Baseline at **`4450fc47`**: 63 files, 1404 declarations,
1168 proved, 38 rules, 5 primitives, 0 unbacked. Arithmetic: files **63 → 63** (no `std/` file
changed or added in W1–W4); declarations **1404 → 1404** and proved **1168 → 1168** (the four
items add kernel/emitter forms, fixtures and refusals, not library declarations). Every stage kept
`ledger rules` **38**, `primitives` **5**, 0 refused, 0 attributed and 0 unbacked.

**W5 — the boundary.** All boundary fixtures still exit 1 with their pinned messages:
`boundary_term_family` (`f is not a set`), `boundary_quantified_relation` (`R is a Int, not a
statement`), `boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext`
(`funext is not a lemma`), `data_field_set`, `data_field_non_container`, `data_index_sort`,
`data_index_sort_sequence`, `data_index_set`, `data_indexed_family`, `data_index_sort_parameters`
and the inline `the_first_order_boundary_has_no_surface_form` test (parser exit 2, `a declaration
was expected`); coinduction and a propositional index equality between sorts have no surface form,
and no decision beyond the five primitives was added. Every W1–W4 refusal fixture also still exits
1 with its pinned message. Nothing became writable, no `std/` statement was weakened, and
`docs/shape.md` carries the library map and the W1–W4 forms and refusal rows. Every count in
`README.md`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` equals the binary.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at the tree of
`5bbad890`: **85 tests run, 85 passed, 611 skipped** (wall 3926 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`, the W1–W4 ignored Lean build tests
(`the_concrete_sort_argument_fixture_builds_in_lean`, `the_value_parameter_sorts_family_builds_in_lean`,
`the_multi_occurrence_container_fixture_builds_in_lean`, `the_int_fresh_index_builds_in_lean`), and
the cross-module tree test. Alongside it at the tip: `cargo fmt --all` 0, `cargo clippy
--workspace --all-targets -- -D warnings` 0, `cargo nextest run --test-threads 50` 611 passed (185 s),
`ledger rules` 38, `ledger primitives` 5, `ledger check std/main.ledger` 1404 checked / 0 refused
across 63 files, `ledger report` 1168 proved / 0 attributed, `ledger check --audit` 0 unbacked, `ax
comments .` 0, `ax gate` 0, and `ledger certify std/main.ledger` exit 0.
