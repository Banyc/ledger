# Closing the remaining first-order forms

This plan closes or pins the first-order items left after the closure train:

- `declared-container data_induction`
- W4 affine-parity `absurd` Lean emission
- X4 symbolic recursive definition index terms
- compound sort indices
- `Set` fields of recursive sorts
- non-container nested fields
- propositional index equality between sorts
- parameter-heterogeneous `relation_induction`

Higher-order forms remain out of scope: function sorts, lambdas, `funext`, quantification over
functions or relations as objects, coinduction, general termination provers, hidden defaults, and
decisions beyond the five primitives.

## Landed and pinned records

### Declared-container `data_induction` (landed, `d680e49c`)

`crates/kernel/src/rules/data.rs` renames index terms inside the declared-container entries formula
so the kernel hypothesis uses the same fresh index variables as the fibre given. The emitter's
declared-container principle now emits the least-set container premise (a `∀ S ∈ 𝒫 Set.univ` closure
over the container's own helper constructors) instead of a filter equality, and discharges the helper
recursive cases with the target predicate and recursive helper hypothesis. `translate.rs` maps opaque
container sorts and container constructor terms at declared-helper occurrences to the helper family.
`tests/data/indexed_container_general.ledger` now includes `ZeroBag` and `TreeBag_zero` using
`data_induction` over the declared-container field; it checks `18 checked, 0 refused`, certifies, and
builds under the pin.

### W4 affine-parity `absurd` emission (landed, `6a6bf8b9`)

A top-level match definition and a match term on `Step(1)` at the parity-impossible `here`
constraint `1 = k * 2` now emit a generalized index match

```lean
let «match.aux» («match.idx» : ℤ) (s' : Step «match.idx») : «match.idx» = (1) → Int :=
  match s' with
  | Step.here => fun h => False.elim (by omega)
  | Step.next xs => fun _ => ...
«match.aux» (1) s rfl
```

so the impossible arm is discharged by `omega` instead of depending on Lean's dependent-match
unification over parity. `tests/data/affine_parity_absurd.ledger` checks `3 checked, 0 refused`,
certifies, and builds under the pin.

### X4 symbolic recursive definition index terms (pinned boundary)

`tests/refusals/data_definition_index_symbolic.ledger` stays refused with the exact message:

```text
Bad's constraint `n = Double(k)` names Double, which is no constructor of the index sort Nat: a
declared-sort index compares constructors of its own sort
```

The kernel check output is `2 checked, 1 refused`. A bare hand-written Lean inductive
`inductive Bad (A : Type) : Nat → Type | c : {k : Nat} → Bad A (Double k)` itself elaborates
(measured Lean exit 0), but the kernel's index theory cannot promote that declaration to the
first-order rules: `data_inj`, `data_disjoint`, match refinement and fibre `data_induction` all need
to compare, solve and reduce an arbitrary recursive definition applied to a symbolic variable.
That requires a definitional-equality/decision procedure for arbitrary recursive definitions (not
available in the first-order fragment), so the boundary stays pinned with its existing fixture and
refusal test.

### Compound sort indices (`Seq Int`, `Set Int`, `Int * Rat`) (pinned boundary)

The four literal-compound index fixtures stay refused with their existing exact messages:

- `tests/refusals/data_index_sort.ledger` (`Seq Int`): `0 checked, 1 refused` —
  `Bad's index n is written at Seq Int, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope`
- `tests/refusals/data_index_sort_sequence.ledger` (`Seq A`): `0 checked, 1 refused` — the same
  message at `Seq A`
- `tests/refusals/data_index_set.ledger` (`Set Int`): `0 checked, 1 refused` — the same message at
  `Set Int`
- `tests/refusals/data_index_product.ledger` (`Int * Rat`): `0 checked, 1 refused` — the same
  message at `Int * Rat`

Lean measurement: a hand-written test with
`inductive SeqIx : List Int → Type | c : SeqIx []`,
`inductive SetIx : Set Int → Type | c : SetIx ∅`, and
`inductive ProdIx : Int × Rat → Type | c : ProdIx (0, 0)` elaborates with Lean exit 0. The kernel
boundary is its index algebra: it compares and solves `Int` affine terms and declared-sort
constructor terms, while sequence list equality/unification, extensional `Set Int` equality
(undecidable as a term equality and needing propositional extensionality), and product/rational
coordinate solving are not constructor-index equalities of the first-order fragment. These forms
stay pinned rather than adding a decision or extensionality rule.

### `Set` field of a recursive sort (pinned boundary)

`tests/refusals/data_field_set.ledger` stays refused (`0 checked, 1 refused`):

```text
bad's field writes Set Bad(A) and Set Bad(A) is no container the elimination descends into: a nested field is the declared sort under `Seq` steps or a declared one-parameter data container
```

Lean measurement: `inductive Bad (A : Type) | bad : Set (Bad A) → Bad A` exits 1 with
`arg #2 of 'Bad.bad' has a non positive occurrence of the datatypes being declared`. A set field is
a negative occurrence, so Lean refuses the inductive's strict positivity and no data-induction
elimination over its entries exists.

### Non-container nested field (landed)

`tests/data/noncontainer_nested.ledger` checks `5 checked, 0 refused` for `data Pair(A, B) =
pair(A, B)`, `data Box(A) = box(A)`, `data Bad(A) = bad(Pair(A, Bad(A)))`, `data BadBox(A) =
badbox(Box(Pair(A, BadBox(A))))`, and `data SeqBad(A) = seqbad(Pair(Seq(SeqBad(A)), Int))`; the
emitted `Bad_principle` carries the typed least-set container hypothesis
`∀ S, S ∈ 𝒫 (Set.univ : Set (Pair A (Bad A))) → ...`, and the fixture builds under the pin. The
check test is `crates/cli/tests/data.rs::noncontainer_nested_fields_check`, the emission test
`crates/certify/tests/data.rs::noncontainer_nested_fields_emit_their_types_and_principle`, and the
ignored Lean test `the_noncontainer_nested_fields_fixture_builds_in_lean`.

`tests/refusals/data_field_non_container.ledger` remains a pinned refusal, but it is the wrong-arity
application `Pair(Bad(A))` of a two-parameter `Pair` (`1 checked, 1 refused`):

```text
bad's field writes Pair(Bad(A)) and Pair(Bad(A)) is Pair applied to the declared sort, and Pair is no declared container the elimination descends into: a nested field is the declared sort under `Seq` steps or a declared one-parameter data container
```

This is a malformed container application, not the non-container nested-field boundary: the
well-formed nested forms above land and build.


### Propositional index equality between sorts (pinned boundary)

There is no surface syntax for equating sorts. The committed fixture
`crates/cli/tests/fixtures/parser/propositional_index_equality.ledger` holds that probe and
`crates/cli/tests/refusals.rs::propositional_index_equality_has_no_surface_form` pins `check` exit 2
with `a declaration was expected`. Equality in the
first-order logic is equality of terms at one carrier sort; a propositional equality between sorts
would need a sort-of-sorts/type equality and propositional extensionality/function extensionality.
The form stays pinned as a parser boundary.

### Parameter-heterogeneous mutual `relation_induction` (pinned boundary)

`tests/refusals/mutual_relation_induction_parameters.ledger` stays refused (`4 checked, 1 refused`):

```text
Even and Odd state different relation parameter lists, and relation_induction eliminates a block whose relations state one relation parameter list
```

Prior Lean measurement: applying the attempted joint induction gives
`Application type mismatch: The argument h0 has type x✝ k but is expected to have type P k in the application h2 k ?m.51 h0`;
Lean's own mutual inductive check also says `Invalid mutually inductive types: Odd has 0 parameter(s), but the preceding type Even has 1`. A first-order joint elimination over a block whose relations have different predicate-parameter lists would need a universally quantified predicate variable (quantification over relations), which the first-order formula language excludes. The form stays pinned.

## Closure conformance matrix

| form | check fixture/test | emit/test | Lean measurement/build |
| --- | --- | --- | --- |
| declared-container `data_induction` | `tests/data/indexed_container_general.ledger` (`18 checked, 0 refused`, includes `TreeBag_zero`) | helper least-set principle in emitted module | fixture Lean build passes; `TreeBag_zero` builds |
| affine parity `absurd` | `tests/data/affine_parity_absurd.ledger` (`3 checked, 0 refused`) | `affine_parity_absurd_emits_generalized_match` | `the_affine_parity_absurd_fixture_builds_in_lean` |
| X4 symbolic recursive index | `tests/refusals/data_definition_index_symbolic.ledger` (`2 checked, 1 refused`, pinned message) | refusal | hand-written Lean inductive exit 0; kernel needs arbitrary recursive equality solver |
| compound sort indices | `data_index_sort`, `data_index_sort_sequence`, `data_index_set`, `data_index_product` (all `0 checked, 1 refused`) | refusal | hand-written Lean inductives exit 0; kernel index algebra lacks sequence/set/product index theories |
| `Set` field of recursive sort | `tests/refusals/data_field_set.ledger` (`0 checked, 1 refused`) | refusal | Lean positivity error exit 1 |
| non-container nested field | `tests/data/noncontainer_nested.ledger` (`noncontainer_nested_fields_check`, `5 checked, 0 refused`) | `noncontainer_nested_fields_emit_their_types_and_principle` | `the_noncontainer_nested_fields_fixture_builds_in_lean` |
| wrong-arity nested container | `tests/refusals/data_field_non_container.ledger` (`1 checked, 1 refused`) | refusal | malformed `Pair(Bad(A))` fixture |
| propositional index equality | `crates/cli/tests/fixtures/parser/propositional_index_equality.ledger` (`propositional_index_equality_has_no_surface_form`, parser exit 2) | no surface form | no emission; sort equality requires sort-of-sorts/extensionality |
| parameter-heterogeneous `relation_induction` | `tests/refusals/mutual_relation_induction_parameters.ledger` (`4 checked, 1 refused`) | refusal | prior Lean measurement recorded; needs relation quantification |

## Final gates

Final gates at code tip `1271e6ad` (docs record commit follows): `cargo fmt --all --check` clean;
`cargo clippy --workspace --all-targets -- -D warnings` clean; `cargo nextest run --test-threads 50`
**664 passed, 108 skipped, 0 failed, wall 202.613 s**; `ax comments .` **0 over budget**; `ax gate`
**0 findings**. `crates/certify/lean/Ledger.lean` did not move, so the pin needed no rebuild. Tree
counts stay **63 files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5
primitives, 0 unbacked**; `ledger check std/main.ledger`, `ledger report std/main.ledger`,
`ledger check --audit std/main.ledger`, `ledger rules` and `ledger primitives` all exit 0. The full
certify profile at this code tip ran **108 tests: 108 passed, 664 skipped, 0 failed, wall 3213.972 s,
exit 0** (`LEDGER_LEAN="$PWD/crates/certify/lean" CARGO_TARGET_DIR=/var/tmp/ledger-y4-target
cargo nextest run --profile certify --run-ignored only`); report `certify: run`.
