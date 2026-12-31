# Closing the remaining first-order surface holes

The rule list stays **38** and primitives **5**: these are declaration-position, index and emitter
generalizations, not new rules or axioms. At the baseline `5e791ea3` (code `ad658160`) the tree
holds **63 files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives,
0 unbacked**; the full certify profile passed **103 run / 103 passed / 651 skipped** (exit 0).

Probing the binary around the `next23` landed forms found four first-order holes where either
`check` accepts a declaration whose Lean emission is ill-typed, or a first-order sort position stays
refused after the sort itself became first-class:

- **a value-parameterized sort may be partially applied in declaration positions** — with
  `data BoxV(A, n : Int) = boxv`, `data Wrap(A) = wrap(BoxV(A))` checks (`2 checked, 0 refused`) but
  certifying emits `BoxV A` and Lean rejects it (`type expected, got (BoxV A : ℤ → Type)`); with a
  value-parameterized quotient `Q(A, n : Int; ...)`, `data Wrap(A, n : Int) = wrap(Q(A))` checks
  and emits `Q A`, rejected with `type expected, got (Q A : ℤ → Type)`. `symbol F : BoxV(A) -> Int`
  and `predicate P : BoxV(A)` also check and emit ill-typed signatures. A statement binding already
  refuses the same application: `BoxV is applied to 1 argument(s), and it takes 2`. The schedule's
  declaration-sort arity check reads only `params.len()` and misses `value_params.len()`;
- **an indexed recursive occurrence under a declared container or nested `Seq` is emitted as a raw
  nested inductive** — `data Tree(A, n : Nat) = leaf at n = Nat_zero | node(Bag(Tree(A, k))) at
  n = Nat_succ(k)` with `data Bag(A) = bempty | badd(A, Bag(A))` checks (`3 checked, 0 refused`)
  and so does `node(Seq(Seq(Tree(A, k))))` (`2 checked, 0 refused`), but Lean rejects the emitted
  block with `invalid nested inductive datatype 'Bag'` / `'List'`: `nested inductive datatypes
  parameters cannot contain local variables`. The same failure occurs for a mutual indexed peer
  under a declared container (`Bag(Odd(A, k))`; `4 checked, 0 refused`, Lean also reports
  `Function expected at Odd A`). The landed helper emission handles one `Seq` over a self or peer
  occurrence only, as `docs/shape.md` currently records as a reduced boundary;
- **quotient sorts still miss two declared-sort positions** — a quotient over a quotient sort,
  `quotient Q2(A, n : Int; X = Q(A, n), R = SameQ, q = Q2_q)` with `Q(A, n)` and relation `SameQ`
  over `Q(A, n)`, refuses `Q2's base Q(A, n) applies Q, and Q is no declared sort`; and an indexed
  family at a quotient index, `data Ind(a : Q(A, 3)) = i at a = x`, refuses `Ind's index a is
  written at Q(A, 3), and an indexed family's index is an Int: a sort index (a family indexed by
  types) stays out of scope`. Relation columns at quotient sorts already check, and `Q(A, n)` is a
  set constant and declaration sort elsewhere;
- **a mutual `data` block may not agree on member parameter lists** — `data Even(A, n : Int) =
  evenz(A) | evens(Odd(A))` beside `data Odd(A) = oddz | odds(Even(A, 0))` checks (`2 checked, 0
  refused`) but Lean rejects the emitted mutual block with `Invalid mutually inductive types: Odd
  has 1 parameter(s), but the preceding type Even has 2`; two members both listing `(A, k : Int)`
  whose fields cross-apply at a different value (`Odd(A)` from `Even`, `Even(A, k)` from `Odd`)
  checks and Lean rejects with `type expected, got (Odd A : ℤ → Sort)`.

The common subject is that a sort or mutual block is accepted by the kernel without a Lean emission
that certifies the same declaration shape. The next plan closes each hole in the general mechanism,
not by a per-declaration name branch.

## 1. Require complete value-parameter application in every declaration sort position

Make every declaration-position read of a declared sort require the full `sort params + value
params` application, the same count the statement reader already checks:
- fields, value parameters, relation columns, quotient bases, sort aliases, symbol/predicate
  signatures, and mutual field sorts all go through the schedule/declaration sort arity check with
  `params.len() + value_params.len()`; `BoxV(A)`, `Q(A, n)`'s missing value argument and the same
  partial application in an alias or signature refuse with `BoxV is applied to 1 argument(s), and it
  takes 2` (or the matching declared-sort message);
- full applications stay accepted, including `BoxV(Int, 3)`, `Q(A, n)`, and value parameters whose
  sort is itself a fully applied value-parameterized sort; statement positions keep their existing
  refusal;
- a refusal fixture pins partial application in a data field, a value parameter, a relation column,
  an alias and a symbol signature; the existing full-application fixtures remain unchanged.

## 2. General indexed container helpers over declared containers and nested container paths

Replace the one-`Seq`-step helper emission with a general recursive container-path emitter for
indexed recursive fields, both self and mutual:
- derive the helper chain for an indexed occurrence under any declared container (one-parameter
  `Bag`, multi-parameter declared containers at their recursive occurrence) and any depth of `Seq`,
  carrying each container's index argument through the auxiliary indexed inductive and its
  `_filter`/`_fold` definitions;
- apply the same helper chain to a peer relation in a mutual indexed block, so
  `Bag(Odd(A, k))` and `Seq(Seq(Odd(A, k)))` emit indexed helper families rather than a raw nested
  occurrence; preserve the existing single-`Seq` emission as the one-step instance;
- emit the recursor motives, fibre/container hypotheses and structural fold entries for the whole
  chain, with `inductive.autoPromoteIndices false` and the existing joint principles;
- fixtures extend the indexed-container and mutual-indexed-container families to a declared
  container and nested `Seq` occurrence, with a Lean build under the pin; the existing reduced
  boundary in `docs/shape.md` is removed when both pass.

## 3. Quotient sorts as quotient bases and index sorts

Complete the declared-sort positions next23 did not reach:
- allow a quotient base to name any declared first-order carrier including a quotient sort and its
  value-parameterized application (`Q(A, n)`), with the base's own parameters passed through the
  outer quotient's parameter list and the relation columns checked at the instantiated base; the
  emitted `Setoid`/`Quot` uses the inner quotient type as its carrier, and `quotient_lift`,
  representative and canonical laws instantiate at the same base;
- accept a quotient sort as an index sort where a carrier is accepted today: a fresh index variable
  at the quotient sort, no numeral/arithmetic reading, and the same constructor/constraint checks
  as a carrier index; equality in an `absurd` arm is read only through the quotient's declared
  relation/class equality, never guessed;
- fixtures cover `quotient Q2(A, n : Int; X = Q(A, n), ...)` with its laws and lift, and an indexed
  family over a quotient index at a concrete value; refusals keep malformed bases and unbound
  parameters pinned.

## 4. Mutually recursive `data` blocks with differing member parameters

Make the mutual-data scheduler and emitter agree on the block's parameter list:
- when every member has the same parameter list, keep the existing emission; when value parameters
  differ, emit the varying value parameters as leading indices on that member (and adjust field
  references, constructor constraints, induction motives and `fold` paths accordingly), so
  `data Even(A, n : Int)` and `data Odd(A)` cross-reference without a Lean parameter mismatch;
- sort parameters shared by the block stay shared Lean parameters; a block whose members disagree
  on sort-parameter lists is either emitted by the same index encoding when first-order or refused
  with a pinned block-parameter message if it cannot be first-order;
- fixture `tests/data/mutual_data_parameters.ledger` covers the differing value-parameter block
  with constructors, `data_induction` and structural definitions and builds under the pin; the
  uniform mutual-data fixture stays unchanged.

## 5. Record

Run `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D warnings`, `cargo nextest run
--test-threads 50`, `ax comments .`, `ax gate`; run the full certify profile at the final code tip,
record the exact run/pass/skip tally, wall time and exit, reconcile every count in `README.md`,
`docs/`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` with the binary, and report
`certify: run`. The rule list remains 38 and primitives 5; no first-order boundary fixture becomes
writable, and the recorded boundary `relation_induction` over parameter-heterogeneous mutual
blocks stays refused and documented.

## 5. Landed record

Item 1 landed at `634b20fa`: `schedule.rs` checks full sort+value parameter arity in data fields,
data value parameters and mutual fields, and a declaration-position walk refuses partial
applications in relations, aliases, signatures, definitions and quotient value parameters; `check.rs`
and `schedule.rs` also enforce full arity in quotient bases and quotient-index data declarations.
`tests/refusals/partial_valueparam_sorts.ledger` and
`tests/refusals/partial_quotient_sorts.ledger` pin the field, value-parameter, relation, alias,
signature, quotient-base and mutual-field refusals; CLI refusal tests assert every message.

Item 2 landed at `5a503ce5` and completed at `fe97b1e2`: `ast::wrapped_indexed_terms` walks declared containers and nested `Seq` wrappers to the indexed occurrence, `ast::Data::seq_contained_in` and `mutual_siblings` see through those wrappers, `env::bind_container_walk` binds declared-container field occurrences at their actual parameter positions, and the emitter and translator build a helper chain over the whole container path. A `Seq` path emits list-style helpers (`TreeSeqSeq_Seq` beside `TreeSeqSeq_Seq_Seq` for a two-`Seq` path); a declared container occurrence emits a helper family mirroring that container's own constructors (`TreeBag_Seq` has `bempty`/`badd`, `Tree_Seq` has `two`), fold, and filter definitions, including multi-parameter containers (`Two(TreeTwo(A, k), A)`). Structural `fold` terms, nested container patterns, mutual definitions and `fold` statements translate through the helper namespace. `tests/data/indexed_container_general.ledger` checks `16 checked, 0 refused` — `Bag(TreeBag(A, k))`, `Seq(Seq(TreeSeqSeq(A, k)))`, `Bag(OddBag(A, k))`, `Two(TreeTwo(A, k), A)`, term uses `TreeBag_self`/`TreeSeqSeq_self`, `CountBag` with `CountBag_node`, `CountEvenBag`/`CountOddBag` with `CountEvenBag_esucc`, and `CountTwo` — and builds under the pin; the existing one-`Seq` fixture `tests/data/indexed_container.ledger` stays unchanged in its emitted helper shape.

Item 3 landed at `9bc16600`: `validate_quotient_base` accepts a quotient sort (including its value
parameters), `Data::carrier_sort`/`schedule::data_quotient_index_refusal` accept a declared quotient
as an index sort while requiring its full value-parameter application, and `check.rs` reserves
quotient carriers before datatype materialization. `tests/data/quotient_base_index.ledger` checks
`15 checked, 0 refused` — `Q2(A, n; X = Q(A, n), ...)` with `Q2_lifted_const` and
`data Ind(A, a : Q(A, 3)) = ind at a = x` with `Ind_self` — emits `Setoid (Q α (n))`,
`Q2`/`Q2_q`/`Q2_rep`, and `inductive Ind (A : Type) : Q A 3 → Type`, and builds under the pin; existing
malformed quotient base refusals stay pinned.

Item 4 landed at `52ef4dc5`: when a mutual block's members share their sort-parameter list but differ in value-parameter lists, the emitter lifts each member's value parameters to leading indices and synthesizes implicit equality constraints on its constructors, so `Even` emits `inductive Even (C : Type) : ℤ → Type` beside `inductive Odd (C : Type) : Type` in one Lean `mutual` block and no Lean parameter mismatch remains. `schedule.rs` still refuses a block whose members differ in **sort**-parameter lists with `One and Two state different sort parameter lists, and a mutual data block states one sort parameter list` (`tests/refusals/mutual_data_sort_parameters.ledger`, pinned by `mutual_data_sort_parameters_are_refused`). `tests/data/mutual_data_parameters.ledger` checks `10 checked, 0 refused` — constructors, structural definitions `CountEven`/`CountOdd`, and `data_induction` for both sorts (`Even_refl`, `Odd_refl`) — emits the mutual indexed block with its principles, and builds under the pin.

### Closure conformance matrix

The finite matrix for every touched form is:

| form | check fixture/test | emit test | Lean build test |
| --- | --- | --- | --- |
| `Q(A, n)` sort positions and value parameters | `quotient_valueparam_positions.ledger` (`quotient_value_parameters_occupy_every_sort_position`) | `quotient_value_parameters_emit_in_set_constants_and_fields` | `the_quotient_value_parameter_positions_fixture_builds_in_lean` |
| declared/nested/mutual indexed containers | `indexed_container_general.ledger` (`indexed_containers_beyond_one_sequence_step_check`, 16 checked including container fold/pattern/mutual/multi-parameter terms) | `indexed_containers_beyond_one_sequence_step_emit_helpers` | `the_indexed_container_general_fixture_builds_in_lean` |
| differing mutual-data value-parameter lists | `mutual_data_parameters.ledger` (`mutual_data_parameters_check`, 10 checked) | `mutual_data_differing_value_parameters_emit_indexed_block` | `the_mutual_data_parameters_fixture_builds_in_lean` |
| differing mutual-data sort-parameter lists | `mutual_data_sort_parameters.ledger` (`mutual_data_sort_parameters_are_refused`, check + certify) | refusal (no emission) | refusal |
| quotient base over quotient and quotient index | `quotient_base_index.ledger` (`quotient_bases_and_quotient_indices_check`) | `quotient_bases_and_quotient_indices_emit_their_lean_types` | `the_quotient_base_and_index_fixture_builds_in_lean` |
| partial value-parameter sort applications | `partial_valueparam_sorts.ledger`, `partial_quotient_sorts.ledger` (`partial_value_parameter_sort_applications_are_refused`) | refusal (no emission) | refusal |

Final gates at the code tip `fe97b1e2`: `cargo fmt --all --check` clean; `cargo clippy
--workspace --all-targets -- -D warnings` clean; `cargo nextest run --test-threads 50` **659
passed, 106 skipped, 0 failed, wall 196.182 s**; `ax comments .` **0 over budget**; `ax gate` **0
findings**. `crates/certify/lean/Ledger.lean` did not move, so the pin needed no rebuild. Tree
counts stay **63 files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5
primitives, 0 unbacked**. The full certify profile at this code tip ran **106 tests: 106 passed,
659 skipped, 0 failed, wall 3198.141 s, exit 0** (`LEDGER_LEAN="$PWD/crates/certify/lean"
CARGO_TARGET_DIR=/var/tmp/ledger-y4-target cargo nextest run --profile certify --run-ignored
only`); report `certify: run`.
