# What is left of first-order expressiveness, after defaults, pattern `let`, let scrutinees and carrier indices

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed a fresh index variable in every component of a
multi-index family (X1), a declared data index sort at concrete sort arguments (X2), a dependent
match on a constructor-headed compound scrutinee (X3), and a definition call as an index term in a
declared-sort constraint or field (X4), recording **63 files, 1404 declarations / 0 refused, 1168
proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked** at `287b6089`. Probing the tip binary
for this plan found four remaining first-order shapes, each measured:

- **a declared data sort has no default element for `nth`** —
  `data Nat = zero | succ(Nat)` with `lemma Nth_nat(xs : Seq Nat): prove: nth(xs, 0) =
  nth(xs, 0)` refuses `` `nth` reads an element of Nat, and Lean has no `Inhabited Nat` instance for
  the default a read past the end takes ``; `data List2(A) = nil | cons(A, List2(A))` with
  `Seq (List2(Int))` refuses the same way with `List2`; and `nth(nil, 0) = Nat_zero` refuses `nth of
  an empty sequence has no default at Nat: that sort has no default element`. `default_element` in
  `crates/kernel/src/env.rs` and `crates/kernel/src/notations.rs` and `Sort::inhabited` in
  `crates/kernel/src/sort.rs` know the number rows, sets, sequences and products only, so a sequence
  of a declared sort cannot be read with `nth` and an empty read cannot take a constructor default;
- **a `let` binding cannot destructure a pattern** —
  `data P = mkp(Int, Int)` with `def First(p : P) : Int = let mkp(a, b) = p in a` refuses at the
  definition line with `a declaration was expected`; the `let` term and formula binders accept a
  single name only (`let y = t in u`), so there is no local abbreviation for the fields of a
  product or one-constructor sort;
- **a `let`-bound constructor is not transparent to a dependent match** —
  `data Nat = zero | succ(Nat)` and `data Vec(A, n : Nat) = vnil at n = Nat_zero | vcons(A,
  Vec(A, k)) at n = Nat_succ(k)` with `(let x = Nat_succ(k) in (match x with | zero => absurd |
  succ(j) => Vec_vnil) = Vec_vnil)` refuses `the zero arm of match on Nat writes an absurd body,
  and Nat carries no index constraint to contradict`, while the direct `match Nat_succ(k) with |
  zero => absurd | succ(j) => Vec_vnil` checks after X3; the `let` substitution is not seen when
  the match reads its scrutinee's constructor head and unreachable arm;
- **an index written at an external carrier sort is refused** —
  `carrier B` with `data Bad(A, n : B) = c at n = k` refuses `Bad's index n is written at B, and an
  indexed family's index is an Int, a declared data sort applied to first-order sort arguments, or
  the declaration's own carrier parameter: a sort index (a family indexed by types) stays out of
  scope`; Z4 accepts an index at the declaration's own carrier parameter `A` (`Eq(A, x, y)`) but
  not at another declared carrier `B`.

Already working at the baseline (so not gaps): `the(y, P)` at a declared data sort with its
`the_intro` premise (`the_nat_ok` checks); a match on a definition-call scrutinee (`Succ(k)`
normalizes to `Nat_succ(k)`); nested constructor patterns and wildcards; a value-parameter-indexed
family (`TagSeq(x : Seq Int, n : Nat)`) and its structural definition; and a structural definition
over a declared sort with two recursive fields (`Rose(A) = leaf | node(A, Rose(A), Rose(A))`), so
`fold`'s one-recursive-field restriction is not a first-order expressiveness gap.

## 1. A default element and `Inhabited` for a declared data sort

Give a non-indexed declared data sort a default element when one of its constructors can be built
from defaults: a field of a number, set, sequence, product or another declared sort with a default
takes that default, a field that is the constructor's own parameter takes the default of the
concrete sort argument when it has one, and a parameter field with no default leaves that
constructor ineligible. Read the default recursively through declared sorts, name the constructor
term, and make `nth` at `Seq Nat`, `Seq (List2(Int))`, `nth(nil, i)` at a declared sort and
`nth(xs, i)` past the end use it; `the` at a declared sort keeps its existing `the_intro` reading.
`Sort::inhabited` reads the same default, and the emitter writes an `Inhabited` instance for each
declared data sort that has one (polymorphic in the sort's parameters, with `[Inhabited α]` for a
parameter a constructor field uses when the kernel would require it). A constructor cycle with no
finite default (`data Stream(A) = cons(A, Stream(A))`), a field parameter with no default, an
indexed family with no default, `Any` and a bare carrier keep refusing with the existing `nth
reads an element of ...` or `nth of an empty sequence has no default at ...` message. Fixture `tests/data/declared_default.ledger`
pinned in the CLI and certify tests with a Lean build, including a `nth` at `Seq Nat`, a `nth` at
`Seq (List2(Int))`, an empty `nth` default and a parameterized sort with a nullary constructor.

## 1 measured

**Measured at `49b7b5da`.**

**Landed.** `Env::default_element` reads a non-indexed declared data sort's first constructor every
field of which has a default at the sort's arguments (a parameter field defaulting from its
concrete argument, a nested declared sort defaulting recursively, cycles tracked on the visited
argument tuples), and `Env::inhabited` reads the same default; `nth` at `Seq Nat`, `Seq
(List2(Int))`, `Seq (Box(Int))`, `Seq Mark`, `Seq (Rose(Int))` and `nth(nil, i)` at those sorts check,
while `Any`, a bare carrier, a cyclic sort (`Cycle = next(Cycle)`) and a parameter field with no
default (`Box(G)` at carrier `G`) keep the existing refusal. The emitter writes one `Inhabited`
instance per non-indexed, value-parameter-free declared sort with a default — `instance : Inhabited
(Nat) where default := Nat.zero`, `instance {A : Type} : Inhabited (List2 A) where default :=
List2.nil`, `instance {A : Type} [Inhabited A] : Inhabited (Box A) where default := Box.box default`
— in a single declaration, a mutual block and a mutual indexed block. Constructor argument emission
now substitutes the declaration's sort arguments into each field's sort, so a constructor argument
at a parameter field is written at the argument sort.

**Fixture.** `tests/data/declared_default.ledger` checks `16 checked, 0 refused, 0 attributed`:
`Nat`, `List2(A)`, `Box(A)`, `Mark = mkp(Nat, Int)` and `Rose(A)` with `nth` at `Seq` of each, the
empty reads `Nth_nil_nat`/`list2`/`box`/`mark`/`rose`, and `Nth_cons`. It is pinned by
`crates/cli/tests/data.rs::a_declared_default_checks_nth_at_declared_sorts_and_empty_reads`, emitted
by `crates/certify/tests/data.rs::a_declared_default_emits_its_inhabited_instances_and_reads`, and
builds under the pin in
`crates/certify/tests/data.rs::the_declared_default_fixture_builds_in_lean` (1 run, 1 passed, 27.9 s).

**Refusals pinned.** `tests/refusals/nth_at_a_cyclic_sort.ledger` (`Cycle`), `nth_at_a_carrier_sort.ledger`
(`Group`) and `nth_at_a_field_with_no_default.ledger` (`Box(G)`) with the existing `` `nth` reads an
element of ... and Lean has no `Inhabited ...` instance `` message; `tests/refusals/nth_at_an_uninhabited_sort.ledger`
(`Any`) is unchanged.

**Counts.** No `std/` file changed and no law was added or weakened: the binary still reports `63
files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked`, so
`README.md`, `docs/` and `crates/cli/tests/tree.rs` counts are unchanged. `certify: run` (the fixture
builds under the pin; the full certify profile is the item 5 record).

## 2. Pattern bindings in `let`

Let the term and formula `let` bind a nested pattern from `ast::decl::Pattern` rather than one name:
`let mkp(a, b) = p in a` binds each leaf variable at the sort its position in the pattern gives it,
and stands for the body with the fields of `p` projected into those names; `let pair(a, b) = t in
body` and nested constructor patterns read the same way. Only irrefutable patterns are accepted:
a name, a wildcard, a product pattern `pair(a, b)`, and a constructor pattern whose sort has one
constructor and whose field patterns are irrefutable. A refutable pattern (for example `zero` on
`Nat`, or `cons(a, rest)` on a sort with a second constructor) is refused with a pinned message
naming the constructor that another value could take; a malformed or ill-sorted pattern and a
variable repeated or escaping its body keep the existing pattern/scope refusals. The elaboration is
substitutional, so a matched value with a constructor head reduces the body as the one-variable
`let` does, and the emitter writes the substituted body. Fixture `tests/data/let_pattern.ledger`
pinned in the CLI and certify tests with a Lean build; refusals
`tests/refusals/let_pattern_refutable.ledger` and `let_pattern_ill_sorted.ledger` pinned.

## 2 measured

**Measured at `e3be84d0`.**

**Landed.** `TermLet` and `FormulaLet` carry a `pattern: Pattern`; the parser reads a pattern after
`let`; `kernel::schedule` resolves a bare nullary constructor name in a `let` pattern through the
value's known sort or globally, and `resolve_pattern` now keeps extra fields instead of truncating
them to the clause's arity, so the kernel refuses a wrong field count. `Env::let_pattern_bindings`
validates every constructor, field count and field sort against the value's clauses and refuses a
refutable pattern naming another constructor; `bind_let_scope` checks each binder for shadowing
and duplicate binding and binds it at its field sort. The substitution walkers in
`kernel::subst` treat all pattern binders uniformly (free variables, renaming, capture-avoiding
substitution, replacement, mentions); `reduce` and `env::normalize` expand a pattern `let` with
`expand_term_let`/`expand_formula_let`, writing each binder for its field-read term (a top-level
name for the value, a `match` projection for a constructor field) and a wildcard or nullary
constructor pattern for the body alone. Emitter translation uses the same expansion, so a
constructor-headed let reduces to the substituted body and a variable value emits the projection.

**Fixture.** `tests/data/let_pattern.ledger` checks `21 checked, 0 refused, 0 attributed`: a
product pattern `pair(a, b)`, the one-constructor `Mark = mkp(Nat, Int)`, the nested
`Wrap = wr(Unit, Int)` with nullary-constructor `Unit_unit`, a name and a wildcard in definitions
and formulas, with constructor-headed statements reducing (`Prod_sum(pair(1, 2)) = 3`,
`let pair(a, b) = pair(1, 2) in a + b = 3`). It is pinned by
`crates/cli/tests/data.rs::let_pattern_bindings_check_in_terms_and_formulas`, emitted by
`crates/certify/tests/data.rs::let_pattern_bindings_emit_the_substituted_bodies`, and builds under
the pin in `crates/certify/tests/data.rs::the_let_pattern_fixture_builds_in_lean` (1 run, 1 passed,
5.8 s).

**Refusals pinned.** `tests/refusals/let_pattern_refutable.ledger`: `let pattern zero on Nat is
refutable: another value takes succ`; `tests/refusals/let_pattern_ill_sorted.ledger`: `mkp carries
2 field(s), and this pattern writes 3`. A wrong constructor names the sort's constructor-pattern
message (`other is no constructor of Mark, and a constructor pattern at Mark is written for one`),
and duplicate or shadowing binders take the binder-shadow message.

**Counts.** No `std/` file changed and no law was added or weakened: the binary still reports `63
files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked`, so
`README.md`, `docs/` and `crates/cli/tests/tree.rs` counts are unchanged. `certify: run` (the fixture
builds under the pin; the full certify profile is the item 5 record).

## 3. A `let`-bound constructor scrutinee in a dependent match

Reduce `let` abbreviations before the X3 constructor-head reading of a match scrutinee and before
its unreachable-arm and index-refinement decision, through nested `let`s and under a compound
scrutinee. Then `(let x = Nat_succ(k) in (match x with | zero => absurd | succ(j) => Vec_vnil))`
checks at the dependent result sort as the direct `match Nat_succ(k)` does, `let p = pair(a, b) in
match p` reads the pair head, and the direct X3 forms and the existing `let` substitution in
ordinary terms stay unchanged. The emitted Lean is the `match` over the normalized scrutinee; a
non-`absurd` body in an unreachable arm and an arm that does not determine the result sort stay
refused with the X3 messages. Fixture `tests/data/let_scrutinee_match.ledger` pinned in the CLI and
certify tests with a Lean build, including a `Nat`/`Vec` absurd arm, a product scrutinee and a
nested `let`.

## 3 measured

**Measured at `34ae7a92`.**

**Landed.** `Scope` carries the value a `let` binder stands for (`bind_value`/`value`), and
`bind_let_scope` records each binder's value term (the value itself for a name, the constructor
projection for a pattern field). `resolve_scrutinee` expands `let` abbreviations and substitutes
let-bound variables recursively through a compound term before the `match` constructor-head reading,
the `scrutinee_var` choice and the unreachable-arm/index-refinement decision in
`sort_of_unrecorded`'s `Term::Match`. A direct constructor-headed match is unchanged, the emitted
Lean is the `match` over the normalized scrutinee, and the existing X3 refusals (an unreachable arm
writing a term, a scrutinee that is neither variable nor constructor-headed, and an arm whose
binder stands outside its pattern) keep their messages.

**Fixture.** `tests/data/let_scrutinee_match.ledger` checks `10 checked, 0 refused, 0 attributed`:
the term-level `def LetVec` and formula `Let_nat` with a `Nat_succ(k)` let and `absurd` arm, the
nested `let y = x`, the product `let p = pair(a, b)` reading the pair head, the direct X3 matches,
and `Let_match_var` whose let-bound variable still emits a match. It is pinned by
`crates/cli/tests/data.rs::a_let_bound_scrutinee_reads_its_constructor_head`, emitted by
`crates/certify/tests/data.rs::a_let_bound_scrutinee_emits_the_normalized_scrutinee_match`, and
builds under the pin in
`crates/certify/tests/data.rs::the_let_scrutinee_fixture_builds_in_lean` (1 run, 1 passed, 38.5 s).

**Refusal pinned.** `tests/refusals/let_scrutinee_unreachable_body.ledger`: `the zero arm of match
on Nat is unreachable, and an unreachable arm writes absurd`. The existing
`dependent_match_nonconstructor_scrutinee.ledger` and `dependent_match_compound_pattern.ledger`
stay refused with their messages.

**Counts.** No `std/` file changed and no law was added or weakened: the binary still reports `63
files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked`, so
`README.md`, `docs/` and `crates/cli/tests/tree.rs` counts are unchanged. `certify: run` (the fixture
builds under the pin; the full certify profile is the item 5 record).

## 4. An index at any declared carrier sort

Generalize Z4's carrier index from the declaration's own carrier parameter to any declared carrier
sort (`carrier B`): `carrier B` with `data Bad(A, n : B) = c at n = k` and a carriers-equal family
`data EqB(A, x : B, y : B) = refl at x = k, y = k` check, introducing a fresh carrier variable per
fresh index constraint and reading `data_inj`, `data_disjoint`, match refinement and fibre
`data_induction` at that carrier as the own-carrier family does. The emitter writes the carrier
type and the indexed inductive with the carrier index at `B` and binds the fresh carrier argument
implicitly, building under the pin. A numeral at a carrier index (`at n = 0` on `B`) stays refused
as no term at the carrier; an index at `Any`, at a literal compound sort and at a declared data
sort with malformed arguments keeps their existing refusals. `tests/refusals/data_index_carrier.ledger`
is updated to the numeral-at-carrier refusal (no rule weakened), and fixture
`tests/data/carrier_index.ledger` is pinned in the CLI and certify tests with a Lean build.

## 4 measured

**Measured at `561011af`.**

**Landed.** `Data::carrier_sort` reads a declaration's own carrier parameter or any declared carrier
sort in the carrier set; `Data::refusal_with` and `materialize_data` carry that set, the schedule
and the kernel/emitter record local carrier and opaque declarations before data materialization, and
`constructor_fresh_vars` types fresh variables at a declared carrier index. The emitter resolves an
open carrier index term to the carrier variable bound by the enclosing lemma parameter or formula
binder (`Ctx::carrier_binders` with `Scope::bindings`) and ascribes a constructor with a fresh index
variable at its index, so the fresh carrier argument is implicit in Lean; generated injectivity laws
ascribe constructors with fresh index variables too. The carrier-indexed inductive writes `B` in its
index type and `{k : B}` on its constructor, and a carrier index constraint carries no numeral reading.

**Fixture.** `tests/data/carrier_index.ledger` checks `13 checked, 0 refused, 0 attributed`:
`Bad(A, n : B) = c at n = k` with `Bad_at` and `Bad_principle`, `EqB(A, x : B, y : B) = refl at x
= k, y = k` with `EqB_at`, `EqB_diag` and fibre `EqB_principle`, and `TwoB(A, n : B) = left(A) at n
= k | right at n = k` with `TwoB_left_injective` (`data_inj`), `TwoB_apart` (`data_disjoint`),
`TwoB_keep` (match refinement) and `TwoB_keep_left`. It is pinned by
`crates/cli/tests/data.rs::an_index_at_a_declared_carrier_checks_with_its_laws`, emitted by
`crates/certify/tests/data.rs::an_index_at_a_declared_carrier_emits_its_inductives_and_laws`, and
builds under the pin in
`crates/certify/tests/data.rs::the_carrier_index_fixture_builds_in_lean` (1 run, 1 passed, 2.0 s).

**Refusal updated.** `tests/refusals/data_index_carrier.ledger` keeps its numeral `at n = 0` and is
refused `Bad's constraint n = 0 writes 0, and the carrier index B has no constructors, arithmetic
or numeral reading`; no rule is weakened, and the undeclared-carrier message, `Any`, literal
compound sorts and malformed declared-sort arguments keep their existing refusals.

**Counts.** No `std/` file changed and no law was added or weakened: the binary still reports `63
files, 1404 checked / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked`, so
`README.md`, `docs/` and `crates/cli/tests/tree.rs` counts are unchanged. `certify: run` (the fixture
builds under the pin; the full certify profile is the item 5 record).

## 5. Record

After all four items, run `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .` and `ax gate`; run the full
certify profile at the tip (`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile
certify --run-ignored only`), record its exact tally, wall time and exit, reconcile every count in
`README.md`, `docs/`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` with the binary, and mark the
plan complete for audit.

## Final tally

**Measured at `b4be2b07` (the item-4 tree plus the instance-default fix).** `ledger rules` prints
**38** rules — the same 38 before and after: no rule was added or retired in items 1–4; `ledger
primitives` prints **5** (`arith`, `rat_arith`, `ring`, `nlinarith`, `well_ordering`). `ledger check
std/main.ledger` checks **1404 declarations, 0 refused** across its **63 files**, `ledger report
std/main.ledger` ends `tree: 1168 proved, 0 attributed`, and `ledger check --audit std/main.ledger`
exits 0 with **0 `unbacked`** lines; no `std/` file changed and no `axiom`, no `source:
lean:`/`from: lean:`, and no `opaque` declaration was added in `std/`.

Stage measurements: **item 1 at `49b7b5da`** measured 63 files, 1404 declarations / 0 refused, 1168
proved / 0 attributed; **item 2 at `e3be84d0`** measured the same 63 files, 1404 / 0, 1168 / 0;
**item 3 at `34ae7a92`** measured the same; **item 4 at `561011af`** measured the same. Baseline at
**`287b6089`**: 63 files, 1404 declarations, 1168 proved, 38 rules, 5 primitives, 0 unbacked.
Arithmetic: files **63 → 63** (no `std/` file changed or added), declarations **1404 → 1404** and
proved **1168 → 1168** (the four items add kernel/emitter forms, fixtures and refusals, not library
declarations). Every stage kept `ledger rules` **38**, `primitives` **5**, 0 refused, 0 attributed
and 0 unbacked.

**The boundary.** All boundary fixtures still exit 1 with their pinned messages: `boundary_term_family`
(`f is not a set`), `boundary_quantified_relation` (`R is a Int, not a statement`),
`boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext` (`funext is not a
lemma`), `data_field_set`, `data_field_non_container`, `data_index_sort`, `data_index_sort_sequence`,
`data_index_set`, `data_index_product`, `data_indexed_family`, `data_index_sort_parameters`,
`data_index_sort_argument` and the inline `the_first_order_boundary_has_no_surface_form` test
(parser exit 2, `a declaration was expected`); coinduction and a propositional index equality
between sorts have no surface form, and no decision beyond the five primitives was added. The new
refusals (`nth_at_a_cyclic_sort`, `nth_at_a_field_with_no_default`, `nth_at_a_carrier_sort`,
`let_pattern_refutable`, `let_pattern_ill_sorted`, `let_scrutinee_unreachable_body`, and the updated
`data_index_carrier` numeral-at-carrier refusal) all exit 1 with their pinned messages, and every
X1–X4 refusal fixture still exits 1 with its pinned message. Nothing became writable, no `std/`
statement was weakened, and `docs/shape.md` carries the library map and the new forms and refusal
rows. Every count in `README.md`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` equals the binary.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at the tree of
`b4be2b07`: **93 tests run, 93 passed, 627 skipped** (wall 3891.883 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`, the four new ignored Lean build tests
(`the_declared_default_fixture_builds_in_lean`, `the_let_pattern_fixture_builds_in_lean`,
`the_let_scrutinee_fixture_builds_in_lean`, `the_carrier_index_fixture_builds_in_lean`), and the
cross-module tree test. Alongside it at the tip: `cargo fmt --all` 0, `cargo clippy
--workspace --all-targets -- -D warnings` 0, `cargo nextest run --test-threads 50` 627 passed
(218.241 s), `ledger rules` 38, `ledger primitives` 5, `ledger check std/main.ledger` 1404 checked /
0 refused across 63 files, `ledger report` 1168 proved / 0 attributed, `ledger check --audit` 0
unbacked, `ax comments .` 0, `ax gate` 0, and the release-gate test runs Lean over `std/main.ledger`.
The plan is complete for audit.
