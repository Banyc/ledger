> Historical tally: the counts in this file are those at the end of next6 (1348 declarations, 1136 proved, 38 rules), superseded by `docs/plan/expressiveness-next7.md` §Final tally (1348 declarations, 1136 proved, 38 rules).

# What is left of first-order expressiveness, after spelling, fold, mutual and measure

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out` the base
of the definition form. The last plan closed the keyword/definition spelling split, the fold over a
container field, mutual `data` and structural mutual definitions, and the measure over a declared
sort (`Max` arms and a size in a tuple). What remains is the short list of measured refusals the
probes of this plan found, plus the one item the last plan recorded as blocked.

## 1. A `match` term

A definition's clause may be a `match` on its parameter (`def f(x : B) = match x with | B_z => C_c0 |
B_s(m) => C_c1(m)` checks). A `match` **inside a term** is refused — nested in another clause
(`match y with …` inside the `B_s(m)` arm) and in a statement (`(match x with | B_z => C_c0 |
B_s(m) => C_c1(m)) = …`) both fail with `a declaration was expected`. So the only term-level
eliminator for a declared sort is `fold`, which needs a container shape (a nullary base and one
payload-plus-recursive step); a two-constructor sort like `Even`/`Odd`, a result at another sort, or
a case split in an argument has no term form.

Add a **`match` term** on a declared sort: `match t with | C_c₁(x…) => e₁ | …`, every constructor
named, the result sort `S` fixed by the arms and `t`'s sort by the scrutinee, the recursive field
bound in the arm (so a nested `match` works), and kernel-checked: every arm's `eᵢ` has sort `S`,
the match's equations are definitional the way a `fold`'s are, and a definition's recursion through
a `match` on its own argument is structural. Emitted as Lean's own `match` / `rec`, building under
the pin. A fixture `tests/refusals/…` for an incomplete arm set, a wrong arm sort and a non-data
scrutinee; an accepted fixture `tests/data/match_term.ledger`.

## 2. A second carrier (two abstract sorts in one development)

`carrier A` binds one abstract sort, the parameter of a declared sort. A second binding is refused
in both measured forms:

- with no declared sort naming it: `carrier B` — `B is not a parameter of a declared sort, so
  `carrier B` names no binding`;
- after `data Pair2(A, B)` (a two-parameter declaration is accepted and its parameters are in scope
  for lemmas): `carrier B` — `B is already a name, so it cannot be declared as a carrier`.

So a first-order development over **two** abstract sorts (a relation between two carriers, an
isomorphism, a product of two carriers, `Filter` with two element sorts) must instantiate both at
concrete sorts. Make carriers plural: `carrier A` and `carrier B` both bind when the names are
free, and a declaration's parameter names (`data Pair2(A, B)`) may be bound as carriers; a citation
instantiates each independently (K1's `Instantiation` already maps a parameter to a sort — extend it
to several parameters). Fixture: one lemma over `carrier A` and `carrier B` with a two-carrier
relation, cited at two concrete pairs; the refusal for a carrier whose name is a collision stays
pinned with its new message.

## 3. Mutual recursion with a measure

M3 gave mutual `data` and structural mutual definitions, and recorded the blocked case: two
definitions that call each other under `decreasing k` are refused
(`tests/refusals/function_mutual_measure.ledger`: `A`'s mutual call `B(m, k - 1)` and `B`'s `A(m,
k - 1)` both decrease the same measure `k`). The refusal says the measure prover checks one
definition's own calls and no mutual termination prover exists. Add the mutual-measure check: in a
mutual block, each peer call must decrease the block's stated measure (the same `decreasing`
argument shape as a single definition, lexicographic tuples included); emit Lean's `mutual … end`
with the `termination_by`/`decreasing_by` Lean accepts; convert the refusal fixture to an accepted
fixture, and keep the pinned refusal for a mutual block whose measure does not decrease.

## 4. What stays refused, and is the boundary

A term-family parameter (`f/1`), lambdas, `funext`, a function sort, quantification over a function
or a relation as an object, coinduction, an indexed family, a decision procedure beyond the five
primitives. Their fixtures stay (`tests/refusals/boundary_*.ledger`, the inline lambda/function-sort
test) and none changes.

## 5. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (deletions, additions,
statement changes, fixtures); `ledger rules` stays **38**; `primitives` 5; no axiom; `source:
lean:`/`from: lean:` none; audit 0 unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**N1** the `match` term → **N2** two carriers → **N3** mutual recursion with a measure → **N4** the
boundary and **N5** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a sort or signature shape is fine), and the effect measured. If an item resists, land the smaller
sound form (the `match` term on one scrutinee sort; two carriers via a declared two-parameter sort
instead of free `carrier` names; the measure check for one shared `Z` position before tuples) and
record the exact statement, the obstruction and the measurement in this file.

## N1 measured

**Landed: the `match` term on a declared sort.** `Term::Match(scrutinee, arms)` (`ast::MatchArm`)
is parsed in term position as `match t with | c(x…) => e | …`; `|` already separates arms and set
union, so an arm body is below the union level and a nested match in an arm is parenthesised. A
scrutinee's sort is read structurally by `Env::match_clauses`: a declared `data` sort's clauses, or
the built-in sequence's `nil`/`cons`. The kernel sorts the scrutinee, requires every constructor of
that sort named once with that constructor's field count, binds each field at its declared sort,
requires every arm at one result sort `S`, and gives the match sort `S`. It refuses a non-declared
scrutinee (`match reads Int, and Int is no declared sort`), an incomplete arm set (`match on Flag
writes 1 arm(s), and the declaration has 2 clauses`), a duplicate arm (`on is written twice, and one
constructor of Flag is one arm`), an arm at another sort (`match arms have one sort, and the arms are
Int and Flag`), a wrong field count and a duplicate binder. A match equation is definitional:
`reduce::term_with` applies `match cᵢ(a…) with | … | cᵢ(x…) => eᵢ | …` to `eᵢ[a…/x…]`, and
`Env::match_step` reads a declared or sequence constructor at the scrutinee. `function::check_arm`
collects the recursive-field binders a nested match introduces over an arm's recursive field, so a
recursion through a match on its own parameter is structural, as a fold's entry is. Every AST walk
(rename, canonical, substitution, replace, mentions, notations, unfold, defaulting, shadowing, the
primitive sort gate) carries the node.

**Emission.** A declared-sort match emits Lean's own `(match scrutinee with | Datatype.S.c b => body
| …)`; a `Seq` match emits `List.nil`/`List.cons`. `crates/certify/tests/data.rs` asserts the
emitted patterns and definitions, and its Lean test builds the fixture module under the pin.

**Fixture and refusals.** `tests/data/match_term.ledger` declares `data Toggle = off | on(Toggle)`,
`Flip` (a nested match in a definition arm), `Height` (a recursion through a match on a recursive
field), and the lemmas `Match_on_is_field`, `Flip_off`, `Height_on`; it checks `6 checked, 0
refused`, pinned by `crates/cli/tests/data.rs`. The four refusals are pinned in
`crates/cli/tests/refusals.rs`: `match_incomplete_arms`, `match_duplicate_arm`,
`match_arm_wrong_sort` and `match_over_int`.

**Counts unchanged (measured at `70a24126`).** `ledger check std/main.ledger`: **1348** declarations,
0 refused. `ledger report`: **1136** proved, 0 attributed. `rules`: **38**. `primitives`: **5**.
Audit: 0 unbacked. No `axiom`, no `source: lean:`/`from: lean:`. No `std/` file changed, no rule
added, no primitive added.

## N2 measured

**Landed: two carriers in one development.** `Env::declare_carrier` now binds a carrier whose name
is free, and accepts a name that is a parameter of a declared sort (the `A` and `B` of
`data Pair2(A, B)`, or the built-in `Seq`'s `A`) as a carrier binding; a name owned by another
declaration or declared twice is refused with `<name> is already a name, so it cannot be declared
as a carrier`. A carrier adds no trusted item (not an `opaque`, no axiom): the emitter writes it as
a type parameter, so one theorem is polymorphic in both (`theorem Same {α0 : Type} {α1 : Type}`).
The instantiation side was already per-parameter from K1 — `scheme::Instantiation` holds a bounded
map of all the signature's parameters and `function::match_formal` binds each carried name to its
own sort — and N2 exercises it with two carriers: a citation at `(Set Int, Int)` and at the swapped
`(Int, Set Int)` fixes each carrier independently, while an argument that leaves the second carrier
open refuses with `Both is declared over `B`, and no argument of this citation fixes it`, and an
argument contradicted on the first carrier while the second is fixed refuses with `Pair_same's
parameter y is declared A, and the argument is Int`. A two-parameter `data` also needed the
`inductive` binder fixed: `inductive Pair2 (A : Type) (B : Type)` (previously only the last binder
carried `: Type`).

**Fixture and refusals.** `tests/generic/two_carriers.ledger` binds free `carrier C`/`carrier D`
and `data Pair2(A, B)`'s `A`/`B`, states the relation `Tag(x : C, y : D)`, the lemma `Same` over
both carriers, and `Pair_id` over `Pair2(A, B)`, and cites them at `(Set Int, Int)` and at
`(Int, Set Int)`; it checks `17 checked, 0 refused`, pinned by
`crates/cli/tests/instantiation.rs::two_carriers_instantiate_independently`, and the emitted Lean
builds under the pin in `crates/certify/tests/data.rs::the_two_carrier_fixture_builds_in_lean`. The
refusals are pinned in `crates/cli/tests/refusals.rs`: `carrier_collides` (`Pair2 is already a
name...`), `carrier_twice` (`A is already a name...`), `two_carriers_undetermined`, and
`two_carriers_contradicts`.

**Counts unchanged (measured at `ab6a7a19`).** `ledger check std/main.ledger`: **1348** declarations,
0 refused. `ledger report`: **1136** proved, 0 attributed. `rules`: **38**. `primitives`: **5**.
Audit: 0 unbacked. No `axiom`, no `source: lean:`/`from: lean:`. No `std/` file changed, no rule
added, no primitive added.

## N3 measured

**Landed: mutual recursion with one shared decreasing measure.** A mutual block whose members state
`decreasing` now checks instead of being refused. Before registering the block,
`check::declare_function_group` requires every member to state the same measure — a member that
states none refuses with `B states no decreasing measure in a mutual block whose A states `k`, and a
mutual block states one shared measure`, and a member stating a different one refuses with `B states
the decreasing measure `(k, n)` in a mutual block whose A states `k`, and a mutual block states one
shared measure`; a mutual relation descent keeps a clear refusal. The kernel reads the block's stated
measure once and passes the block's member names to `function::decrease` as the recursive-call set.
The existing `Measure` walker (the `Z` measure, the declared-sort `Size(t)` path and the
lexicographic-tuple path, all unchanged) now checks a call to any block member against the caller's
arm's fields and value: for `decreasing k` every `B(m, k - 1)` / `A(m, k - 1)` must prove the
call's measure nonnegative and below the arm's, and for `decreasing (k, j)` the call must decrease at
the first differing position with earlier positions assumed equal. Structural mutual definitions
whose block states no measure keep their field-descent check (`function_mutual_non_structural` stays
refused), and `decreasing` still waives the structural descent only in favour of the measure check.

**Emission.** `mutual_function_text` writes Lean's `mutual … end`, and each measured member's
`function_text` writes its own `termination_by`/`decreasing_by` inside the block: `(k).toNat` with
`all_goals (first | omega | (rw [Int.toNat_lt_toNat (by omega)]; omega))`, and the tuple
`((k).toNat, (j).toNat)` with the `simp_wf`/`toNat` alternatives. Lean accepts both blocks under the
pin, and the fixture's equation lemmas build.

**Fixture and refusals.** `tests/refusals/function_mutual_measure.ledger` became
`tests/data/mutual_measure.ledger`: `A`/`B` over `Nat` with one shared `decreasing k` and guarded peer
calls `cond(0 < k, B(m, k - 1), 0)` / `cond(0 < k, A(m, k - 1), 0)`, and `C`/`D` over the tuple
`decreasing (k, j)` whose peer call keeps `k` and decreases `j` under `0 < j`; the equation lemmas
`A_zero`, `A_succ`, `C_zero`, `C_succ` cite the definitions. It checks `9 checked, 0 refused`, pinned
by `crates/cli/tests/functions.rs::a_mutual_block_with_one_shared_measure_checks`, emission by
`crates/certify/tests/data.rs::a_mutual_measure_block_emits_its_shared_termination`, and the Lean
build by `the_mutual_measure_fixture_builds_in_lean`. Three new pinned refusals replace the old pin
in `crates/cli/tests/refusals.rs`: `function_mutual_measure_nondecreasing` (peer call keeps `k`),
`function_mutual_measure_mismatch` (`decreasing k` beside `decreasing (k, n)`) and
`function_mutual_measure_missing` (one member states no measure).

**Counts unchanged (measured at `bd66e16e`).** `ledger check std/main.ledger`: **1348** declarations,
0 refused. `ledger report`: **1136** proved, 0 attributed. `rules`: **38**. `primitives`: **5**.
Audit: 0 unbacked. No `axiom`, no `source: lean:`/`from: lean:`. No `std/` file changed, no rule
added, no primitive added.

## Final tally (historical)

Superseded by `docs/plan/expressiveness-next7.md` §Final tally; the counts here are the same
1348 declarations, 1136 proved and 38 rules, measured at `bd66e16e` plus the N5 docs-only record (N5 changes no `std/` file and adds no
rule, primitive or Lean emission path): `ledger check std/main.ledger` is **1348** declarations, 0
refused; `ledger report std/main.ledger` ends `tree: 1136 proved, 0 attributed`; `ledger rules` lists
**38**; `ledger primitives` lists **5**; `ledger check --audit std/main.ledger` has **0** unbacked; no
`axiom`, no `source: lean:` and no `from: lean:`.

### The five items

| item | state | measured effect |
| --- | --- | --- |
| N1 | landed | the `match` term on a declared sort (or `Seq T`): `match t with \| C_c(x…) => e \| …`, every constructor named once, each field bound in its arm, one result sort `S` fixed by the arms. A match equation reduces definitionally (`match c_i(a…) with … \| c_i(x…) => e_i \| …` to `e_i[a…/x…]`), and a recursive call on a recursive-field binder a nested match introduces is structural. Emission is Lean's own `(match scrutinee with \| Datatype.S.c b => body \| …)`, with `List.nil`/`List.cons` for `Seq`. Fixture `tests/data/match_term.ledger` (`Toggle`, `Flip`, `Height`, `Match_on_is_field`, `Flip_off`, `Height_on`) checks `6 checked, 0 refused`, pinned by `crates/cli/tests/data.rs::a_match_term_checks_in_an_arm_a_statement_and_a_nested_match`; emission and Lean build by `a_match_term_emits_lean_match` and `the_match_term_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`: `match_incomplete_arms` (`match on Flag writes 1 arm(s), and the declaration has 2 clause(s)`), `match_duplicate_arm` (`on is written twice, and one constructor of Flag is one arm`), `match_arm_wrong_sort` (`match arms have one sort, and the arms are Int and Flag`) and `match_over_int` (`match reads Int, and Int is no declared sort`); a wrong field count and a duplicate binder are refused too. |
| N2 | landed | plural carriers: `carrier C` and `carrier D` bind free names, and a declared sort's parameters (`data Pair2(A, B)`) also bind as carriers; each carrier is independent per citation, and a name owned by another declaration or declared twice is refused. Each carrier adds no trusted item and is emitted as its own Lean type parameter (`theorem Same {α0 : Type} {α1 : Type}`), with `inductive Pair2 (A : Type) (B : Type)`. Fixture `tests/generic/two_carriers.ledger` (free `C`/`D`, `Pair2(A, B)`, `Tag`, `Same`, `Pair_id`, cited at `(Set Int, Int)` and swapped `(Int, Set Int)`) checks `17 checked, 0 refused`, pinned by `crates/cli/tests/instantiation.rs::two_carriers_instantiate_independently`; Lean build by `crates/certify/tests/data.rs::the_two_carrier_fixture_builds_in_lean`. Refusals pinned: `carrier_collides` (`Pair2 is already a name, so it cannot be declared as a carrier`), `carrier_twice` (`A is already a name, so it cannot be declared as a carrier`), `two_carriers_undetermined` (`Both is declared over `B`, and no argument of this citation fixes it`) and `two_carriers_contradicts` (`Pair_same's parameter y is declared A, and the argument is Int`). |
| N3 | landed | mutual recursion with one shared decreasing measure: every member states the same measure (a `Z` expression, declared-sort `Size(t)`, or lexicographic tuple), the kernel checks every peer call against the caller's arm's value and fields, and Lean gets `mutual … end` with each member's own `termination_by`/`decreasing_by` (`termination_by (k).toNat` with `all_goals (first \| omega \| (rw [Int.toNat_lt_toNat (by omega)]; omega))`, and `termination_by ((k).toNat, (j).toNat)` with `all_goals (first \| (simp_wf; omega) \| (simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega))`). `tests/refusals/function_mutual_measure.ledger` was removed and became `tests/data/mutual_measure.ledger` (`A`/`B` over `decreasing k`, `C`/`D` over `decreasing (k, j)`, lemmas `A_zero`, `A_succ`, `C_zero`, `C_succ`), which checks `9 checked, 0 refused`, pinned by `crates/cli/tests/functions.rs::a_mutual_block_with_one_shared_measure_checks`; emission and Lean build by `crates/certify/tests/data.rs::a_mutual_measure_block_emits_its_shared_termination` and `the_mutual_measure_fixture_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`: `function_mutual_measure_nondecreasing` (`A's call `B(m, k)` does not decrease the measure `k`: the kernel cannot prove `!(k < 0)` (the call's measure `k` is non-negative) and `k < k``), `function_mutual_measure_mismatch` (`B states the decreasing measure `(k, n)` in a mutual block whose A states `k`, and a mutual block states one shared measure`) and `function_mutual_measure_missing` (`B states no decreasing measure in a mutual block whose A states `k`, and a mutual block states one shared measure`); `function_mutual_non_structural` stays refused. |
| N4 | kept-refused, unchanged | the first-order boundary is unchanged: `tests/refusals/boundary_term_family.ledger` (`f is not a set`), `tests/refusals/boundary_funext.ledger` (`funext is not a lemma`), `tests/refusals/boundary_quantified_function.ledger` (`f is a Int, not a statement`) and `tests/refusals/boundary_quantified_relation.ledger` (`R is a Int, not a statement`) still refuse, and the inline lambda/function-sort test `crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` still requires parser exit 2 with `a declaration was expected`. |
| N5 | landed | this record: doc-only reconciliation of the counts, the stage labels, the shape claims and the earlier final-tally banner; no declaration, rule, primitive or `std/` statement moved. |

The arithmetic: **1348 + 0 = 1348** declarations and **1136 + 0 = 1136** proved, 0 attributed and 0
unbacked; this plan changes no `std/` file, so neither total moves. Rules stay **38**: no item turns
a rule into a definition — N1 adds a term former with reduction and structural recursion, N2 extends
carrier binding and per-parameter instantiation, N3 broadens the existing measure checker and mutual
emission, N4 keeps the boundary refused, and N5 only records. Primitives stay **5**.
