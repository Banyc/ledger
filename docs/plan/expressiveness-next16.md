# After the library: the two forms the library had to route around

> Historical tally: the counts in this file are those at the end of next16 (1388 declarations, 1159
> proved, 38 rules), superseded by `docs/plan/expressiveness-next17.md` §Final tally (1404
> declarations, 1168 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan put the indexed `Vec`/`Fin` library, the equality family
`Id`, a value parameter, a sort alias and a `let` in `std/`. Building that library measured two
forms it could not write, and recorded them:

- **a match on a value does not refine the result sort** — `def Fin_of_nat(n : Nat) : Fin(A,
  Nat_succ(n)) = match n with | zero => Fin_fzero | succ(k) => Fin_fsucc(Fin_of_nat(k))` refuses
  with `succ's arm is a Fin[Nat_succ(Nat_succ(n))], and Fin_of_nat's result is Fin[Nat_succ(n)]`:
  the arm's pattern `succ(k)` does not replace `n` in the function's result sort, so the
  enumeration `Fin_of_nat` (`std/data/vec.ledger` had to land `Fin_succ` instead) is unwritable;
- **the set constant of a parameterised indexed sort is written wrong** — `std/data/id.ledger`
  had to be the parameterless `Id(x : Nat, y : Nat)` because `data Id(A, x : Nat, y : Nat) = refl
  at x = y` with `lemma t(k : Nat): all v in Id(A, k, k): …` (or `Id_refl(k) in Id(A, k, k)`)
  refuses `Id is applied to 2 argument(s), and it takes 1`: the set constant of a sort applied to a
  parameter and indices passes the index arguments to a name whose arity is the parameter count, so
  a membership over a parameterised indexed sort (`Id(A, x, y)`, and a `all v in Vec(A, n)`) is
  wrong — while `Id_refl(k) in Set(Id(A, k, k))` (the explicit set constant) checks.

Already working at the baseline `25c9c012` (so not gaps): `Id_refl(k) in Set(Id(A, k, k))`, `v in Set(Vec(A, n))`,
the parameterless `Id(x, y)` with its laws, `Vec`/`Fin` laws, `Fin_succ`, `Vec_append` at `Add(m,
n)`.

## 1. A match that refines the result sort (dependent match)

Let a `match` on a value of a declared sort refine occurrences of the scrutinee variable in the
result sort — in the arm for `zero` the scrutinee is `zero`, in the arm for `succ(k)` it is
`succ(k)` (and `k` is bound), so `def Fin_of_nat(n : Nat) : Fin(A, Nat_succ(n)) = match n with |
zero => Fin_fzero | succ(k) => Fin_fsucc(Fin_of_nat(k))` checks; more generally a function or
definition whose result sort mentions a parameter `n` matched on `Nat` (or another declared sort)
instantiates the result sort per arm with the pattern's term. The kernel substitutes the arm's
pattern for the scrutinee in the result sort (and in any statement the match appears in, e.g. a
lemma's `match` term), and the emitted Lean is Lean's dependent `match … with` (the motor/motive
form Lean accepts) or the recursor application at the motive `fun n => …`, building under the pin;
a structural recursion on `n` through the match is accepted (the `Fin_of_nat` recursion descends
`Nat`); an arm whose result sort the pattern does not determine is refused with a pinned message.
`tests/data/fin_of_nat.ledger` / an extension of the library: `Fin_of_nat` with its laws
(`Fin_of_nat_zero`, `Fin_of_nat_succ`, `Fin_of_nat_to_nat`), the library `std/data/vec.ledger`
gains `Fin_of_nat` with its lemmas, and the refused fixture/reason recorded.

## Y1 measured

**Measured at `f2536281`.**

**Landed.** The dependent match is one mechanism, not a name branch: `crates/kernel/src/check.rs`
(`arms_at_the_result`) adds the arm's pattern term as a refinement of the matched parameter variable
on the file's `Sorts` while the arm is read, so the result sort's index terms substitute the pattern
(`Fin(A, Nat_succ(Nat_zero))` in the `zero` arm, `Fin(A, Nat_succ(Nat_succ(k)))` in the `succ(k)`
arm), and the structural recursion descends `k`. `crates/kernel/src/env.rs` (`sort_of` with a
`Match` term) generalizes each arm's sort back over its pattern to a common result family — the
match term's sort — so a match in a lemma statement, a nested match and a definition's arm read the
same family; a value parameter's signature name is substituted by its argument term in a
definition's result sort (`function::Signature::names` and `env::sort_of` on a definition call), so
the recursive call at `k` is `Fin(A, Nat_succ(k))`. Two refusals are pinned with exact messages:
`match on Nat_succ(k) refines the result sort, and the scrutinee is no variable`
(`tests/refusals/dependent_match_scrutinee.ledger`) and `the fsucc arm of match on Fin has sort
Fin[Nat_succ(Fin_to_nat(xs))], and its pattern Fin_fsucc(xs) does not determine the result sort: xs
stands outside the pattern` (`tests/refusals/dependent_match_pattern.ledger`), both in
`crates/cli/tests/refusals.rs`.

**Library.** `std/data/vec.ledger` gains 4 declarations (`def Fin_of_nat` and the proved laws
`Fin_of_nat_zero`, `Fin_of_nat_succ`, `Fin_of_nat_to_nat` with statements
`Fin_of_nat(Nat_zero) = Fin_fzero`,
`Fin_of_nat(Nat_succ(k)) = Fin_fsucc(Fin_of_nat(k))`,
`Fin_to_nat(Fin_of_nat(n)) = n`), taking it from 27 to 31 checked; `check std/main.ledger` is **1387
declarations / 0 refused** (1383 + 4), `report` **1158 proved / 0 attributed** (1155 + 3), `rules`
38 and `primitives` 5 unchanged, `check --audit` 0 unbacked, no `axiom` and no `source:`/`from:
lean:`. The fixture `tests/data/dependent_match.ledger` states `Nat`, `Fin`, `Fin_to_nat`,
`Fin_of_nat`, its three laws and `Match_statement` (a match term in a statement at
`Fin(A, Nat_succ(n))`), **8 checked / 0 refused**, pinned in `crates/cli/tests/data.rs` and in
`crates/certify/tests/data.rs` with its Lean build.

**Emission.** Lean's dependent match with the refined motive: the fixture emits

```lean
def Fin_of_nat {α1 : Type} (n : Datatype.Nat) : Datatype.Fin α1 (Datatype.Nat.succ n) :=
  match n with
  | Datatype.Nat.zero => (Datatype.Fin.fzero : Datatype.Fin α1 (Datatype.Nat.succ Datatype.Nat.zero))
  | Datatype.Nat.succ k => Datatype.Fin.fsucc ((Fin_of_nat k : Datatype.Fin α1 (Datatype.Nat.succ k)))
```

and a statement's match term emits `(match n with | … : Datatype.Fin α (Datatype.Nat.succ n))`;
an indexed constructor or function application ascribes its result sort when every index variable it
writes is a bound Lean name, so no synthetic index binder escapes (`sort_bound` in
`crates/certify/src/translate.rs`). `ledger certify std/main.ledger` exits 0 under the pin, and the
certify-profile Lean tests for `fin` and `dependent_match` pass.

## 2. The set constant of a parameterised indexed sort

Fix the set constant of a sort applied to its sort parameters and indices so a membership over it
is written as the sort itself: `all v in Id(A, x, y): …`, `Id_refl(k) in Id(A, k, k)`, `all v in
Vec(A, n): …` — the sort constant is the sort at its declarations' parameters and the given index
(what `Set(Id(A, k, k))` already writes); the kernel normalizes the bare sort and `Set(sort)` to
one form so `z_in`, `all … in`, `some … in` and `comprehend` accept either, and the emitted Lean
writes the set at the parameterised indexed sort the pin accepts. Then restore the recorded X2
reduction: `std/data/id.ledger` declares the carrier-parameterised `Id(A, x : Nat, y : Nat) = refl
at x = y` with the same laws (`Id_principle`, `Id_symm`, `Id_trans`, `Id_subst`, `Id_let`) and the
membership lemmas at `Id(A, k, k)`, where the parameterless form was a workaround. A sort with an
unsorted parameter or an index the constant cannot write is refused with a pinned message.
`tests/data/id_parameterised.ledger` (or the restored `std/data/id.ledger`) pinned in the CLI and
certify tests with a Lean build.

## Y2 measured

**Measured at `134d2174`.**

**Landed.** `crates/kernel/src/env.rs` writes an indexed sort's set constant at the declaration's
sort parameters and the given index (`sort_name_of` receives the declared parameters, so
`Sort::Indexed(Vec, terms)` writes `Vec(A, …)` instead of an unparameterised `Vec(…)`); the kernel
normalizes `Set(sort)` to the bare set constant for a row, carrier, sequence or parameterised
indexed sort (`is_set_constant_term` in `unfold_term`), so `z_in`, `all … in`, `some … in` and
comprehension accept either spelling. `Term::Call` of a declared sort validates its sort-parameter
prefix and its full arity on both the unfold and sort paths. `scheme.rs` threads the declared
parameters through instantiated sorts. No rule or primitive changed: `rules` **38**, `primitives`
5, no `axiom`, no `source: lean:`/`from: lean:`. The emitted Lean of the bare membership
`Id_refl(k) in Id(A, k, k)` and of `Id_refl(k) in Set(Id(A, k, k))` is the one set form
`(Set.univ : Set (Datatype.Id α (k) (k)))`, and `all v in Vec(A, n)` emits
`(Set.univ : Set (Datatype.Vec α (n)))`.

**Restored X2 reduction.** `std/data/id.ledger` again declares the carrier-parameterised
`data Id(A, x : Nat, y : Nat) = refl at x = y` (8 declarations, unchanged names): `Id_principle`,
`Symm`, `Id_symm`, `Id_trans`, `Id_subst`, `Id_let`, with every statement rewritten from
`Id(x, y)`/`Id(y, x)`/`Id(k, z)` to `Id(A, x, y)` and `Id_refl(k) in Id(A, k, k)` by `z_in`.
`std/data/vec.ledger` adds `Vec_vnil_member` (`Vec_vnil in Vec(A, Nat_zero)` by `z_in`), taking it
from 31 to 32 checked declarations.

**Counts.** `std/main.ledger` stays 61 files, **1388 declarations / 0 refused** (1387 + 1
`Vec_vnil_member`; `std/data/id.ledger` stays 8, `std/data/vec.ledger` 31 -> 32), `report` **1159
proved / 0 attributed** (1158 + 1), `rules` 38, `primitives` 5, `check --audit` 0 unbacked. Pinned
in `crates/cli/tests/tree.rs`, `README.md`, `docs/shape.md`, `docs/analysis/lean-minimality.md` and
`docs/plan/{finite,expressiveness}.md`.

**Fixture and refusals.** `tests/data/id_parameterised.ledger` states `Id(A, x, y)` with
`Id_principle`, `Symm`, `Id_symm`, `Trans`, `Id_trans`, `Id_subst`, `Id_let`, the membership lemmas
`Id_refl_member`, `Id_refl_member_set`, `Id_some`, `Id_comprehend`, and `Vec`/`Fin` memberships
`Vec_member`, `Vec_vnil_member`, `Fin_member`, `Fin_some` (**19 checked / 0 refused**), pinned in
`crates/cli/tests/data.rs` and in `crates/certify/tests/data.rs` with emission assertions and an
ignored Lean build test. Four refusals pinned in `crates/cli/tests/refusals.rs` with exact text:
`tests/refusals/set_constant_parameter.ledger` (``Id is applied to `B`, and Id's parameter A is
written for the declaration's own``), `set_constant_index.ledger` (``Id's index component 0 `n` is
Int, and an indexed family's index is Nat``), `set_constant_arity.ledger` (`Id is applied to 2
argument(s), and it takes 3`), and `set_constant_value_parameter.ledger` (``Tag's value parameter 0
`Nat_zero` is Nat, and a value parameter is Int``).

## 3. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field, a
propositional index equality between sorts, coinduction, a decision beyond the five primitives, and
the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a function
sort, quantification over a function or a relation. Their fixtures stay and none becomes writable.
`ledger rules` stays **38**, `primitives` 5, no axiom, no `source: lean:`/`from: lean:`; existing
`std/` statements are unchanged (the `Id` restoration keeps every law as a lemma name).

## 4. The record

`docs/plan/expressiveness-next16.md` states each item's landed / reduced / kept outcome with its
measured effect — the new/changed `std/` declarations, the declaration and proved counts before
(1383 / 1155 at `25c9c012`) and after with the arithmetic, the fixtures and refusals, the library
map in `docs/shape.md`; every count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equals the
binary; the full certify profile (`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile
certify --run-ignored only`) is run to completion at the tip by the coordinator after this record
and recorded.

## Order and acceptance

**Y1** the dependent match (`Fin_of_nat`) → **Y2** the set constant of a parameterised indexed sort
and the restored `Id(A, x, y)` → **Y3** the boundary → **Y4** the record and the release gate.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, the emitted Lean
builds under the pin, existing statements are unchanged, and any law that resists is recorded with
its exact statement and obstruction rather than weakened.
## Final tally

**Measured at the Y4 record tree (the tree of `134d2174` plus this docs-only record).** `ledger
rules` prints **38** rules — the same 38 before and after: no rule was retired or added, because Y1's
dependent match is elaboration of an existing `match` in `crates/kernel/src/{check,env}.rs` and the
emitter, and Y2's set constant is normalization of an existing sort in `crates/kernel/src/{env,
datatype,scheme}.rs`; the closed rule enum did not move. `ledger primitives` prints **5**
(`arith`, `rat_arith`, `ring`, `nlinarith`, `well_ordering`). `ledger check std/main.ledger` checks
**1388 declarations, 0 refused** across its **61 files**, `ledger report std/main.ledger` ends `tree:
1159 proved, 0 attributed`, and `ledger check --audit std/main.ledger` exits 0 with **0 `unbacked`**
lines; no `axiom`, no `source: lean:`/`from: lean:`.

Stage measurements: **Y1 at `f2536281`** measured 1387 declarations / 0 refused, 1158 proved / 0
attributed, 61 files, 38 rules, 5 primitives, 0 unbacked; **Y2 at `134d2174`** measured 1388 / 0
refused, 1159 proved / 0 attributed, 61 files, 38 rules, 5 primitives, 0 unbacked. Baseline at
**`25c9c012`**: 1383 declarations, 1155 proved, 61 files, 38 rules, 5 primitives, 0 unbacked.
Arithmetic: **1383 + 4 = 1387** declarations and **1155 + 3 = 1158** proved at Y1; **1387 + 1 =
1388** declarations and **1158 + 1 = 1159** proved at Y2. **Certify: run** at the tip — the Y4 record
commit itself is docs-only, but the full certify profile at the tip exposed a dependent-match
ascription defect in `crates/certify/src/translate.rs`: first **`4c24bef3`** gated the `Term::Match`
result ascription on `sort_bound(&at)` so `dependent_pair`'s synthetic index binder `k` is not
written into Lean (`the_dependent_pair_builds_in_lean`), and then **`175eda84`** restored the
ascription for a statement, where free variables are theorem parameters
(`!self.in_function || self.sort_bound(&at)`), so `Match_statement` keeps its dependent motive
(`the_dependent_match_builds_in_lean`); both Lean tests pass under the pin.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at the tree of
`175eda84`: **77 tests run, 77 passed, 595 skipped** (wall 3717 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`, `certify::data
the_dependent_pair_builds_in_lean`, `certify::data the_dependent_match_builds_in_lean`, and the
full pointer-set and relation Lean tests. Alongside it at the tip: `cargo fmt --all` 0,
`cargo clippy --workspace --all-targets -- -D warnings` 0, `cargo nextest run --test-threads 50`
595 passed (190 s), `ledger rules` 38, `ledger primitives` 5, `ledger check std/main.ledger` 1388
checked / 0 refused across 61 files, `ledger report` 1159 proved / 0 attributed, `ledger check
--audit` 0 unbacked, `ax comments .` 0, `ax gate` 0, and `ledger certify std/main.ledger` exit 0.

### Y1 — the dependent match: landed

**Surface as written.** `def Fin_of_nat(n : Nat) : Fin(A, Nat_succ(n)) = match n with | zero =>
Fin_fzero | succ(k) => Fin_fsucc(Fin_of_nat(k))` checks; the match on the scrutinee variable `n`
refines `n` to each arm's pattern in the definition's result sort, in a match term in a statement
and in nested matches, and the recursive call descends `k` structurally. The emitted Lean of
`Fin_of_nat` (the fixture `tests/data/dependent_match.ledger`; verified with `ledger certify
--emit-lean`) is:

```lean
def Fin_of_nat {α1 : Type} (n : Datatype.Nat) : Datatype.Fin α1 (Datatype.Nat.succ n) :=
  match n with
  | Datatype.Nat.zero => (Datatype.Fin.fzero : Datatype.Fin α1 (Datatype.Nat.succ Datatype.Nat.zero))
  | Datatype.Nat.succ k => Datatype.Fin.fsucc ((Fin_of_nat k : Datatype.Fin α1 (Datatype.Nat.succ k)))
```

**`std/` declarations.** `std/data/vec.ledger` gains 4 declarations: `def Fin_of_nat` and the three
proved laws `Fin_of_nat_zero` (`Fin_of_nat(Nat_zero) = Fin_fzero`), `Fin_of_nat_succ`
(`Fin_of_nat(Nat_succ(k)) = Fin_fsucc(Fin_of_nat(k))`) and `Fin_of_nat_to_nat`
(`Fin_to_nat(Fin_of_nat(n)) = n`), taking it from 27 to 31 checked. **Fixture.**
`tests/data/dependent_match.ledger` (the objective's `fin_of_nat` fixture landed under this name)
declares `Nat`, `Fin`, `Fin_to_nat`, `Fin_of_nat`, its three laws and `Match_statement`; it checks
**8 checked, 0 refused**, pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs`
(emission and ignored Lean build). **Refusals** (both exit 1 at the tip, exact text from
`crates/cli/tests/refusals.rs`): `dependent_match_scrutinee` — `match on Nat_succ(k) refines the
result sort, and the scrutinee is no variable`; `dependent_match_pattern` — `the fsucc arm of match
on Fin has sort Fin[Nat_succ(Fin_to_nat(xs))], and its pattern Fin_fsucc(xs) does not determine the
result sort: xs stands outside the pattern`. No part of Y1 was reduced or kept out.

### Y2 — the set constant of a parameterised indexed sort: landed (X2 restored)

**Surface as written.** The set constant of a parameterised indexed sort is the sort at its
declaration's sort parameters and the given index: `all v in Id(A, x, y)`, `some v in Id(A, k, k)`,
`Id_refl(k) in Id(A, k, k)`, `Id_refl(k) in Set(Id(A, k, k))`, `all v in Vec(A, n)`, `all v in
Fin(A, n)` and comprehension all check, and the bare sort and `Set(sort)` normalize to one kernel
form. The emitted Lean of the bare-sort membership `Id_refl(k) in Id(A, k, k)` (and of the same
statement written `Set(Id(A, k, k))`) is one set form,
`(Set.univ : Set (Datatype.Id α (k) (k)))`, and `all v in Vec(A, n)` emits `(Set.univ : Set
(Datatype.Vec α (n)))`. **Restored X2.** `std/data/id.ledger` again declares the carrier-parameterised
`data Id(A, x : Nat, y : Nat) = refl at x = y` with the same 8 declarations and names: `Id_principle`,
`Symm`, `Id_symm`, `Trans`, `Id_trans`, `Id_subst`, `Id_let` plus the data sort. Every statement
moved from `Id(x, y)`/`Id(y, x)`/`Id(k, z)` to `Id(A, x, y)`/`Id(A, y, x)`/`Id(A, k, z)`: the moved
statements are `Id_principle`'s conclusion and step, `Symm`'s argument and result, `Id_symm`'s
conclusion and proof steps, `Trans`'s arguments and result, `Id_trans`'s conclusion and proof
steps, `Id_subst`'s value binder and `all w in Id(A, x, y)`/`v in Id(A, x, y)` steps, and `Id_let`'s
value binder; the constructor membership is `Id_refl(k) in Id(A, k, k)` by `z_in`.
**`std/` declaration.** `std/data/vec.ledger` adds `Vec_vnil_member` (`Vec_vnil in Vec(A,
Nat_zero)` by `z_in`), taking it from 31 to 32 checked. **Fixture.**
`tests/data/id_parameterised.ledger` declares `Id(A, x, y)` with `Id_principle`, `Symm`, `Id_symm`,
`Trans`, `Id_trans`, `Id_subst`, `Id_let`, `Id_refl_member`, `Id_refl_member_set`, `Id_some`,
`Id_comprehend`, `Vec_member`, `Vec_vnil_member`, `Fin_member`, `Fin_some`; it checks **19 checked,
0 refused**, pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` (emission and
ignored Lean build). **Refusals** (each exits 1 at the tip, exact text from
`crates/cli/tests/refusals.rs`): `set_constant_parameter` — ``Id is applied to `B`, and Id's
parameter A is written for the declaration's own``; `set_constant_index` — ``Id's index component 0
`n` is Int, and an indexed family's index is Nat``; `set_constant_arity` — `Id is applied to 2
argument(s), and it takes 3`; `set_constant_value_parameter` — ``Tag's value parameter 0 `Nat_zero`
is Nat, and a value parameter is Int``. No part of Y2 was reduced or kept out.

### Y3 — the boundary: kept, verified refusing

Each pinned boundary fixture exits 1 at the tip with its exact message: `boundary_term_family` (`f
is not a set`), `boundary_quantified_relation` (`R is a Int, not a statement`),
`boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext` (`funext is not a
lemma`), `data_field_set` (`bad's field writes Set Bad(A) and Set Bad(A) is no container the
elimination descends into: a nested field is the declared sort under `Seq` steps or a declared
one-parameter data container`), `data_field_non_container` (`bad's field writes Pair(Bad(A)) and
Pair(Bad(A)) is Pair applied to the declared sort, and Pair is no declared container the
elimination descends into: a nested field is the declared sort under `Seq` steps or a declared
one-parameter data container`), `data_index_sort` (`Bad's index n is written at Seq Int, and an
indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope`) and
`data_indexed_family` (`step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a
parameter varies between the declaration and its recursive field`). The Y1 and Y2 refusals above all
refuse too; the inline lambda/function-sort test
`crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` is present (parser exit
2, `a declaration was expected`). Coinduction and a propositional index equality between sorts have
no surface form, and no decision beyond the five primitives was added. Nothing becomes writable and
no `std/` statement is weakened.

### Y4 — the final record: landed

This docs-only change re-measured the tip with the binary (`38` rules, `5` primitives, `1388`
declarations / `0` refused across `61` files, `1159` proved / `0` attributed, `0` unbacked),
labelled the Y1 and Y2 stage measurements with their commits (`f2536281`, `134d2174`), corrected
`docs/shape.md`'s dependent-match emitted form, its library map for `std/data/mod.ledger` and its
eight data sorts, verified every per-file `N checked` claim in `README.md`, `docs/` and
`crates/cli/tests/tree.rs` against `ledger check std/main.ledger` (summing to 1388, 0 refused),
and bannered `docs/plan/expressiveness-next15.md` historical pointing at this tally. Counts stay
**38 / 5 / 1388 / 1159 / 0 unbacked** across **61 files**. **Certify: run** at the tip — the
ascription-gate fixes `4c24bef3` and `175eda84` are recorded in the tally above, and the full
certify profile passed **77/77** at the tree of `175eda84` (wall 3717 s, exit 0).
