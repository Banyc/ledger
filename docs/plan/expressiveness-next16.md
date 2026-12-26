# After the library: the two forms the library had to route around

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

Already working at the tip (so not gaps): `Id_refl(k) in Set(Id(A, k, k))`, `v in Set(Vec(A, n))`,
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
def Fin_of_nat {α : Type} (n : Datatype.Nat) : Datatype.Fin α (Datatype.Nat.succ n) :=
  match n with
  | Datatype.Nat.zero => (Datatype.Fin.fzero : Datatype.Fin α (Datatype.Nat.succ Datatype.Nat.zero))
  | Datatype.Nat.succ k => Datatype.Fin.fsucc ((Fin_of_nat k : Datatype.Fin α (Datatype.Nat.succ k)))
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
(1383 / 1155 at `dea9e972`) and after with the arithmetic, the fixtures and refusals, the library
map in `docs/shape.md`; every count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equals the
binary; the full certify profile (`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile
certify --run-ignored only`) is run to completion at the tip and recorded.

## Order and acceptance

**Y1** the dependent match (`Fin_of_nat`) → **Y2** the set constant of a parameterised indexed sort
and the restored `Id(A, x, y)` → **Y3** the boundary → **Y4** the record and the release gate.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, the emitted Lean
builds under the pin, existing statements are unchanged, and any law that resists is recorded with
its exact statement and obstruction rather than weakened.
