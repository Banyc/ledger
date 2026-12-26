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
