# After the language is complete: the first-order library on the new forms

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed the last language surface gaps (a numeral at a
declared-sort index, a sort alias). Probing the tip binary for this plan found that the **language**
now accepts every first-order shape the plan series named, and that the **library** uses none of
the new ones:

- `std/` has four `data` declarations — `Nat`, `List(A)`, `Tree(A)`, `ModPoint` — all plain
  parameterised sorts; no indexed family, no `Fin`, no value parameter, no `sort` alias, no `let`,
  no container-indexed inductive appears anywhere in `std/`;
- at the same time the tip accepts (checked in probes): `data Table(A, n : Nat) = table(Seq (Fin(A,
  n)))`, `data Pair2(A, n : Nat) = pair2(Fin(A, n), Vec(A, n))`, a field at a nested numeral index
  `Fin(A, Nat_succ(Nat_succ(Nat_zero)))`, `fold` over an indexed `Vec`, a relation at two indexed
  columns `Step(n : Nat, v : Vec(A, n), w : Vec(A, n))`, and a relation over `Vec(A, 3)`.

So the first-order surface is complete for the boundary this line has settled (a function sort,
lambdas, `funext`, a term-family parameter, quantification over a function or a relation; a
sort/type index; coinduction; a `Set` field; a propositional index equality between sorts; a
decision beyond the five primitives). What remains to *complete* the expressiveness is that a real
library is carried by the new forms: the indexed family, the fresh index variable (`Fin`), the
equality family, the value parameter, `let` and the sort alias are exercised in `std/` by proofs the
tree checks and Lean builds. This is the acceptance evidence that the forms are enough, not just
accepted.

## 1. An indexed-family library: `Vec` and `Fin` in `std/`

Add `std/data/vec.ledger` over `std/data/nat.ledger`'s `Nat`: the indexed family `Vec(A, n : Nat)`
(`vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)`) and `Fin(A, n : Nat)` (`fzero at n
= Nat_succ(k) | fsucc(Fin(A, k)) at n = Nat_succ(k)` — the fresh index variable), with:

- the fibre induction principle (`Vec_induction`, `Fin_induction` as lemmas by `data_induction`),
  `data_inj`/`data_disjoint` uses (`Vec_cons_inj`, `Vec_apart`, `Fin_succ_inj`, `Fin_apart`);
- `Fin_to_nat`, `Head` at `Nat_succ(k)` (the `absurd` arm), `Vec_append(A, m, n, v : Vec(A, m), w :
  Vec(A, n)) : Vec(A, m + n)` by structural recursion on `v` (the index arithmetic at the fibre),
  `Vec_map`, `Vec_reverse`/`Vec_length` at the index, and `Fin`'s enumeration (`Fin_of_nat` or a
  `Fin`-to-`Fin` successor) — the proofs using only the existing rules (arithmetic, `data_induction`,
  `absurd`, `match`, `fold`), no new rule;
- every declaration checks (`ledger check std/main.ledger` 0 refused), the emitted Lean builds under
  the pin, and the library is included from `std/main.ledger` (with the counts updated).

If a law needs a language form that is still refused, record the exact statement and obstruction in
this file (§4) instead of weakening it.

## 2. The equality family and the surface forms in `std/`

Add `std/data/id.ledger`: the equality family `Id(A, x : Nat, y : Nat) = refl at x = y` with its
induction principle and the equality laws as lemmas over it (`Id_symm`, `Id_trans`, `Id_subst`, and
`Id_principle` as a lemma), showing the identity family carries equality; and use the remaining new
forms in a `std/` file where they simplify a definition or proof, each with a lemma of its own:
a **value parameter** (`data Tagged(x : Int) = tagged` or a fibre-parameterised sort in
`std/data/vec.ledger`), a **`sort` alias** for a fibre (`sort Vec3(A) = Vec(A, 3)` or the `Numeral`/
`Vector` fibre), and a **`let`** in one definition or proof step of the library. The forms must
appear in `std/`, not only in `tests/`, and every declaration checks and builds.

## 3. The boundary, and the record

The boundary stays refused with its fixtures (sort/type index, `Set` field, non-container nested
field, sort-index equality, coinduction, decision beyond the five primitives, and the first-order
boundary: term-family parameter, lambdas, `funext`, function sort, quantified functions/relations);
no boundary form becomes writable and `ledger rules` stays **38** (`primitives` 5, no axiom, no
`source: lean:`/`from: lean:`).

The record: `docs/plan/expressiveness-next15.md` states each item's landed / reduced / kept outcome
with its measured effect — the new `std/` declarations, the declaration and proved counts before and
after (the arithmetic named), the fixtures and refusals, the library map in `docs/shape.md`, every
count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equal to the binary; the release gate
run at the tip (this plan moves `std/` and the emitter path, so the full certify profile runs).

## Order and acceptance

**X1** the `Vec`/`Fin` library → **X2** the equality family and the surface forms in `std/` →
**X3** the boundary → **X4** the record.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, `ledger report`
records the proved count, `check --audit` 0 unbacked, and the emitted Lean builds under the pin
(`LEDGER_LEAN=… cargo nextest run --profile certify --run-ignored only` at the tip). Nothing in
`std/` is weakened; existing statements are unchanged. If a law resists with the current rules, land
the provable part, record the exact statement and the refused form or missing rule in this file, and
report it rather than weakening it.
