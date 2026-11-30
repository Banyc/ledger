# Inventory: the two corollaries of Bézout, and Euclid's lemma

`std/int/euclid.ledger` applies `std/int/gcd.ledger`'s Bézout theorem to the two textbook
corollaries: `gcd(a, b) = 1` iff `1` is a linear combination of `a` and `b`, and Euclid's lemma. No
primitive is added; the proofs use `some_elim`, `all_elim`, `eq_subst` and `ring`.

## Decisions

- The iff is two lemmas, not a connective: `Combination_of_coprime` and `Coprime_of_combination`.
- `Euclid` cites `Combination_of_coprime`, multiplies `1 = m*a + n*b` by `c`, substitutes `b*c = r*a`,
  and names `m*c + n*r` as the multiplier of `a`.
- `std/int/gcd.ledger`'s `Divides` binder is `k`, not `c`: `Is_gcd`'s universal binds `c`, and a
  nested `def` binding the same name made its instances unwritable (`c#0` has no surface spelling).
  The rename is alpha-equivalent; no statement changes.
- The general `def`-binder capture class is routed, not fixed here: a future `def` nested under a
  same-named binder reintroduces it.

## Items

| id | item | expected files |
| --- | --- | --- |
| G2 | the three lemmas and the module | `std/int/euclid.ledger` new, `std/int/mod.ledger`, `std/int/gcd.ledger`, `crates/cli/tests/{tree,renumber}.rs` |

## Status

- G2 landed: `std/int/euclid.ledger`, three declarations, `3 checked, 0 refused`;
  `check std/main.ledger` reaches the module and exits 0.
- `Divides`' binder renamed `c` to `k`; `gcd.ledger` still `12 checked, 0 refused`.
- Routed, not this item: a `def` whose binder name collides with an enclosing binder makes its
  instances unwritable; the rename is the local fix, not the class.
