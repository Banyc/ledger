# Duplicate declarations and name collisions

Routed here by review passes rather than fixed in the train that found them: each
is a pre-existing defect outside that train's file scope. One authority per pin
means a second declaration of one statement is a defect even when the two agree,
because a change to either leaves the other stale.

Measured on `main` at `f2a8baf5`.

## Duplicate authorities

| declaration | sites | status |
| --- | --- | --- |
| `def Nonneg` | `std/int/division.ledger:3`, `std/int/induction.ledger:1`, `std/int/order.ledger:4` | open, blocked by a kernel defect |
| `lemma One_mul` | `std/int/factorization.ledger:165` (`a = 1 * a`), `std/int/rsa.ledger:93` (`1 * x = x`) | open |

`Nonneg` is one statement written twice identically and once with another bound
name. Three files import whichever copy their `use` names, so a change to one
home leaves the other two proving a different set.

Merging them is blocked by a def-unfold defect, not by the merge itself.
`std/int/order.ledger:43` writes `def All_products(n) = all y in Nonneg: n * y in Nonneg`,
so an imported `Nonneg` sits inside a def body. Once `division.ledger` imports
`induction.ledger`'s copy instead of declaring its own, `order.ledger` refuses at
`Product_nonneg`:

```
what the block assumes is `y in {n?1 in Z: 0 < n?1 || 0 = n?1}`, and the step
says `y in {n in Z: 0 < n || 0 = n}`
```

The unfold freshens the binder inside the def body and not in the step that
cites the def's expansion, so one set is written two ways. The fix is in
`crates/kernel` (def unfolding / binder freshening), then the three `Nonneg`
declarations collapse to one.

`One_mul` is one name for two statements. They are equal by commutativity, which
is why both pass, but a citation of `One_mul` says nothing about which orientation
it gets. One lemma with one orientation, cited by both files, is the fix.

## Name collisions that are not duplicates

| name | sites | reason it is safe |
| --- | --- | --- |
| `Pow_add_univ_zero`, `Pow_add_univ_step`, `Pow_mul_univ_zero`, `Pow_mul_univ_step` | `std/algebra/power.ledger:425,507,626,658`; `std/int/rsa.ledger:220,239,293,311` | `power`'s are over `PowG` and a group operation; `rsa`'s are over the integer `Pow`. Different statements, different sorts. |

Files in one tree cannot cite each other's same-named lemma by accident — a
citation resolves through `use` — so these are a readability cost, not a
soundness one. Renaming them is optional.

## Routed, not verified here

A review pass also reported uncited premises (a `given` never referenced in its
lemma's proof) as a general habit across `std/`. That is a separate class from a
duplicate authority: an uncited premise weakens a statement without duplicating
it. It is recorded because it needs a rule rather than a fix — whether `check`
should refuse a `given` that no step cites — and a rule change is its own train.
