# Duplicate declarations and name collisions

Routed here rather than fixed where it was found: each is a defect outside the
file scope of the change that met it. One authority per pin
means a second declaration of one statement is a defect even when the two agree,
because a change to either leaves the other stale.

Measured on `main`: `Pow_add_univ*` is in `std/int/valuation.ledger` and
`Pow_mul_univ*` in `std/int/rsa.ledger`, and `One_mul` is not in `rsa`.

## Duplicate authorities

| declaration | sites | status |
| --- | --- | --- |
| `def Nonneg` | `std/int/division.ledger:4`, `std/int/induction.ledger:1`, `std/int/order.ledger:5` | open, blocked by a kernel defect |
| `lemma One_mul` | `std/int/factorization.ledger:189` (`a = 1 * a`), `std/int/valuation.ledger:212` (`1 * x = x`) | open |
| `lemma Mul_cong_left`, `Mul_cong_right` | `std/int/ring.ledger:38,54`; `std/rational/ring.ledger:31,47`; `std/real/ring.ledger:32,48`; `std/complex/ring.ledger:35,51` | open: the `Rat` pair is the `Int` proof with `Z` replaced by `Rat`, and the `Real` and `Complex` pairs the same with `Real` and `Complex` |
| `lemma Product_zero` | `std/int/order.ledger:426` (`a * b = 0`), `std/rational/ring.ledger:480` (`Is_op(Rat_mul, x, y, 0/1)`), `std/real/ring.ledger:481` (`Is_op(Real_mul, x, y, q - q)`), `std/complex/ring.ledger:495` (`Is_op(Complex_mul, x, y, 0/1 i)`) | open: one fact in four spellings, so none cites another |

`Nonneg` is one statement written twice identically and once with another bound
name. Three files import whichever copy their `use` names, so a change to one
home leaves the other two proving a different set.

Merging them is blocked by a def-unfold defect, not by the merge itself.
`std/int/order.ledger:213` writes `def All_products(n) = all y in Nonneg: n * y in Nonneg`,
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

`Mul_cong_left`, `Rat_mul_cong_left`, `Real_mul_cong_left` and `Complex_mul_cong_left` are one proof
of one statement with the carrier replaced, and the eight declarations are four copies of it: the
proof quantifies over the carrier's set constant — `Z`, `Rat`, `Real` and `Complex` — and
instantiates at `a`. A citation of the `Int` pair at `Rat`, at `Real` or at `Complex` would be a proof
that `certify` refuses, so no copy is removable by an instantiation. The single-occurrence
replacement in `crates/kernel` landed, so a pair is `eq_refl` at `a * c = a * c` and one `eq_subst`
step, and the quantifier is what the rule no longer needs.

`Product_zero`, `Rat_zero_product`, `Real_zero_product` and `Complex_zero_product` state one fact
four ways — `a * b = 0`, `Is_op(Rat_mul, x, y, 0/1)`, `Is_op(Real_mul, x, y, q - q)` and
`Is_op(Complex_mul, x, y, 0/1 i)` — and each carrier's `<_>_mul_pre` is what equates its two
spellings, so a `Rat` citation of `Product_zero` would be a citation at another sort, which `certify`
refuses. One statement in one spelling at each carrier, each citing the other's relation law, is the
fix.

`One_mul` is one name for two statements. They are equal by commutativity, which
is why both pass, but a citation of `One_mul` says nothing about which orientation
it gets. One lemma with one orientation, cited by both files, is the fix.

## Name collisions that are not duplicates

| name | sites | reason it is safe |
| --- | --- | --- |
| `Pow_add_univ`, `Pow_add_univ_zero`, `Pow_add_univ_step` | `std/algebra/power.ledger:574,580,643`; `std/int/valuation.ledger:237,240,260` | `power`'s are over `PowG` and a group operation; `valuation`'s are over the integer `Pow`. Different statements, different sorts. |
| `Pow_mul_univ`, `Pow_mul_univ_zero`, `Pow_mul_univ_step` | `std/algebra/power.ledger:757,762,794`; `std/int/rsa.ledger:107,110,129` | the same split: `power`'s over `PowG`, `rsa`'s over the integer `Pow`. |

Files in one tree cannot cite each other's same-named lemma by accident — a
citation resolves through `use` — so these are a readability cost, not a
soundness one. Renaming them is optional.

## Routed, not verified here

Uncited premises (a `given` never referenced in its lemma's proof) are reported
across `std/`. That is a separate class from a duplicate authority: an uncited
premise weakens a statement without duplicating it. It needs a rule rather than a
fix — whether `check` should refuse a `given` that no step cites.

## Language-wide classes

| class | shape |
| --- | --- |
| binder shadowing | `given 1: k in Range(length(xs))` proving `all k in Z: nth(append(xs,ys),k,0) = nth(xs,k,0)` by `nth_append_left(1)` — false at `xs=[7]`, `ys=[9]`, `k=0` — is refused `k is in scope, and cannot also be bound`, as `tests/refusals/binder_shadows_a_parameter.ledger` pins. |
| missing fallback | `nth(xs, i)` and `the(x, F)` are refused by the parser with `` `nth(xs, i, d)` takes a sequence, an index and an explicit fallback `d` `` and `` `the(x, F, d)` takes a variable, a formula and an explicit fallback `d` ``; `nth(xs, i, d)` and `the(x, F, d)` take explicit fallback terms at every first-order sort, and no `Inhabited` instance or default derivation is emitted. |
| `power_set` as a term argument | `cons(power_set(A), xs)` passes `check` and emits `List.cons (𝒫 A) xs`: the emitter parenthesizes the argument, so Lean reads it at the list's element sort |
| unused cited premise | `comprehend_out(1, 2)` accepts a second premise the step never reads, as `nth_append_left(1, 2)` and `power_set_out(1, 2)` did before those two rules retired: open, and `docs/inventory/surface-gaps.md` carries it. |
