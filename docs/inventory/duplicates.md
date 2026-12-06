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
| `lemma Mul_cong_left`, `Mul_cong_right` | `std/int/ring.ledger:38,54`; `std/rational/ring.ledger:31,47`; `std/real/ring.ledger:32,48` | open: the `Rat` pair is the `Int` proof with `Z` replaced by `Rat`, and the `Real` pair the same with `Real` |
| `lemma Product_zero` | `std/int/order.ledger:256` (`a * b = 0`), `std/rational/ring.ledger:480` (`Is_op(Rat_mul, x, y, 0/1)`), `std/real/ring.ledger:481` (`Is_op(Real_mul, x, y, q - q)`), `std/complex/ring.ledger:495` (`Is_op(Complex_mul, x, y, 0/1 i)`) | open: one fact in four spellings, so none cites another |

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

`Mul_cong_left`, `Rat_mul_cong_left`, `Real_mul_cong_left` and `Complex_mul_cong_left` are one proof
of one statement with the carrier replaced, and the eight declarations are four copies of it:
`eq_subst` replaces every occurrence of the equal term, so the proof needs a quantifier over the
carrier's set constant to reach a variable of its own, and `Z`, `Rat`, `Real` and `Complex` are four
such constants. A citation of the `Int` pair at `Rat`, at `Real` or at `Complex` would be a proof that
`certify` refuses, so no copy is removable by an instantiation: the fix is a single-occurrence
replacement in `crates/kernel`, then one pair at each carrier's own proof.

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

## Routed by the guarded-`nth` review pass

Four pre-existing classes, each reproduced without that train's rules. They are
language-wide, so each is its own train rather than a fix in the pass that found it.

| class | shape |
| --- | --- |
| binder shadowing | `check` accepts `given 1: k in Range(length(xs))` proving `all k in Z: nth(append(xs,ys),k) = nth(xs,k)` by `nth_append_left(1)` — false at `xs=[7]`, `ys=[9]`, `k=0`. The elaborator refuses a binder shadowing an env name, not one shadowing a parameter or an outer binder. Lean refuses it (`omega` counterexample). |
| no `Inhabited` | `nth` at `Seq Any` or a carrier's sequence passes `check`; Lean cannot synthesize `Inhabited Any`, so `certify` refuses. |
| `power_set` as a term argument | `cons(power_set(A), xs) = cons(power_set(A), xs)` by `eq_refl` passes `check`; the emitter writes `List.cons 𝒫 A xs` and Lean rejects the statement. Emitter precedence gap. |
| unused cited premise | `nth_append_left(1, 2)` and `power_set_out(1, 2)` accept a premise the step never reads. |

The first is the sharpest: `check` is the pre-filter and `certify` the release
authority, so a statement `check` accepts and Lean refuses is exactly the class the
two-backend design exists to catch — but a proof may be built on it before the
release gate runs.
