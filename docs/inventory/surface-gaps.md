# Gaps the sort-and-pin rounds routed

Each was found while landing a train and left out of it because the fix is
language-wide. Measured at `main` when the entry was written.

## Kernel and emitter

| gap | shape | consequence |
| --- | --- | --- |
| no `product` congruence | nothing carries `xs = ys` to `product(xs) = product(ys)`; `gfold_equal` is the group fold, and `product`'s only rule is `product_repeat_succ` under its guard | `Pow(a,k) = 1` at `k <= 0` is unprovable, so no valuation's exponent can be shown non-negative — this is what keeps `Gcd_exponents`/`Lcm_exponents` pinned |
| `nil` at an open sort | a statement that normalizes to `nil` where the element sort is unsolved is emitted as bare `[]`, and Lean refuses it (`append(nil,nil) = nil` reproduces it with no `repeat` involved) | an emitter/elaboration mismatch, not a rule bug; the statement checks in `check` and fails in `certify` |
| no binder-shadowing refusal | `check` refuses a binder shadowing an *env* name, not one shadowing a parameter or an outer binder; `given 1: k in Range(length(xs))` then proves `all k in Z: nth(append(xs,ys),k) = nth(xs,k)`, false at `xs=[7]`, `ys=[9]`, `k=0` | **the sharpest gap here**: `check` accepts what Lean refuses, so a proof may be built on it before the release gate runs |
| no `Inhabited` check | `nth` at `Seq Any` or a carrier's sequence passes `check`; Lean cannot synthesize the instance | `check`/`certify` divergence |
| `power_set` in an argument | `cons(power_set(A), xs) = cons(power_set(A), xs)` by `eq_refl` passes `check`; the emitter writes `List.cons 𝒫 A xs` and Lean rejects the statement | emitter precedence gap |
| unused cited premise | `nth_append_left(1, 2)` accepts a premise the step never reads | a weaker statement than the line claims |

## No primitive decides a nonlinear fact over `Rat`

Measured: `a * (b + c) = a * b + a * c` at `Rat` is refused by both oracles.

```
ring:      ring reads Int, and a * (b + c) is a Rat
rat_arith: rat_arith does not decide `a * (b + c) = (a * b) + (a * c)` from 0 premise(s)
```

`ring` builds polynomials but decides over `Int`; `rat_arith` is linear. So the ten
`Ring_on` axioms cannot be proved at `Rat`, which is why only `Int` has an
`IntegralDomain_on` instance and `Cancel` serves one numeric sort rather than four.
The same gap blocks any nonlinear inequality over an ordered field — including a
finitary `Ω` bound, whose algebra is polynomial before it is asymptotic.

## Symbols with no laws

`Min`, `Max` and `Perm_sign` are `from:`-backed and have no ledger laws at all.
Any lemma concluding at one costs a `source: lean:` pin for the law it needs, which
is why the exponent corollaries cannot be converted for less than they cost.

## Docs that disagree with the tree

- `docs/shape.md` §Exponents says `Pow` "is total at every integer exponent … so
  `Valuation(p, n, e)` states the exponent without a guard". Total in the reducer;
  the ledger cannot *prove* the non-positive case.
- `crates/parse/tests/keywords.rs` says "a constant added to a row is no name here
  without a second list", but `parse::lexeme::KEYWORDS` still lists the five words
  by hand, so a new row's word must be added there.

## Unaudited

`std/int/rsa.ledger` imports `std/int/valuation.ledger` while `valuation.ledger`
still cites `rsa`'s lemmas; `ledger structure` was not run on that pair.
