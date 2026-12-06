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
| a numeral inside a predicate argument | `Excluded_middle(P = x = 0/1, x = x)` at `x : Real` checks and emits `fun x => x = ((0 : ℚ) / 1)`, so `certify` refuses the step: `Application type mismatch: The argument x has type ℝ but is expected to have type ℚ`; `P = 0 < x` emits `fun x => (0 : ℤ) < x` | the lambda's binder carries no sort, so a numeral in the argument keeps its own row instead of the hole's; `std/real/ring.ledger:493`'s split spends `Eq_or_not` at the zero term for this reason |
| a `def` binder matching a parameter | `Op_total` binds `some z`, and a `z : Real` parameter makes the unfold freshen it, so the step that writes it is refused: `the instance is ... some z?0 in Real ..., and the step says ... some z ...`; `z?0` is not spellable | no lemma consumes `Op_total` under a parameter named `z`: `std/real/ring.ledger` spends `q`, and `std/algebra/ring_basic.ledger:618` names its witness `j` |

## No primitive decides the zero-product law over `Complex`

Measured before `ring` widened (it now reads every number sort, so the identity is
no longer refused):

```
rat_arith: rat_arith does not decide `a * (b + c) = (a * b) + (a * c)` from 0 premise(s)
```

`ring` decides polynomial identities and linear constraints over the four number
sorts, and `nlinarith` the zero-product and sign fragment over the three ordered
ones: `x * y = 0 => x = 0 || y = 0` at `Rat` (`std/rational/ring.ledger:480`) and at
`Real` (`std/real/ring.ledger:481`), and `0 < a && 0 < b => 0 < a * b` at `Real`,
are decided. `Complex` is where the fragment stops — `nlinarith reads Int, Rat, Real,
and a * b is a Complex` — so `Complex` reaches neither `IntegralDomain_on` nor a
field instance.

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
- `docs/shape.md` §4 lists the root's modules as nine names and not `std/real`, and its prose
  names `std/rational/ring.ledger`'s instance and not `std/real/ring.ledger`'s.
- `docs/shape.md` §8's refusal table has no row for the two refusals that keep a closed real
  numeral out of a statement: `given 1: Ring_on(Real, Real_add, Real_mul, 0/1, 1/1)` is refused
  `Rat is not Real` (a value position), and `given 1: Is_op(Real_add, 0/1, q, q)` is refused
  `cons takes a tail of sequence Rat, and its tail is Seq<Real>` (a triple, as `nth(nil, 0)` is
  refused `cons takes a tail of sequence Int, and its tail is Seq<Real>`).

## Unaudited

`std/int/rsa.ledger` imports `std/int/valuation.ledger` while `valuation.ledger`
still cites `rsa`'s lemmas; `ledger structure` was not run on that pair.
