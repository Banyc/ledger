# std, by example

One mnemonic instance per lemma, then the edge case its hypotheses rule out. A lemma that is a
schema over a predicate has no concrete instance: its example is the formula, and the edge case is
the arity or the base it needs.

## `std/logic/excluded_middle.ledger`

- `Excluded_middle(P/1, x)` — `P(n)` is `0 < n`, `x = 3`: `0 < 3 || !(0 < 3)`. Edge case: `P` takes
  exactly one free variable; a two-variable predicate is not a `P/1`.

## `std/order/mod.ledger`

- `Subset_refl(A)` — `{0} ⊆ {0}`. Edge case: `⊆` is not symmetric: `{0} ⊆ {0, 1}` but not the reverse.
- `Subset_id(A)` — the same inclusion, derived from `Subset_refl`; the interesting case is the same.
- `Zero_lt_one` — `0 < 1`. Edge case: this is the `Int` fact; `0/1 < 1/2` is the `Rat` one.
- `One_lt_two` — `1 < 2`, written `1 < 1 + 1`. Edge case: `2 < 1` is false; `<` is not a total order
  on `Complex`.
- `Le_zero_zero` — `Le(0, 0)`, i.e. `0 < 0 || 0 = 0`. Edge case: `Le(0, -1)` is false; `Le` is not
  `≤` on a set that has no order.
- `Subset_trans(A, B, C)` — `{0} ⊆ {0, 1}` and `{0, 1} ⊆ {0, 1, 2}` give `{0} ⊆ {0, 1, 2}`. Edge case:
  one inclusion is not enough; `{0} ⊆ {0, 1}` and `{2} ⊆ {0, 1, 2}` do not compose.

## `std/rational/mod.ledger`

- `Zero_lt_half` — `0 < 1/2`. Edge case: `0` is an `Int` literal, not a `Rat`; it embeds because `<`
  widens.
- `Half_lt_one` — `1/2 < 1`. Edge case: `1 < 1/2` is false; a numeral is `Int` and embeds, so the
  comparison is still well sorted.
- `Neg_one_lt_neg_half` — `-1 < -1/2`. Edge case: negating reverses `<`; `-1/2 < -1` is false.
- `Neg_half_lt_zero` — `-1/2 < 0`. Edge case: `0 < -1/2` is false.
- `Third_add_sixth` — `1/3 + 1/6 = 1/2`. Edge case: `1/3 + 1/3 = 2/3`, not `1/2`; the denominators
  must match after reduction.
- `Half_squared` — `(1/2) * (1/2) = 1/4`. Edge case: `(1/2) * 2 = 1`, not `1/4`.
- `Half_shift(x)` — from `0 < x`, `1/2 < x + 1/2`; at `x = 1` this is `1/2 < 3/2`. Edge case: at
  `x = 0` the premise fails and the conclusion is `1/2 < 1/2`, false.
- `Half_shift_down(x)` — from `x < 0`, `x - 1/2 < -1/2`; at `x = -1` this is `-3/2 < -1/2`. Edge
  case: at `x = 0` the premise fails and `-1/2 < -1/2` is false.
- `Half_between` — `0 < 1/2 && 1/2 < 1`. Edge case: the two halves are conjoined; either alone is a
  weaker statement.

## `std/int/induction.ledger`

- `Induction(P/1)` — `P(n)` is `n = n`: base `0 = 0`, step `n = n => n + 1 = n + 1`. Edge case:
  `P(n)` as `0 < n` needs the base at `0`, which fails; the lemma does not prove it.
- `Positive(P/1, l)` — the least counterexample `l > 0` has `l - 1 ≥ 0`, and `P(l - 1)` forces
  `P(l)`. Edge case: `l = 0` has no predecessor; that is `Zero`.
- `Zero(P/1, l)` — `l = 0` contradicts `P(0)`. Edge case: it needs both `!P(l)` and `0 = l`.
- `Nonneg_of_subset(P/1)` — any `{n in Nonneg: P(n)}` is a set of nonnegative integers. Edge case:
  the empty subset is still a subset; "has a least element" is `Combinations_have_a_least`'s
  separate premise, not this lemma's.

## `std/int/division.ledger`

- `Division(a, b)` — `a = 7`, `b = 2`: `7 = 2 * 3 + 1` with `0 ≤ 1 < 2`. Edge case: `b = 0` fails
  the `0 < b` premise; `b < 0` is `Division_negative`.
- `No_small_multiple(b, c, d)` — `b = 5`, `c = 0`, `d = 0`: `5 * 0 = 0`, `-5 < 0 < 5`, so `c = 0`.
  Edge case: `b = 5`, `c = 1`, `d = 5` breaks `d < b`; a non-multiple `d = 3` has no `c`.
- `Division_unique(a, b, q, r, q2, r2)` — `7 = 2 * 3 + 1` is the only quotient and remainder with
  `0 ≤ r < 2`. Edge case: without `r < b`, `7 = 2 * 2 + 3` is a second pair.
- `Division_negative(a, b)` — `a = -7`, `b = 2`: `-7 = 2 * -4 + 1` with `0 ≤ 1 < 2`. Edge case: the
  quotient is `-4`, not `-3`; truncation toward zero gives the wrong remainder.
- `Division_negative_unique(a, b, q, r, q2, r2)` — the same uniqueness with `b < 0` and `r < -b`.

## `std/int/gcd.ledger`

- `Combinations_are_nonnegative(a, b)` — for `12, 18`, every combination is positive; `6` is one.
  Edge case: `a = b = 0` has only `0`, so the least positive combination does not exist.
- `Combinations_have_a_least(a, b)` — for `12, 18` the least combination is `6`. Edge case: `0, 0`
  has no positive combination, which is why the premise is `some k` in the set.
- `A_remainder_is_a_combination(a, b, d, m, n, q, r)` — `18 = 12 * 1 + 6` and `6 = 1 * 12 + 1 * 18`;
  a remainder of a combination is a combination. Edge case: the signs matter; `-6` is a combination
  but not a nonnegative one.
- `A_small_combination_is_zero(a, b, d, k)` — if `d = 6` is the least positive combination, a
  combination `k < 6` must be `0`. Edge case: `k = 3` is not a combination of `12, 18`.
- `A_least_remainder(d, x)` — `d = 12`, `x = 18`: `q = 1`, `r = 6`. Edge case: `d = 0` fails `0 < d`.
- `Least_combination_divides(a, b, d, m, n)` — `d = 6`, `12 = 6 * 2`, `18 = 6 * 3`. Edge case: a
  combination that is not the least need not divide; `24` is a combination but not the gcd.
- `Every_common_divisor_divides_the_least(a, b, d, m, n)` — `3` divides `12` and `18`, so `3`
  divides `6`. Edge case: `4` divides `12` but not `18`, so it is not a common divisor.
- `Combinations_are_not_empty(a, b)` — `12, 18` has combinations. Edge case: `0, 0` is the one pair
  with none.
- `Gcd_is_a_combination(a, b)` — `6 = (-1) * 12 + 1 * 18`, and `6` is the gcd. Edge case: `(0, 0)`
  gives `d = 0`; `Is_gcd(0, 0, 0)` holds, but the positive case does not.

## `std/int/euclid.ledger`

- `Combination_of_coprime(a, b)` — `gcd(3, 5) = 1`, so `1 = 2 * 3 - 1 * 5`. Edge case: `gcd(6, 9) = 3`
  has no combination equal to `1`.
- `Coprime_of_combination(a, b)` — `1 = 2 * 3 - 1 * 5` implies `gcd(3, 5) = 1`. Edge case: a
  combination equal to `2` does not make the pair coprime (`2` divides both `4` and `6`).
- `Euclid(a, b, c)` — `3` divides `5 * 6`, and `gcd(3, 5) = 1`, so `3` divides `6`. Edge case:
  without coprimality, `6` divides `9 * 2 = 18`, but `6` does not divide `2`.
- `Common_divisor_shift(a, b, q, r, c)` — `18 = 12 * 1 + 6`, and `6` divides `18` and `12`, so `6`
  divides `12` and `6`. Edge case: the direction is `a, b` to `b, r`; the reverse is
  `Common_divisor_unshift`.
- `Common_divisor_unshift(a, b, q, r, c)` — the same equation, from `c | b` and `c | r` to `c | a`.
  Edge case: it needs both divisors; `6 | 6` alone does not give `6 | 18`.
- `Is_gcd_shift(a, b, q, r, d)` — `gcd(18, 12) = 6` and `18 = 12 * 1 + 6` give `gcd(12, 6) = 6`.
  Edge case: it needs `b ≠ 0`; at `b = 0` the remainder is `a` and the shift is a no-op.
- `Is_gcd_unshift(a, b, q, r, d)` — the same in reverse. Edge case: `b = 0` again.

## `std/zeta/mod.ledger`

- `No_zero_with_real_part_above_one` — a zero of zeta above `Re s = 1` would contradict the five
  premises it is given. Edge case: the lemma proves nothing about a zero *on* the line; that is the
  Riemann hypothesis, and it is not here.

## `std/examples.ledger`

The file holds checked `example:` declarations for `0 < 1`, `1 < 1 + 1`, `0/1 < 1/2`,
`Le(0, 0)` unfolded, and `Subset(A, A)` unfolded at `A = {n in Z: n = 0}`. They are checked by
`check` and certified by `certify`; the counterexamples stay prose, since a false statement is not
a theorem.
