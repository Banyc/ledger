# Inventory: the gcd is an integer linear combination

`lib/int/gcd.ledger` proves Bézout from the well-ordering principle: the least positive combination
`m*a + n*b` is a common divisor of `a` and `b`, and every common divisor divides it. No primitive is
added; the polynomial steps are `ring`'s and the integrality steps are `arith`'s, as in
`lib/int/division.ledger`. `check` replays one file and a library file reaches no other file's
lemma, so this file restates division with remainder as `A_least_remainder(d, x)` and cites it at
each dividend.

## Decisions

- The statement is the universal property plus the combination, not a function: `some d in Z: some m
  in Z: some n in Z: (0 < d || 0 = d) && d = m * a + n * b && Is_gcd(a, b, d)`, where `Is_gcd` is
  `d | a`, `d | b`, and every common divisor of `a` and `b` divides `d`.
- `Is_gcd` does not carry the sign, so the theorem states the nonnegativity of the chosen
  representative beside it; `Is_gcd` alone is satisfied by `-d` too.
- Nonemptiness of the combination set is the four-way sign case, not `a*a + b*b`: `ring` multiplies
  only *nonnegative* constraints, so `0 < a` gives `a*a >= 0` and never `0 < a*a`. Each case supplies
  a witness with a literal multiplier — `1*a + 0*b`, `(0 - 1)*a + 0*b`, `0*a + 1*b`, `0*a + (0 - 1)*b`
  — so the identities need no premises at all.
- Multiplying an equality by a variable is not `ring`'s: `ring` decides linear consequences over
  monomials. `eq_subst` substitutes a term structurally, and `ring` then normalizes both sides, so
  every place the textbook multiplies — `a = (m*a + n*b)*q + r`, `d = m*(c*u) + n*(c*v)` — is an
  `eq_subst` followed by a `ring` step whose monomials already match.
- `Division` is cited only with `0 < d`, which the least element of the set supplies. The textbook's
  `if a != 0` split before division is not needed: division by `d > 0` holds for `a = 0` too, and the
  remainder argument never uses `a != 0`.
- `a = b = 0` is a separate branch because the combination set is then empty, so the well-ordering
  principle has nothing to pick.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| G1 | `lib/int/gcd.ledger`: `Divides`, `Combinations`, `Is_gcd`, the least-combination argument, the two divisibility halves, the universal property, and the zero-zero branch | `lib/int/gcd.ledger` new, `crates/cli/tests/machinery.rs`, `README.md`, `docs/shape.md` | library |

No item touches the kernel, the parser, the registry or the design's tables: the rule list and the
primitive list do not move.

## G1, the proof

`lib/int/gcd.ledger` holds, in this order:

- `def Divides(a, b) = some k in Z: b = a * k`.
- `def Combinations(a, b) = {k in Z: 0 < k && some m in Z: some n in Z: k = m * a + n * b}` — the
  textbook's Set S, its elements naming their own multipliers because the language has no pairs.
- `def Is_gcd(a, b, d) = Divides(d, a) && Divides(d, b) && (all c in Z: Divides(c, a) && Divides(c, b) => Divides(c, d))`.
- `lemma Combinations_are_nonnegative(a, b)`: `all v in Combinations(a, b): 0 < v || 0 = v`, by
  `all_intro` and two `comprehend_out`s. Written inline rather than as a `P/1` helper: the body
  carries `a` and `b`, and an arity-one argument takes exactly one free variable.
- `lemma Combinations_have_a_least(a, b)`, `given 1: some k in Z: k in Combinations(a, b)`: eliminate
  the given for an element, then `well_ordering(element, Combinations_are_nonnegative) [Combinations(a, b)]`.
- `lemma A_remainder_is_a_combination(a, b, d, m, n, q, r)`, `given 1: d = m * a + n * b`,
  `given 2: a = d * q + r`, `prove: some u in Z: some v in Z: r = u * a + v * b`: `eq_subst(1, 2)`
  gives `a = (m * a + n * b) * q + r`, `ring` turns it into
  `r = (1 - m * q) * a + (0 - n * q) * b`, and two `some_intro`s name the multipliers.
- `lemma A_small_combination_is_zero(a, b, d, k)`, `given 1: k < d`, `given 2: all j in
  Combinations(a, b): d < j || d = j`, `given 3: 0 < k || 0 = k`, `given 4: some u in Z: some v in Z:
  k = u * a + v * b`, `prove: k = 0`: assume `0 < k`, so `k in Combinations(a, b)` by
  `comprehend_in`, whose minimality instance contradicts `k < d` by `ring`; then `arith` splits
  `!(0 < k)` into `k < 0 || k = 0`, the first branch contradicting `0 < k || 0 = k`.
- `lemma A_least_remainder(d, x)`, `given 1: 0 < d`, `prove: some q in Z: some r in Z: (0 < r ||
  0 = r) && r < d && x = d * q + r`: division with remainder restated here, because no library file
  cites another's lemma; the argument is the one `lib/int/division.ledger` writes.
- `lemma Least_combination_divides(a, b, d, m, n)`, `given 1: 0 < d`, `given 2: d = m * a + n * b`,
  `given 3: all j in Combinations(a, b): d < j || d = j`, `prove: Divides(d, a) && Divides(d, b)`:
  cite `A_least_remainder` at `x = a` and at `x = b`; each time
  `A_remainder_is_a_combination` names the remainder as a combination,
  `A_small_combination_is_zero` forces it to `0`, and `some_intro` names the quotient. For `b` the
  roles of `a` and `b` swap in the same two helper lemmas.
- `lemma Every_common_divisor_divides_the_least(a, b, d, m, n)`, `given 1: d = m * a + n * b`:
  `all_intro`, `imply_intro`, then eliminate `Divides(c, a)` and `Divides(c, b)` for `u` and `v`,
  `eq_subst` twice into `d = m * a + n * b`, `ring` to `d = (m * u + n * v) * c`, and `some_intro`.
- `lemma Combinations_are_not_empty(a, b)`, `given 1: !(a = 0 && b = 0)`,
  `prove: some k in Z: k in Combinations(a, b)`: the four sign cases, each with its literal
  combination; the `a = 0` branch gets `!(b = 0)` by contradiction from the given; the last case
  `a = 0, b = 0` contradicts the given and closes by `ex_falso`.
- `lemma Gcd_is_a_combination(a, b)`, the theorem. Excluded middle on `a = 0 && b = 0`, written
  inline (an arity-zero predicate argument must be a statement with no free variable). The zero
  branch: `d = 0`, `m = n = 1`, `Divides(0, 0)` twice by the witness `0`, and the universal property
  from its own antecedent. The other branch: `Combinations_are_not_empty`, then
  `Combinations_have_a_least`, then `Least_combination_divides` and
  `Every_common_divisor_divides_the_least`, `and_intro` into `Is_gcd`, and the three `some_intro`s.

## Queue

- One item: dispatch, then the review pass, then the marks and `main`.

## Not in this inventory

- A function `gcd : Int x Int -> Int`: the language has no function sort, and the statement above is
  the universal property that a gcd has.
- Uniqueness of the nonnegative representative: it is `Is_gcd` plus `Divides` twice, a second item.
- The Euclidean algorithm: an algorithm, not a theorem of the language; the proof above is
  non-effective by construction, as `well_ordering` is an axiom.
- `lib/int/division.ledger` gains no lemma: the remainder identity it would share is already there
  as the theorem it states.

## Status

- G1 landed: `lib/int/gcd.ledger`, twelve declarations, `12 checked, 0 refused`;
  `Gcd_is_a_combination` stands on `arith, ring, well_ordering` and carries no `given`.
- Found in review and fixed: the division argument was inlined twice in `Least_combination_divides`
  and is now `A_least_remainder`, cited at each dividend; a missing separator between declarations;
  `docs/shape.md` §4 said the restatement twice.
- Routed, not this train: a library file cannot cite another library file, because `check` replays
  one file, so `A_least_remainder` is a second copy of a theorem `lib/int/division.ledger` proves.
  A file-to-file citation is the mechanism that would remove it.
- Routed, not this train: `ast::Rule::ALL` orders `or_elim` before `AllIntro` while §2.4 lists it
  after `some_elim`, though `ALL` says it is the documentation's order.
- `Divides`' binder was renamed `c` to `k` when `std/int/euclid.ledger` needed `Is_gcd`'s universal;
  the two Bézout corollaries and Euclid's lemma are in `docs/inventory/euclid.md`.
