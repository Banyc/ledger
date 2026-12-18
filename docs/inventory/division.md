# Inventory: division with remainder, and the `ring` primitive

`std/int/division.ledger` proves division with remainder for an arbitrary divisor, with the
remainder's bound and with uniqueness, in both directions of the divisor's sign. The divisor is a
variable, so the proof needs a fourth primitive: `arith` reads one integer and refuses a product of
two variables.

## Decisions

- The theorem is stated for a variable divisor, so `a = b * q + r` names three variables and
  `b * (q + 1) = b * q + b` names a product of two. `arith` refuses both: it refuses a constraint
  naming a second variable and a product of two non-constant terms (`crates/kernel/src/linear.rs`).
- A fourth primitive, `ring`, is a `decision` over `Int`. It normalizes terms to polynomials with
  integer coefficients, and decides the goal's constraint from the premises' constraints by the ring
  axioms, linear arithmetic over the monomials, and the products of the premises' nonnegative
  constraints.
- A monomial is an unknown, so `b * (q + 1)` and `b * q + b` are one polynomial: commutativity,
  associativity and distributivity are consequences of the normal form, not of a rule.
- The linear decision is over the rationals with exact checked arithmetic. A step it accepts is
  valid in every ordered commutative ring and hence in `Z`, so the rational reading is an
  over-approximation and never a clamp. An overflow refuses.
- It does not decide integrality. `0 < c` entails `1 < c || 1 = c` over `Z` and not over `Q`, so
  that step is `arith`'s and a proof cites `arith` for it. Every integrality step is on a variable:
  a compound difference is not one, so the uniqueness argument is a lemma whose parameter is the
  difference.
- `arith` and `rat_arith` keep their one-variable rule, so
  `tests/refusals/two_variables.ledger` and `tests/refusals/product_of_variables.ledger` keep their
  messages and a second primitive is added rather than widening one.
- The library sits under `std/int/`; `std/int/induction.ledger` is the existing file, moved with
  every statement unchanged.
- `check` replays one file, so a library file carries its own `def`s and none of the four files is
  written with `use`, as today.

## The primitive's contract

`crates/kernel/src/ring.rs` is the solver, and `ring::entails` is its whole surface:

```rust
pub fn entails(hypotheses: &[Formula], goal: &Formula) -> bool
```

- A formula is readable as a constraint when it is `a = b`, `a < b`, `!(a < b)`, or
  `a < b || a = b` in either order, with `a` and `b` polynomial terms over `Int`. Anything else
  refuses, which is how a set, a symbol's application and a quantifier stay out.
- A polynomial term is a literal, a variable, a sum, a difference or a product of polynomial terms.
- Every readable formula is normalized to `p ⋈ 0` with `p` a polynomial, `⋈` one of `<`, `<=`, `=`,
  and each monomial of `p` an unknown of one linear system.
- A pair of premises that are both non-strictly nonnegative contributes their product, so
  `0 < x` and `0 < y` prove `x * y < x + 1 || x * y = x + 1` and `x * y < 0` refuses.
- Entailment is the linear infeasibility of the premises with the goal's negation, decided by
  Fourier–Motzkin over exact rationals; `false` is the infeasibility of the premises alone.
- `arith` and `rat_arith` keep their code path in `kernel/src/linear.rs`; `ring` is its own module
  with its own reader, because its form is a polynomial over rationals and not `Linear<i64>`.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| D1 | `ring`: polynomial normalization, the constraint reader, products, Fourier–Motzkin over exact rationals, unit tests | `crates/kernel/src/ring.rs` new, `crates/kernel/src/lib.rs` | solver |
| D2 | the library sits under `lib/int/`: the induction file moved, the README and design paths following | `lib/int/induction.ledger` new, `lib/induction.ledger` deleted, `crates/cli/tests/machinery.rs`, `README.md`, `docs/shape.md`, `docs/analysis/mathlib.md` | library layout |
| D3 | `ring` is wired, documented and pinned: rule, registry, dispatch, the design's four tables, the refusal, the machinery fixture | `crates/ast/src/decl.rs`, `crates/kernel/src/primitives/mod.rs`, `crates/kernel/src/rules/mod.rs`, `crates/kernel/src/rules/arithmetic.rs`, `crates/cli/tests/primitives.rs`, `crates/cli/tests/refusals.rs`, `tests/machinery/polynomial.ledger` new, `tests/refusals/ring_on_a_symbol.ledger` new, `docs/shape.md`, `docs/plan/lcf.md`, `docs/analysis/mathlib.md` | registry |
| D4 | division with remainder: existence, uniqueness, and the negative divisor citing the positive one | `lib/int/division.ledger` new, `crates/cli/tests/machinery.rs`, `README.md`, `docs/shape.md` | library proof |

## Dispatch

- D1 and D2 share no file: dispatch together.
- D3 needs D1's `ring::entails` to build, and shares `docs/shape.md` and `docs/analysis/mathlib.md`
  with D2: after D2.
- D4 needs D3's rule and D2's paths, and shares `crates/cli/tests/machinery.rs`, `README.md` and
  `docs/shape.md` with D2: after D3.

## D4, the proof

`std/int/division.ledger` holds, in this order:

- `def Nonneg = {n in Z: 0 < n || 0 = n}`, as `std/int/induction.ledger` writes it.
- No helper lemma for the excluded middle or for `Nonneg`'s inclusion: a `P/0` argument must be a
  statement with no free variable and `0 < a` has one, and a `P/1` argument takes exactly one free
  variable while `some c in Z: a = b * c + n` carries two, so both are written inline where they
  are read.
- `lemma Division(a, b)`, `given 1: 0 < b`, `prove: some q in Z: some r in Z: (0 < r || 0 = r) && r < b && a = b * q + r`.
  `1 < b || 1 = b` by `arith(1)`; the set `S = {r in Nonneg: some c in Z: a = b * c + r}`; its
  nonemptiness from the textbook's `q = 0` when `0 < a` and `q = a` when `a < 0`; its inclusion in
  `Nonneg`; the least element; the descent `m - b` contradicting it, by `ring`; then `m < b` by
  excluded middle on `m < b` and `classical`.
- `lemma No_small_multiple(b, c, d)`, `given 1: 0 < b`, `given 2: b * c = d`, `given 3: 0 - b < d`,
  `given 4: d < b`, `prove: c = 0`, by the inline excluded middle on `0 < c`, `arith`'s
  `1 < c || 1 = c` and `c < 0 - 1 || c = 0 - 1`, and `ring` in each branch.
- `lemma Division_unique(a, b, q, r, q2, r2)`, `given 1: 0 < b`, the two representations and their
  two bounds, `prove: q2 = q && r2 = r`: `b * (q - q2) = r2 - r` by `ring`, the two bounds on
  `r2 - r` by `ring`, then `No_small_multiple` at `c = q - q2` and `d = r2 - r`; `b * 0 = r2 - r`
  comes by `eq_subst`, because `b * q` and `b * q2` are two monomials to `ring`.
- `lemma Division_negative(a, b)`, `given 1: b < 0`, the same statement with `0 - b` in place of
  `b`: cite `Division` at the divisor `0 - b` and rewrite `(0 - b) * q` to `b * (0 - q)` by `ring`.
- `lemma Division_negative_unique(a, b, q, r, q2, r2)`, `given 1: b < 0`: cite
  `Division_unique` at the divisor `0 - b`, with `0 - q` and `0 - q2` for its quotients.

`tests/machinery/polynomial.ledger` pins the facts D4 reads, so a solver too weak for the proof
fails before the proof does: the distribution `a = b * q + r => a = b * (q + 1) + (r - b)`, the
negation `a = (0 - b) * q + r => a = b * (0 - q) + r`, the product bound
`a < 0, 1 < b || 1 = b |- 0 < a - b * a || 0 = a - b * a`, the two `No_small_multiple` branches,
`!(m < b) |- b < m || b = m`, and `b < m || b = m |- 0 < m - b || 0 = m - b`.

## Queue

- D1 and D2 first, together.
- D3 second: the registry has one row per id, so its four tables move in one change.
- D4 last: it cites the rule D3 spells.

## Not in this inventory

- A division that returns `|b|` for a negative divisor by a symbol or an absolute value: the
  statement is written with `0 - b`, which is what the language can spell.
- Widening `arith` to several variables or to integrality in several variables: a second algorithm,
  and D4 needs neither.
- `Real`: `ring` reads it, so a real is decided for a polynomial identity and a linear constraint; a
  nonlinear real inequality is still no oracle's.
- Quotient fields, gcd, the Euclidean algorithm: after the remainder, a different theorem.

## Status

- D2 landed: `lib/int/induction.ledger`, every statement unchanged; `crates/cli/tests/machinery.rs`,
  `README.md`, `docs/shape.md` and `docs/analysis/mathlib.md` name the path that exists.
- D1 landed: `crates/kernel/src/ring.rs` — normalization over monomials, one round of products from
  the premises' nonnegative halves, Fourier–Motzkin over exact rationals, `MAX_PREMISES` 32 and
  `MAX_CONSTRAINTS` 4096 refusing, and every `checked_*` overflow refusing.
- D3 landed: `Rule::Ring` and `Primitive::Ring`, the dispatch,
  §2.4, §2.5, §8, §9 and §10, the four-oracle counts in `docs/plan/lcf.md`, `Ceiling 2` revised,
  `tests/machinery/polynomial.ledger` and `tests/refusals/assumptions/ring_on_a_symbol.ledger`.
- D4 landed: `std/int/division.ledger`, `9 checked, 0 refused` at landing (`10 checked, 0 refused`
  at current `main`); `Division` stands
  on `arith, ring, well_ordering` and `Division_unique` on `arith, ring`.
- Found in review and fixed: `ax comments` was over budget on the new enum and module docs;
  `docs/plan/lcf.md`'s trust-ledger row and its three-oracle counts; `docs/shape.md`'s "Neither
  arithmetic oracle"; `docs/inventory/complete.md`'s stale count; the README console block.
- Routed, not this train: `ast::Rule::ALL`'s doc says it is the documentation's order, and §2.4
  lists `or_elim` after `some_elim` while `ALL` puts `or_elim` before `AllIntro`.
