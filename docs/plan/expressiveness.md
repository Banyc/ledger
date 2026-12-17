# Cardinality, quotients, functions, and exponents

This is the plan as written, before its stages ran; the tree is the record of what
landed. Every stage landed, and the tree records:

- `Pow`, `Min` and `Max` are ledger `def`s (`std/int/valuation.ledger`) rather than
  `from: lean:` symbols, and `Gcd_exponents` and `Lcm_exponents` are ledger proofs over
  them.
- `std/` carries no `source: lean:` law and no `from:` name:
  `Card_partition` and `Card_subsets` in `std/set/cardinality.ledger` are ledger proofs
  (`docs/analysis/lean-minimality.md`).
- The tree holds 40 rules, 5 primitives and 1337 declarations, and a relation across two
  sorts is the product sort of `docs/plan/product-sort.md`.

Four statements in the algebra note were outside the surface when this plan was written: a literal
`|A| = n`, a general equivalence relation and its quotient, first-class
functions/index maps, and the exponent formulas for `n`, `gcd`, and `lcm`.

None of the four needs a new primitive. `Seq T` and `power_set` already carry the
encodings; the relations work adds the two rules that enter and leave a `power_set`
term, and the rest is definitions and checked theorems. The fourth needs three
Lean-backed symbols, `Pow`, `Min` and `Max`, and a finite-support statement, not
an infinite product.

## 1. Cardinality

Define cardinality over a sequence, not as a primitive. A ledger definition has
one sort, so `Card` takes the sequence's sort from the caller:

```
def Card_of(A, xs, n) =
  length(xs) = n &&
  all k in Range(n): nth(xs, k) in A &&
  all x in A: some k in Range(n): nth(xs, k) = x &&
  all k in Range(n): all j in Range(n):
    nth(xs, k) = nth(xs, j) => k = j

def Card(S, A, n) = some xs in S: Card_of(A, xs, n)
```

- `A : Set T`, `xs : Seq T`, and `S` names the sequence sort:
  `Card(Seq Int, A, n)` for a set of integers, `Card(Seq (Set Int), A, n)` for a
  set of sets. `nth(xs,k)` is a term of sort `T` only when `T` is `Int`. For
  `A : Set (Set Int)` — the congruence classes — `Seq (Set Int)` and `nth` need
  the element-sort version, so `nth` is generic, with a per-sort default (`0` for
  numbers, `{}` for sets), instead of a `Seq Int` restriction.
- `Classes_are_indexed_by_range(n)` proves the two directions for the class set;
  `Classes_card_of` reads them off `Class_seq(n)`, and `Card_classes(n)` is
  `Card(Seq (Set Int), Classes(n), n)`.
- The theorem is `all n in Z: 0 < n => Card(Seq (Set Int), Classes(n), n)`.
- No `card` term, no new sort, no axiom.

## 2. Relations and quotients

For a set `A : Set T`, encode an ordered pair in `A` by Kuratowski:

```
def Singleton(A, a) = {x in A: x = a}
def Doubleton(A, a, b) = {x in A: x = a || x = b}
def Pair(A, a, b) =
  {cell in power_set(A): cell = Singleton(A, a) || cell = Doubleton(A, a, b)}
def Rel(A) = power_set(power_set(A))
```

`Pair(A, a, b)` is `{{a}, {a, b}}`, so it is ordered: `Pair(A,a,b) = Pair(A,c,d)`
gives `a = c` and `b = d`. `Rel(A)` is the set of sets of pairs. Then:

```
def Equivalence(A, R) =
  (all a in A: Pair(A,a,a) in R) &&
  (all a in A: all b in A: Pair(A,a,b) in R => Pair(A,b,a) in R) &&
  (all a in A: all b in A: all c in A:
     Pair(A,a,b) in R && Pair(A,b,c) in R => Pair(A,a,c) in R)

def ClassOf(A, R, a) = {x in A: Pair(A,a,x) in R}
def Quotient(A, R) = {C in power_set(A): some a in A: C = ClassOf(A,R,a)}
```

Prove: classes are nonempty, equal on overlap, and they cover `A`; `Quotient` is a
partition. The disjointness is stated in its overlap form,
`some x in A: x in C && x in D => C = D`, because a literal
`C = D || !(some x in A: x in C && x in D)` splits on a statement with two free
variables and `Excluded_middle` carries a one-variable predicate. The modular instance is
the special case `A = Z`, `R = {(a,b): Congruent(a,b,n)}`: `Congruence_class` and
`Congruence_quotient` prove its class and its quotient equal the existing `Class` and
`Classes`.

Mixed-sort pairs are not needed: a relation is over one set `A`, and a quotient's
elements are subsets of that same `A`.

## 3. Functions and index maps

Use a functional relation, not a lambda:

```
def Functional(A, B, R) =
  all a in A: some b in B: Pair(A, a, b) in R
  && all a in A: all b in B: all c in B:
       Pair(A,a,b) in R && Pair(A,a,c) in R => b = c

def Graph(A, B, R) = Functional(A,B,R)
def Apply(A, B, R, a, b) = Pair(A,a,b) in R
def Bijection(A, B, R) = Functional(A,B,R) && Functional(B,A, inverse(R))
```

This is enough for index maps where domain and codomain have one sort. The
class map `k ↦ Class(k,n)` is already stated as `Classes_are_indexed`, because
domain `Int` and codomain `Set Int` have different sorts. A first-class
`Fun A B` sort with lambdas and `funext` is a larger extension; it is not needed
for the four statements and is out of scope here. The mixed-sort pair is not out
of scope: `docs/plan/product-sort.md` landed `pair_set(A, B)` at the sort
`A * B`, so the class map is a relation over `Pair`'s product-sort spelling —
`std/set/function.ledger`'s `Mixed(a, Class(a, n))` is the pair
`pair(a, Class(a, n))` in `Prod(Z, power_set(Z))`.

## 4. Exponents and infinite products

The literal infinite product `2^v2 · 3^v3 · …` is not added. The finite-support
form is equivalent and is what the note's formulas mean.

Planned as three Lean-backed terms from a pin module named `Test.Seq`, with Lean proving their laws.
The plan's block was:

```
symbol Pow : Int -> Int -> Int from: lean:Test.Seq.pow
symbol Min : Int -> Int -> Int from: lean:Test.Seq.imin
symbol Max : Int -> Int -> Int from: lean:Test.Seq.imax
```

No pin was written: `source: lean:` in `std/` counts zero, and the tree writes the three as ledger
`def`s with ledger proofs of their laws (`std/int/valuation.ledger`):

```
def Min(a : Int, b : Int) = cond(b < a, b, a)
def Max(a : Int, b : Int) = cond(b < a, a, b)
def Pow(a : Int, k : Int) : Int decreasing k =
  match k with
  | nonpos => 1
  | succ(m) => a * Pow(a, m)
```

`Pow(a, k)` is `1` below `0` by the `nonpos` arm, and its equations are emitted as `@[simp]`
theorems (`Pow_eq_nonpos`, `Pow_eq_succ_pos`, `Pow_eq_succ`, `Pow_eq_zero`) because Lean's
`termination_by` definition does not reduce by `rfl`. `Div` and `Gcd` are the same measured form in
`std/int/division.ledger` and `std/int/gcd.ledger`. No ledger `axiom` is introduced, `Gcd_exponents`
and `Lcm_exponents` are ledger proofs over the three, and `primitives` stays 5.

Then:

```
def Valuation(p, n, e) = Divides(Pow(p,e), n) && !Divides(Pow(p,1+e), n)
def Count(xs, p, c) = Card(Seq Int, {k in Range(length(xs)): nth(xs,k) = p}, c)
def Is_lcm(a, b, m) =
  Divides(a,m) && Divides(b,m) &&
  (all c in Z: Divides(a,c) && Divides(b,c) => Divides(m,c))
```

with `Card` from §1, and `Is_lcm` the dual of the existing `Is_gcd`: the tree
had no least-common-multiple predicate for the `lcm` formula to reuse. The
exponent form is:

```
all n in Z: 1 < n =>
  some xs in Seq Int:
    Factorable(n, xs) &&
    all p in Z: 1 < p && Irreducible(p) =>
      all e in Z: Valuation(p,n,e) =>
        Count(xs,p,e) && all e2 in Z: Count(xs,p,e2) => e2 = e
```

The `1 < p && Irreducible(p)` guard is load-bearing, not a convenience: at
`p = 4`, `Valuation(4,16,2)` holds and no irreducible sequence reads `4`, so the
unguarded form is false; at `p = -2`, `Valuation(-2,6,1)` holds, and a sequence
of product `6` cannot read both `2` and `-2`. `std/int/factorization.ledger`
records both counterexamples beside the statement. The `gcd`/`lcm` formulas are
the same statement with `Min`/`Max` of the two valuation relations; each is a ledger
proof over the same constants.

## Stages

- **E1 — cardinality.** Restore generic `nth` with per-sort defaults; add
  `Card_of` and `Card`; prove `Card_of`'s four laws and
  `Card(Seq (Set Int), Classes(n), n)` for `0<n`. Acceptance:
  `|Z/nZ|=n` checked, existing `Seq Int` proofs unchanged.
- **E2 — relations and quotients.** Add `Pair`, `Rel`, `Equivalence`, `ClassOf`,
  `Quotient` and the two `power_set` rules; prove partition and the modular
  instance.
- **E3 — functional relations.** Add `Functional`, `Graph`, `Apply`,
  `Bijection`; prove graph laws and the class indexing as a bijection. No
  first-class function sort.
- **E4 — exponent term.** Add `Pow`, `Min` and `Max` (planned as Lean-backed
  `from: lean:` symbols; the tree writes them as `def`s with ledger proofs of
  their laws), add `Valuation`, `Count` and the `Is_lcm` dual of `Is_gcd`, and
  state the finite-support exponent formula with the `gcd`/`lcm` min/max
  corollaries. Acceptance: no ledger `axiom`, `certify` passes.
- **E5 — docs and gates.** `docs/shape.md` records the new terms and the generic
  `nth` default; `docs/analysis/algebra.md` moves the four limits to checked.
  Gates: fmt, clippy, full nextest, `ax comments`, `ax gate`, `verify`, and
  `certify std/main.ledger` under the pin.

## Out of scope

- A first-class function sort with lambdas, function equality, and `funext`.
- A literal infinite product term; only finite-support formulas are stated.
- A primitive `card`; cardinality is `Card(S, A, n)` over the sequences `S`
  names.

The plan's fourth out-of-scope item is closed, not out of scope: `docs/plan/product-sort.md`
landed the mixed-sort pair, so `pair_set(Z, Rat)` is a term at the sort `Int * Rat` and
`std/set/function.ledger` states the class map over it (`Mixed(a, Class(a, n))`).
