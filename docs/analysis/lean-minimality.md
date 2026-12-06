# Lean pin minimality

`std/` reads 13 `source: lean:` theorems and 5 `from:`-backed definitions from
`crates/certify/lean/Test/Seq.lean`. This audit asks which of them ledger could
prove itself, and what small language change would let it.

The design already says Lean supplies only the core the ledger cannot prove
(`docs/shape.md` §2.5). The list below is measured against that rule, not against
"could a theorem prover do this".

## 0. Where it stands

Measured at the tip: **13 `source: lean:` theorems and 5 `from:` definitions**, down from 33 —
`Length_nonneg_set` is a ledger proof, an induction at `Seq (Set Int)` that the generic
`seq_induction` reaches; `Nth_succ` is one too, from the rule `nth_cons_succ`, and
`All_irreducible_cons` is one from that law's zero half `nth_cons_zero`; `Pow_zero`, `Pow_succ`
and `Pow`'s `from:` clause are gone, because the term former `repeat(a, k)` and its four guarded laws
make `Pow` a ledger `def` (§2.2, §4); the five `PowG` laws are gone with `PowG`'s `from:` clause,
because the term former `gfold(A, O, e, xs)` and its two guarded laws make `PowG` a ledger `def`
(§2.2, §4); `PowSeq_length` and `PowSeq_nth` are ledger proofs and `PowSeq`'s `from:` clause is gone,
because the index-reading former `powers(A, O, e, g, k)` and its two guarded laws make `PowSeq` a
ledger `def` (§2.2, §4); and the eight `Perm` laws are gone with the predicate they were stated over,
because
`Perm` is a ledger `def` over `Count`, which makes four of them proofs and leaves the other four
needing a count law (§2.2, §4). The rest are documented below with the reason each survives, and §2.2
lists the conversions that were attempted and blocked by a missing term or a missing reduction rather
than by a missing proof.

## 0.1 The decision procedures

Five primitives, four of which decide and one of which is the order axiom: `arith` (`Int`),
`rat_arith` (`Rat`, `Complex`), `ring` (`Int`, `Rat`, `Real`, `Complex` — equalities everywhere,
inequalities where the sort is ordered), `nlinarith` (`Int`, `Rat`, `Real`, `Complex` — the one
primitive whose authority is the certificate `certify` writes for Lean, not an algorithm of the
kernel), and `well_ordering`. One scalar and one constraint operator are shared by the three solvers
(`crates/kernel/src/linear.rs`); `nlinarith` runs no solver. `Primitive::sorts` is the only place a
sort's decidedness is written, pinned by a test that scans the kernel's production text.

## 1. Why a pin exists

| reason | pins | could ledger prove it now? |
| --- | --- | --- |
| definitional: the law is the `from:` definition unfolded | 2 | no — a `symbol`'s body is not readable: `Image` 2 |
| enumeration: the object is a symbolic-length sequence built from another's entries | 1 | no — `powers` writes one element's iterates, and a set's enumeration is not one |
| induction gap: the statement needs a lemma or term the language lacks, not only the induction | 6 | partly — the rule is generic now, but its predicate may name no enclosing variable, and five of the six need a lemma or a term former this document names |
| dogfooding gap: the relation is a Lean `def` over `map Int.natAbs`, and the theorem about it is FTA uniqueness | 1 | no — `Perm_sign` needs a `map`/`natAbs` former, and `FTA_uniqueness` needs prime factorisation in ledger |
| derived: follows from the `Perm`/FTA layer | 3 | only after that layer is a ledger proof, which it cannot be |
| | **13** | |

## 2. The pins, by class

### Definitional (2) — irreducible while the name is a `symbol`

`Image_length`, `Image_nth` (`Image`).

Each states the recursion clause of its own `from:` definition. They are not
mathematical facts ledger is missing; they are the only way a proof may read a
`symbol`'s body. The term former `repeat(a, k)` and its four guarded laws did this
for `Pow`: `def Pow(a, k) = product(repeat(a, k))` makes `Pow_zero` and `Pow_succ`
ledger proofs and removes the `from:` clause. The term former `gfold(A, O, e, xs)`
did it for `PowG`: `def PowG(A, O, e, g, k) = gfold(A, O, e, repeat(g, k))` makes the
five `PowG` laws ledger proofs and removes the `from:` clause. The index-reading
former `powers(A, O, e, g, k)` did it for `PowSeq` the same way: entry `i` is the
fold at `i` copies of `g`, so `def PowSeq(A, O, e, g, k) = powers(A, O, e, g, k)`
makes `PowSeq_length` and `PowSeq_nth` ledger proofs of the two guarded rules
`powers_length` and `powers_nth`, and removes the `from:` clause. `Image` needs an
image former or stays.

### Enumeration (1) — irreducible while no term builds a set's sequence from another's

`Classes_card_of`, over the `Class_seq` symbol.

`Card(Seq (Set Int), Classes(n), n)` needs an enumeration of length the symbolic
`n` whose entries are the `n` classes. `repeat(a, n)` reaches that length but repeats
one entry, and `powers(A, O, e, g, n)` reaches it only for the iterates of one entry:
its entry at `i` is the fold at `i` copies of `g`, so it names `[g^0, …, g^(n-1)]` and
nothing a set's own members enumerate. An enumeration of `Classes(n)` is a sequence
of `n` different sets read off the quotient, so the former it needs is an *index-body*
one — `[body(i) | i < n]` — whose body names `i` in an arbitrary term. This language's
only binder is the comprehension's, a formula over a set, so a term-level binder
reaches the parser, the sort walk, substitution, the printer and the emitter, and its
two laws are theorems the pin does not state: the emitted step cites a Lean theorem,
so the former costs new content in `crates/certify/lean/Test/Seq.lean` beside it. This
pin is the reason `|Z/nZ| = n` is statable at all.

### Induction gap (6) — one rule, measured

`Card_of_unique`, `Card_append`, `Card_partition`, `Card_subsets`, `Card_remove`,
`Pigeonhole`, `Length_nonneg_set`.

Every one is a list induction: append two enumerations, drop an entry, count a set
of subsets, repeat an entry under a pigeonhole. Ledger has the structural rule —
`seq_induction` — and it is now generic in the element sort: the conclusion names
`Seq T`, the step's `a` ranges over `T`'s own set constant, and the sort table is
read, not repeated. The rule alone converted one of the seven.

`Length_nonneg_set` is a ledger proof in `std/set/cardinality.ledger`, an induction
at `Seq (Set Int)` whose step's `a` ranges over `power_set(Z)`.

The other six stay pins, each for a lemma the library does not hold:
`Card_of_unique` needs a bound `n <= w` from an injection `Range(n) -> Range(w)`,
and the language has no term to name that injection; `Card_append` needs a ledger
`length(append(xs, ys)) = length(xs) + length(ys)` and an induction whose predicate may name none
of the statement's parameters (§2.2); `Card_partition` and `Card_subsets` need an enumeration built
from another set's,
which is the enumeration gap; `Pigeonhole` needs a bound on the length of a
repeat-free sequence whose entries lie in an enumerated set — the pigeonhole itself
over `Range` — and the library has no distinctness predicate to state it with;
`Card_remove` needs a term that deletes an entry from a sequence, and `powers` is not
it: the former reads the fold at `i` copies of one entry, so its entry at an index
names no source sequence, and the deletion of the entry at position `p` is
`i < p ? nth(xs, i) : nth(xs, i + 1)`, a conditional term this language has none of.
It costs the index-body former of the enumeration gap *and* a conditional term, and
`Card_subsets` costs the index-body former alone with the entry read off `power_set`'s
ordering, which the library does not have either.

### Dogfooding gap (1) — `Perm` is a ledger definition, `Perm_sign` is not

`Perm` was `predicate Perm : Seq Int -> Seq Int`, unbacked and read as Lean's `List.Perm` through
the builtin table: the one place the library leaned on a Lean *relation* rather than a Lean
*definition*. `std/seq/perm.ledger` defines it over the count `std/int/valuation.ledger` carries:

```
def Same_multiplicity(xs, ys) = all p in Z: all c in Z: Count(xs, p, c) => Count(ys, p, c)
def Perm(xs, ys) = Same_multiplicity(xs, ys) && Same_multiplicity(ys, xs)
```

`Perm_refl`, `Perm_symm`, `Perm_trans` and `Perm_eq` are ledger proofs of that file. `Perm_cons`,
`Perm_split`, `Perm_preserves` and `Perm_product` are not, and a `source: lean:` clause cannot
outlive the relation it is stated over, so those four declarations are gone; the table below states
what each needs.

The definition carries no `length` conjunct, and the kernel supplies the reason: `Perm_eq` would
then need `xs = ys ⊢ length(xs) = length(ys)`, and the subject `length(xs) = length(xs)` is reduced
before `eq_subst` reads it, so no occurrence names the second sequence; `Perm_symm` and `Perm_trans`
would need `Eq_symm` and `Eq_trans`, which `std/algebra/ring_basic.ledger` holds, above the sequence
base. The conjunct changes no proposition: `Count(xs, p, c)` is the number of positions of `xs`
reading `p`, every position reads one value, so the length of a sequence is the sum of its counts
over the values it reads, and two sequences with one count at every value have one length. That sum
is not a term this language has; it is the enumeration gap of this section.

`Perm_sign` stays a `from:` predicate. Lean's definition is
`List.Perm (xs.map Int.natAbs) (ys.map Int.natAbs) ∧ List.prod xs = List.prod ys`, so a ledger `def`
would need a former for `map` and one for `Int.natAbs`, and `Seq` has neither.

### Derived (3) — attempted: the corollaries stop at one `Min`/`Max` law

`Gcd_exponents`, `Lcm_exponents` (min/max of valuations at an irreducible) and
`Exponent_formula` (the counts are the valuations). Each is a repackaging of the
factorization layer; `Perm` and `Count` are ledger definitions now, so what they still
need is the uniqueness `FTA_uniqueness` states.

`Gcd_exponents` was attempted by the direct route, and it stops at its first `Min`
step. `Valuation(p, a, e1)` gives `Divides(Pow(p, e1), a)` by `and_elim_l`, and the
step after it does not close: `Divides(Pow(p, Min(e1, e2)), a)` needs
`Divides(Pow(p, Min(e1, e2)), Pow(p, e1))`, which needs
`Min(e1, e2) < e1 || Min(e1, e2) = e1`. Nothing concludes it: `Min` is a `symbol`,
so `arith` decides nothing about it — `Min(x, y) < x || Min(x, y) = x` and
`Min(1, 2) = 1` are both refused — and no ledger lemma mentions `Min` outside the
two pinned statements. `Lcm_exponents` stops at the same step with the mirror law,
`Max(e1, e2) < e2 || Max(e1, e2) = e2`. Those laws state what the symbols mean, so
each is a `source: lean:` pin of its own: the corollaries stay pinned and no
`Min`/`Max` law was added.

The other half of the conversion is now a ledger proof. `Pow(a, k) = 1` at
`k <= 0` was unreachable while no rule carried a sequence equality into
`product`; the rule `product_equal` does, and `Pow_nonpos_at` in
`std/int/valuation.ledger` is `repeat_nonpos` and `product_equal`. Behind the
`Min` law the route then needs `Divides(Pow(p, j), Pow(p, i))` at `j < i`, which
`std/` does not hold: that is a proof to write, not a term the language lacks.

### Attempted and blocked (10) — with the exact obstruction

Each was tried against the generic rule and the current term language; the
obstruction is a term or a reduction the kernel does not have, not a proof
ledger could not write. The two rows marked **done** stay as the record of the
former that converted them.

| pin | obstruction |
| --- | --- |
| `Card_of_unique` | needs `n <= w` from an injection `Range(n) -> Range(w)`; no term names that injection |
| `Card_append`, `Card_partition` | `seq_induction`'s predicate may name no enclosing variable — `predicate_hole` refuses a `P` with two free variables — so `all D: all C: all xs:` cannot be induced over; `Card_append` also needs `length(append(xs, ys)) = length(xs) + length(ys)`, which `std/` does not hold |
| `Pigeonhole` | needs a bound on the length of a repeat-free sequence inside an enumerated set, and the library has no distinctness predicate to state it with; it is the law it would prove |
| `Card_subsets`, `Card_remove` | need an enumeration built from another's entries, which `Seq` still has no term for: `nil`, `cons`, `append`, `repeat` and `powers` name no sequence whose entry at `i` is another sequence's entry. `powers` is the fold at `i` copies of one entry and reads no source, so it converts neither; `Card_remove` additionally needs a conditional entry, `i < p ? nth(xs, i) : nth(xs, i + 1)`, and `Card_subsets` needs a reading of `power_set` that orders its members, which the library does not have |
| `PowG_*` (5) | **done**: the term former `gfold(A, O, e, xs)` folds a relation into an element inside a named carrier, and its two guarded laws (`gfold_cons`, `gfold_equal`) state what the chosen value satisfies. A fold that named no carrier would be pinned by two carriers at once, so the carrier is an argument of the term |
| `PowSeq_*` (2) | **done**: the term former `powers(A, O, e, g, k)` reads the fold at `i` copies of one entry at the index `i`, so a sequence of a symbolic length is a term. Its two guarded laws (`powers_length`, `powers_nth`) state its length at a non-negative count and its entry at an index inside a count, and its count at most zero is the reducer's `nil`, exactly as `repeat`'s. The former carries the fold's carrier, operation and identity because its entries are the fold's values: a term that named none of them could state no entry |
| `Perm_cons` | `Count(cons(a, xs), p, c)` has no law to read: the index set `{j in Range(1 + length(xs)): nth(cons(a, xs), j) = p}` keeps `nth(cons(a, xs), j)` at a symbolic `j`, and the shifted set `{k + 1: k in Range(length(xs)), nth(xs, k) = p}` is no term |
| `Perm_split` | the same, at `cons(p, append(as, bs))`: the index set of an append is a concatenation of two ranges, which no term names |
| `Perm_preserves` | `some c in Z: Count(xs, p, c)` has no derivation at a value `p`: a count is an enumeration of a comprehension, and only `Card_of`'s own conjunct supplies one |
| `Perm_product` | needs `Exponent_formula` as a ledger proof, which needs `FTA_uniqueness`, which needs prime factorisation: counts reach a product only through the finite-support formula |
| `FTA_uniqueness` | `Perm_sign` is a Lean `def` over `map Int.natAbs` and `FTA_uniqueness` a Lean theorem about it; restating either over a ledger multiplicity equality unlinks the pin and needs prime-factorisation uniqueness in ledger |
| `Exponent_formula`, `Gcd_exponents`, `Lcm_exponents` (3) | the corollaries are attempted and stop at `Min(e1, e2) < e1 || Min(e1, e2) = e1` (`Max`, mirrored), a `symbol`'s law and so a pin of its own; behind it they need `Divides(Pow(p, j), Pow(p, i))` at `j < i`, which `std/` does not hold; `Exponent_formula` needs the uniqueness above |

## 3. The irreducible core

Given today's kernel, 3 pins are irreducible and 10 are reducible:

| class | count | needs |
| --- | --- | --- |
| definitional | 2 | `Image` needs an image former |
| enumeration | 1 | an index-body former, `[body(i) | i < n]`, which names a set's members |
| **irreducible now** | **3** | |

The 5 `from:` definitions (`Min`, `Max`, `Image`,
`Class_seq`, `Perm_sign`) are the trust anchor itself, not theorems; `Min` and
`Max` are abbreviations with no laws at all.

## 4. What to change, in the order that pays

1. **Sort-generic `seq_induction`.** One kernel rule, done: it converts
   `Length_nonneg_set` and makes an induction at `Seq (Set Int)` expressible. The
   other six cardinality laws need the entries above, not this rule.
2. **`Perm` as a ledger definition over `Count`.** Done, in part: the definition
   lands and `Perm_refl`, `Perm_symm`, `Perm_trans` and `Perm_eq` are proofs, which
   retires 8 pins; the four laws a count law would reach go with the predicate, and
   `Perm_sign` stays a `from:` clause for want of a `map`/`natAbs` former.
3. **A `fold` term former over the operation.** Done: `gfold(A, O, e, xs)` and its
   two guarded laws make `PowG` a ledger `def` and remove 5 definitional pins. The
   index-reading former `powers(A, O, e, g, k)` is the same move one level up: entry
   `i` is the fold at `i` copies of `g`, so its two guarded laws (`powers_length`,
   `powers_nth`) make `PowSeq` a ledger `def` and remove 2 more and one `from:`
   clause. A *successor* law for the former is not stated, because no existing Lean
   theorem is that equation and neither converted pin reads one.
4. **Re-derive** `Exponent_formula`, `Gcd_exponents`, `Lcm_exponents` — removes
   3 more. The corollaries now stop at one `Min`/`Max` law (§2.2), which costs the
   pin it removes; `Exponent_formula` waits on step 2.
5. Done, in part: the four guarded `nth` rules (`nth_cons_succ`, `nth_cons_zero`,
   `nth_append_left`, `nth_append_right`) retire `Nth_succ` and `All_irreducible_cons`, the four
   guarded `repeat` rules (`repeat_succ`, `repeat_length`, `repeat_nth`,
   `product_repeat_succ`) over the former `repeat(a, k)` retire `Pow_zero`,
   `Pow_succ` and `Pow`'s `from:` clause, the two guarded `powers` rules
   (`powers_length`, `powers_nth`) retire `PowSeq_length`, `PowSeq_nth` and
   `PowSeq`'s `from:` clause, `repeat_nonpos` states the reduction at a
   literal count at a symbolic one, and the congruence `product_equal` carries
   `xs = ys` into `product(xs) = product(ys)`, which is what makes `Pow(a, k) = 1`
   at `k <= 0` provable. An image/enumeration former retires `Image_*` and
   `Classes_card_of`.

The pins stand at 13. After step 4 they fall to 10, and the remaining Lean surface is
one definition layer (`Image`, `Class_seq`), the
six counting laws step 1 does not reach, and `FTA_uniqueness`. The count law over
`cons` is a term former, not a pin: the four `Perm` laws that named it are stated
nowhere until the shifted index set has a name.

## 5. What must stay in Lean

- The opaque carrier `Any`, and the definition each `from:` names.
- A guarded law whose guard the kernel cannot express without a new reduction
  rule. Retiring it means extending the reducer, and that is a soundness change
  reviewed on its own merits, not a convenience. The successor, the zero, the two append,
  the five `repeat` and the two `powers` laws are the guarded laws the kernel carries; a
  guarded law the
  kernel does not carry is a pin, and the zero law was one until the rule
  `nth_cons_zero` stated the reduction `Ledger.nth` already computes. That law needs no
  theorem of the pin: its Lean side is the guard's direction and `rfl`, so the rule
  added a citation the emitter writes, not a constant the pin holds.
- Anything the language has no term for: a set's enumeration of a symbolic length, an
  image of an enumeration. Each retired pin of this kind needs the term
  former first; a Lean theorem is the marker that the term is missing, not a
  substitute for it.
