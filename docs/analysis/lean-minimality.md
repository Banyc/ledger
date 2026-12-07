# Lean pin minimality

`std/` reads 12 `source: lean:` theorems and 4 `from:` names from
`crates/certify/lean/Test/Seq.lean`. This audit asks which of them ledger could
prove itself, and what small language change would let it.

The design already says Lean supplies only the core the ledger cannot prove
(`docs/shape.md` §2.5). The list below is measured against that rule, not against
"could a theorem prover do this".

## 0. The surface

The 12 pins and the file each is declared in:

| file | pins |
| --- | --- |
| `std/set/image.ledger` | `Image_length`, `Image_nth` |
| `std/set/cardinality.ledger` | `Card_of_unique`, `Card_append`, `Card_partition`, `Card_subsets`, `Pigeonhole`, `Card_remove` |
| `std/int/factorization.ledger` | `FTA_uniqueness`, `Exponent_formula` |
| `std/int/valuation.ledger` | `Gcd_exponents`, `Lcm_exponents` |

The 4 `from:` names are `Image` (`std/set/image.ledger:19`), `Min` and `Max`
(`std/int/valuation.ledger:16`, `:17`) and `Perm_sign`
(`std/int/factorization.ledger:1357`). Each abbreviates a definition of the pin.

Two conversions carry pins below that surface, and they are the shape the rest
would take:

- A term former and its guarded laws turn a symbol's recursion into a `def`:
  `repeat(a, k)` for `Pow` (`std/int/valuation.ledger`), `gfold(A, O, e, xs)` for
  `PowG`, `powers(A, O, e, g, k)` for `PowSeq` (`std/algebra/power.ledger`) and
  `of_fn(k, x, t)` for `Class_seq` (`std/set/cardinality.ledger`).
  The laws those formers make provable are ledger proofs, and the four `from:`
  clauses they replace are gone (§2.2).
- A guarded kernel rule turns a guarded Lean law into a ledger proof:
  `nth_cons_succ` and `nth_cons_zero` (design §2.4) make `Nth_succ`
  (`std/seq/mod.ledger:47`) and `All_irreducible_cons`
  (`std/int/factorization.ledger:230`) ledger proofs; `nth_append_left` and
  `nth_append_right` are the two guarded append laws the kernel carries, and no
  `std/` proof cites them. `repeat_nonpos` with `product_equal` makes
  `Pow(a, k) = 1` at a count at most zero (`Pow_nonpos_at`,
  `std/int/valuation.ledger:67`).

`Perm` is the third kind of conversion: the relation is a ledger `def` over
`Count` (`std/seq/perm.ledger`), which states four of its laws as proofs and
retires the four a count under a constructor would need (§2.5). §2.2 gives every
remaining line its obstruction, and §2.3 to §2.6 argue what each class needs where
the obstruction is a gap in the language rather than a lemma the library does not
hold yet.

## 0.1 The decision procedures

Five primitives, four of which decide and one of which is the order axiom: `arith` (`Int`),
`rat_arith` (`Rat`, `Complex`), `ring` (`Int`, `Rat`, `Real`, `Complex` — equalities everywhere,
inequalities where the sort is ordered), `nlinarith` (`Int`, `Rat`, `Real`, `Complex` — the one
primitive whose authority is the certificate `certify` writes for Lean, not an algorithm of the
kernel), and `well_ordering`. One scalar and one constraint operator are shared by the three solvers
(`crates/kernel/src/linear.rs`); `nlinarith` runs no solver. `Primitive::sorts` is the only place a
sort's decidedness is written, and `crates/cli/tests/sorts_it_reads.rs` pins it to the design's
§2.5 table.

## 1. Why a pin exists

| reason | pins | could ledger prove it now? |
| --- | --- | --- |
| definitional: the law is the `from:` definition unfolded | 2 | no — a `symbol`'s body is not readable, and `Image`'s entry is a witness no primitive names |
| induction gap: the statement needs a lemma or a term the language lacks, not only the induction | 6 | partly — the rule is generic, but its predicate may name no enclosing variable, and each of the six needs a lemma or a term former §2.2 names |
| dogfooding gap: the relation is a Lean `def` over `map Int.natAbs`, and the theorem about it is FTA uniqueness | 1 | no — `Perm_sign` needs a `map`/`natAbs` former, and `FTA_uniqueness` needs prime factorisation in ledger |
| derived: follows from the `Perm`/FTA layer | 3 | only after that layer is a ledger proof, which it cannot be |
| | **12** | |

## 2. The pins, by class

### 2.1 Definitional (2) — irreducible while the name is a `symbol`

`Image_length` and `Image_nth` (`std/set/image.ledger`) state the recursion
clause of their own `from:` definition. They are not mathematical facts ledger is
missing; they are the only way a proof may read a `symbol`'s body, so the fix is
a term former (or a readable definition) for the image, and no proof.

The four formers §0 names did exactly that for `Pow`, `PowG`, `PowSeq` and
`Class_seq`: a `def` over a former carries its recursion in its guarded rules, and
the rules are what a proof reads. `Image` is the one the fourth former does not
reach: its entry is the `y` with `[nth(xs, i), y] in R`, an element of
`power_set(Z)`, and the only choice the kernel carries is `well_ordering`
(`crates/kernel/src/rules/order.rs:20`), which concludes inside `Z` at a value
`0 < v || 0 = v`. Naming that `y` needs a description over a set of sets, which no
primitive and no axiom the ledger trusts states, and a new axiom is not a fix.

### 2.2 The entries — one per `source: lean:` and `from: lean:` line

The 12 pins:

| line | obstruction |
| --- | --- |
| `std/set/image.ledger:23` `Image_length` | `Image` is a `symbol`, so the length of `image(...)` is stated and not derived; an image former, or a `def` over one, is what retires it (§2.1) |
| `std/set/image.ledger:32` `Image_nth` | the same at the entry: no term reads `Image`'s body, and the entry is a witness no primitive names (§2.1) |
| `std/set/cardinality.ledger:206` `Card_of_unique` | needs `n <= w` from an injection `Range(n) -> Range(w)`: a relation is a term and the library counts along one (`Card_bijection`, `std/set/image.ledger:266`), so the gap is the bound itself — no `std/` lemma relates two `Range` sizes, and the bound over an enumerated set is `Pigeonhole`, itself pinned |
| `std/set/cardinality.ledger:211` `Card_append` | `seq_induction`'s predicate fixes `D` and `C` only since the hole was widened (§2.4), so what remains is the count: `length(append(xs, ys)) = length(xs) + length(ys)` is no lemma `std/` held (`std/seq/mod.ledger` states `Length_nil` and `Length_cons`) |
| `std/set/cardinality.ledger:222` `Card_partition` | the same hole, and the blocks' enumeration of §2.3 |
| `std/set/cardinality.ledger:237` `Card_subsets` | needs an entry read off `power_set`'s ordering, which is no term even with `of_fn`: the members of `B` are a subset of `power_set(A)`'s `2^n`, and a subsequence of an enumeration needs a conditional entry, which no term has (§2.4) |
| `std/set/cardinality.ledger:298` `Pigeonhole` | needs "repeat-free" as a statement, and no ledger declaration is a distinctness predicate; the bound it would give is its own conclusion |
| `std/set/cardinality.ledger:348` `Card_remove` | needs the entry `i < p ? nth(xs, i) : nth(xs, i + 1)`, and no term has a condition |
| `std/int/factorization.ledger:1361` `FTA_uniqueness` | `Perm_sign` is a Lean `def` over `map Int.natAbs` (`Seq` has neither), and the uniqueness is prime factorisation in ledger |
| `std/int/factorization.ledger:1383` `Exponent_formula` | needs `FTA_uniqueness` as a ledger proof |
| `std/int/valuation.ledger:94` `Gcd_exponents` | needs `Min(e1, e2) < e1 || Min(e1, e2) = e1`, a law of the `symbol` and so a pin of its own; behind it `Divides(Pow(p, j), Pow(p, i))` at `j < i`, which `std/` does not state (§2.6) |
| `std/int/valuation.ledger:102` `Lcm_exponents` | the mirror at `Max`: `Max(e1, e2) < e2 || Max(e1, e2) = e2`, and the same divisibility behind it |

The 4 `from:` names:

| line | obstruction |
| --- | --- |
| `std/int/valuation.ledger:16` `Min` | a `symbol` abbreviating `Test.Seq.imin`, with no ledger law: every lemma concluding at one costs a pin for the law it reads (§2.6) |
| `std/int/valuation.ledger:17` `Max` | the same, abbreviating `Test.Seq.imax` |
| `std/set/image.ledger:19` `Image` | the `symbol` whose body `Image_length` and `Image_nth` restate; its entry is a witness over `power_set(Z)`, which no term and no primitive names (§2.1) |
| `std/int/factorization.ledger:1357` `Perm_sign` | `List.Perm (xs.map Int.natAbs) (ys.map Int.natAbs) && List.prod xs = List.prod ys`, so a ledger `def` needs a former for `map` and one for `Int.natAbs` |

What the converted entries became: each former with the guarded rules that read
it, and each rule with the law it states in ledger.

| former or rule | what it retired |
| --- | --- |
| `repeat(a, k)` with `repeat_succ`, `repeat_length`, `repeat_nth`, `product_repeat_succ` | `Pow_zero`, `Pow_succ`, and `Pow`'s `from:` clause |
| `gfold(A, O, e, xs)` with `gfold_cons`, `gfold_equal` | `PowG_zero`, `PowG_nonpos`, `PowG_succ_eq`, `PowG_exp`, `PowG_succ_mem_op`, and `PowG`'s `from:` clause |
| `powers(A, O, e, g, k)` with `powers_length`, `powers_nth` | `PowSeq_length`, `PowSeq_nth`, and `PowSeq`'s `from:` clause |
| `of_fn(k, x, t)` with `of_fn_length`, `of_fn_nth` | `Classes_card_of` and `Class_seq`'s `from:` clause |
| `nth_cons_succ` | `Nth_succ` |
| `nth_cons_zero` | `All_irreducible_cons` |
| `product_equal` with `repeat_nonpos` | `Pow`'s value at a count at most zero |
| `def Perm` over `Count` | `Perm_cons`, `Perm_split`, `Perm_preserves`, `Perm_product` |

The four `Perm` laws those formers do not reach are stated nowhere, and each
needs the index set of a `Count` under one constructor:

| deleted law | obstruction |
| --- | --- |
| `Perm_cons` | `Count(cons(a, xs), p, c)` has no law to read: the index set `{j in Range(1 + length(xs)): nth(cons(a, xs), j) = p}` keeps `nth(cons(a, xs), j)` at a symbolic `j`, and the shifted set `{k + 1: k in Range(length(xs)), nth(xs, k) = p}` is no term |
| `Perm_split` | the same at `cons(p, append(as, bs))`: the index set of an append is a concatenation of two ranges, which no term names |
| `Perm_preserves` | `some c in Z: Count(xs, p, c)` has no derivation at a value `p`: a count is an enumeration of a comprehension, and only `Card_of`'s own conjunct supplies one |
| `Perm_product` | needs `Exponent_formula` as a ledger proof, which needs `FTA_uniqueness`: counts reach a product only through the finite-support formula |

### 2.3 Enumeration — what the index-body former retires

`Classes_card_of` and `Class_seq`, which was a `symbol` with a `from:` clause and
is now a `def` over the index-body former.

`Card(Seq (Set Int), Classes(n), n)` needs an enumeration of length the symbolic
`n` whose entries are the `n` classes. `repeat(a, n)` reaches that length but repeats
one entry, and `powers(A, O, e, g, n)` reaches it only for the iterates of one entry:
its entry at `i` is the fold at `i` copies of `g`, so it names `[g^0, …, g^(n-1)]` and
nothing a set's own members enumerate. An enumeration of `Classes(n)` is a sequence
of `n` different sets read off the quotient, so the former it needs is an *index-body*
one — `of_fn(k, x, t)`, whose body names the index in an arbitrary term. That former
is now the kernel's (`crates/kernel/src/rules/of_fn.rs`, `docs/shape.md` §2.2):
`Class_seq(n)` is `of_fn(n, j, Class(j, n))`, and `of_fn_length` and `of_fn_nth` are
the two rules that read it, so `Classes_card_of` is a ledger proof and
`|Z/nZ| = n` is stated without a pin.

The former is the term the language lacked because its body is the one place a term
names an index: every earlier convenience either repeated one entry (`repeat`) or
folded one entry's iterates (`gfold`, `powers`), so none wrote an entry per index of
something else. Its entry law is what a proof reads, and it is guarded by the same
`i in Range(k)` the other `nth` laws carry: past the count the sequence has no entry.

### 2.4 Induction gap (6) — one rule, measured

`Card_of_unique`, `Card_append`, `Card_partition`, `Card_subsets`, `Card_remove`,
`Pigeonhole`.

Ledger has the structural rule, `seq_induction`, and it is generic in the element
sort: the conclusion names `Seq T`, the step's `a` ranges over `T`'s own set
constant, and the sort table is read, not repeated. An arity-one argument names
more than one free variable, and the hole is the one the enclosing scope does not
bind (`predicate_hole`, `crates/kernel/src/subst.rs`), so `all D: all C: all xs:` is
induced over at `xs` with `D` and `C` fixed. `Length_nonneg_set`
(`std/set/cardinality.ledger:308`) is that rule's ledger proof at `Seq (Set Int)`,
whose step's `a` ranges over `power_set(Z)`; the six above each need a lemma or a
term §2.2 names.

### 2.5 Dogfooding gap (1) — `Perm` is a ledger definition, `Perm_sign` is not

`std/seq/perm.ledger` defines `Perm` over the count `std/int/valuation.ledger`
carries, so no pin rests on a Lean relation:

```
def Same_multiplicity(xs, ys) = all p in Z: all c in Z: Count(xs, p, c) => Count(ys, p, c)
def Perm(xs, ys) = Same_multiplicity(xs, ys) && Same_multiplicity(ys, xs)
```

`Perm_refl`, `Perm_symm`, `Perm_trans` and `Perm_eq` are ledger proofs of that
file. `Perm_cons`, `Perm_split`, `Perm_preserves` and `Perm_product` are stated
nowhere: no `source: lean:` clause outlives the relation it states, and the four
need the count laws §2.2 gives.

The definition carries no `length` conjunct, and the kernel supplies the reason:
`Perm_eq` would then need `xs = ys ⊢ length(xs) = length(ys)`, and the subject
`length(xs) = length(xs)` is reduced before `eq_subst` reads it, so no occurrence
names the second sequence; `Perm_symm` and `Perm_trans` would need `Eq_symm` and
`Eq_trans`, which `std/algebra/ring_basic.ledger` holds, above the sequence base.
The conjunct changes no proposition: `Count(xs, p, c)` is the number of positions
of `xs` reading `p`, every position reads one value, so the length of a sequence is
the sum of its counts over the values it reads, and two sequences with one count at
every value have one length. That sum is not a term this language has; it is the
enumeration gap of §2.3.

`Perm_sign` stays a `from:` predicate for the reason its §2.2 entry gives.

### 2.6 Derived (3) — the corollaries stop at one `Min`/`Max` law

`Gcd_exponents`, `Lcm_exponents` (min/max of valuations at an irreducible) and
`Exponent_formula` (the counts are the valuations). Each is a repackaging of the
factorization layer, and `Perm` and `Count` being ledger definitions changes
nothing about what they wait on: the uniqueness `FTA_uniqueness` states.

`Gcd_exponents` stops at its first `Min` step. `Valuation(p, a, e1)` gives
`Divides(Pow(p, e1), a)` by `and_elim_l`, and the step after it does not close:
`Divides(Pow(p, Min(e1, e2)), a)` needs
`Divides(Pow(p, Min(e1, e2)), Pow(p, e1))`, which needs
`Min(e1, e2) < e1 || Min(e1, e2) = e1`. Nothing concludes it: `Min` is a `symbol`,
so `arith` decides nothing about it — `Min(x, y) < x || Min(x, y) = x` and
`Min(1, 2) = 1` are both refused — and no ledger lemma mentions `Min` outside the
two pinned statements. `Lcm_exponents` stops at the same step with the mirror law,
`Max(e1, e2) < e2 || Max(e1, e2) = e2`. Those laws state what the symbols mean, so
each is a `source: lean:` pin of its own: the corollaries stay pinned and no
`Min`/`Max` law was added.

The exponent a valuation is read at is not what stops them: `Pow(a, k) = 1` at
`k <= 0` is `Pow_nonpos_at` (`std/int/valuation.ledger:67`), `repeat_nonpos` and
`product_equal`, and the rule `product_equal` is what carries a sequence equality
into `product`. Behind the `Min` law the route then needs
`Divides(Pow(p, j), Pow(p, i))` at `j < i`, which `std/` does not state: that is a
proof to write, not a term the language lacks.

## 3. The irreducible core

Given today's kernel, 2 pins are irreducible and 10 are reducible:

| class | count | needs |
| --- | --- | --- |
| definitional | 2 | `Image` needs an entry a witness names, which no primitive gives (§2.1) |
| **irreducible now** | **2** | |

The 4 `from:` definitions (`Min`, `Max`, `Image`, `Perm_sign`) are the trust anchor
itself, not theorems; `Min` and `Max` are abbreviations with no laws at all.

## 4. What a removal costs

1. **The index-body former.** One term, `of_fn(k, x, t)`, plus its two guarded
   laws. It retired `Classes_card_of` and `Class_seq`'s `from:` clause: 1 pin and
   one `from:` name for one term, one binder walk through parser, sort check,
   substitution, printer and emitter, and two rules whose emitted steps are
   `List.length_ofFn` and `List.getElem_ofFn` — the pin holds no theorem for them.
   A conditional entry, which `Card_subsets` and `Card_remove` need, is not it:
   the former writes one entry per index, and neither law of it filters.
2. **A `Min`/`Max` law.** The corollaries conclude at a `symbol`, so the law they
   read is a pin of its own: 2 pins removed, 2 added, and the divisibility lemma
   `Divides(Pow(p, j), Pow(p, i))` at `j < i` written before either closes. It is
   the one removal here that does not pay.
3. **A `map` and an `Int.natAbs` former.** They make `Perm_sign` a ledger `def`,
   which is what `FTA_uniqueness` would then be stated over; behind it lies prime
   factorisation in ledger, and `Exponent_formula` behind that. 3 pins and one
   `from:` name.
4. **`length(append(xs, ys)) = length(xs) + length(ys)`** would take `Card_append`
   one step further and no more: the count law is a lemma now, and the induction's
   predicate fixes every name but the hole, so what `Card_append` still needs is
   the entry an appended sequence reads at a variable index.

The pins stand at 12. Steps 1 and 4 take them to 9, and the remaining Lean surface
is one definition layer (`Image`, `Min`, `Max`, `Perm_sign`), the six counting laws
the former does not reach, and `FTA_uniqueness`.

## 5. What must stay in Lean

- The opaque carrier `Any`, and the definition each `from:` names.
- A guarded law whose guard the kernel cannot express without a new reduction
  rule. Retiring it means extending the reducer, and that is a soundness change
  reviewed on its own merits, not a convenience. The successor, the zero, the two
  append, the five `repeat`, the two `powers` and the two `of_fn` laws are the
  guarded laws the kernel
  carries. A count law under a constructor is not one of them: it is a term
  former, and the four `Perm` laws of §2.2 wait on that former.
- Anything the language has no term for: an image of an enumeration, whose entry is a
  witness no primitive names. Each retired pin of this kind needs the term
  former first; a Lean theorem is the marker that the term is missing, not a
  substitute for it.
