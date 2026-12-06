# Lean pin minimality

`std/` reads 24 `source: lean:` theorems and 6 `from:`-backed definitions from
`crates/certify/lean/Test/Seq.lean`. This audit asks which of them ledger could
prove itself, and what small language change would let it.

The design already says Lean supplies only the core the ledger cannot prove
(`docs/shape.md` §2.5). The list below is measured against that rule, not against
"could a theorem prover do this".

## 0. Where it stands

Measured at the tip: **24 `source: lean:` theorems and 6 `from:` definitions**, down
from 33 — `Length_nonneg_set` is a ledger proof, an induction at `Seq (Set Int)`
that the generic `seq_induction` reaches; `Nth_succ` is one too, from the rule
`nth_cons_succ`; `Pow_zero`, `Pow_succ` and `Pow`'s `from:` clause are gone,
because the term former `repeat(a, k)` and its four guarded laws make `Pow` a ledger
`def` (§2.2, §4); and the five `PowG` laws are gone with `PowG`'s `from:` clause,
because the term former `gfold(A, O, e, xs)` and its two guarded laws make `PowG` a
ledger `def` (§2.2, §4). The rest are documented below with the reason each survives,
and §2.2 lists the conversions that were attempted and blocked by a missing term or
a missing reduction rather than by a missing proof.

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
| definitional: the law is the `from:` definition unfolded | 4 | no — a `symbol`'s body is not readable: `PowSeq` 2, `Image` 2 |
| normalization gap: the law reads a `cons` at a variable index that fixes to the literal `0` | 1 | no — a statement naming `nth(cons(t, xs), 0)` is its head before any rule sees it |
| enumeration: the object is a symbolic-length sequence | 1 | no — `repeat` reaches the length but repeats one entry |
| induction gap: the statement needs a lemma or term the language lacks, not only the induction | 6 | partly — the rule is generic now, but its predicate may name no enclosing variable, and five of the six need a lemma or a term former this document names |
| dogfooding gap: the relation could be defined in ledger, but its Lean pin is what states FTA uniqueness | 9 | no — restating `Perm_sign` over a ledger equality unlinks `FTA_uniqueness` and needs prime-factorisation uniqueness in ledger |
| derived: follows from the `Perm`/FTA layer | 3 | only after that layer is a ledger proof, which it cannot be |
| | **24** | |

## 2. The pins, by class

### Definitional (4) — irreducible while the name is a `symbol`

`PowSeq_length`, `PowSeq_nth` (`PowSeq`); `Image_length`, `Image_nth` (`Image`).

Each states the recursion clause of its own `from:` definition. They are not
mathematical facts ledger is missing; they are the only way a proof may read a
`symbol`'s body. The term former `repeat(a, k)` and its four guarded laws did this
for `Pow`: `def Pow(a, k) = product(repeat(a, k))` makes `Pow_zero` and `Pow_succ`
ledger proofs and removes the `from:` clause. The term former `gfold(A, O, e, xs)`
did it for `PowG`: `def PowG(A, O, e, g, k) = gfold(A, O, e, repeat(g, k))` makes the
five `PowG` laws ledger proofs and removes the `from:` clause. `PowSeq` needs the
index-reading former `[g^0, g^1, …]` that this document's §4 names, and `Image`
needs an image former or stays.

### Normalization gap (1) — irreducible while `nth` at a literal index is its head

`All_irreducible_cons`.

The guarded successor law now exists (`nth_cons_succ`), and it carries every index
`0 < j`, so the `0 < j` branch is what a ledger proof can write. The `j = 0` branch
is not: it needs `nth(cons(t, xs), j) = t` from `0 = j`, and no rule can supply
that. `eq_subst` rewrites occurrences in its subject as the replay normalized it, and
a statement naming `nth(cons(t, xs), 0)` is `t` before `eq_subst` sees it, so there is
no occurrence to rewrite and no step connects the general index to the reduced head.
The missing law is a fourth guarded rule, `0 = k => nth(cons(t, xs), k) = t`, the
zero half of the pair whose positive half is the successor law.

### Enumeration (1) — irreducible while no term builds a sequence from another

`Classes_card_of`, over the `Class_seq` symbol.

`Card(Seq (Set Int), Classes(n), n)` needs an enumeration of length the symbolic
`n` whose entries are the `n` classes. `repeat(a, n)` reaches that length but repeats
one entry, so `nil`, `cons`, `append` and `repeat` together name no enumeration of a
set with more than one member. This pin is the reason `|Z/nZ| = n` is statable at all.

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
and the language has no term to name that injection; `Card_append` needs three
things at once — the guarded `nth` laws, a ledger `length(append(xs, ys)) = length(xs) + length(ys)`,
and an induction whose predicate may name none of the statement's parameters (§2.2);
`Card_partition` and `Card_subsets` need an enumeration built from another set's,
which is the enumeration gap; `Pigeonhole` needs a bound on the length of a
repeat-free sequence whose entries lie in an enumerated set — the pigeonhole itself
over `Range` — and the library has no distinctness predicate to state it with;
`Card_remove` needs a term that deletes an entry from a sequence.

### Dogfooding gap (9) — removable by defining `Perm` in ledger

`Perm_refl`, `Perm_symm`, `Perm_trans`, `Perm_product`, `Perm_cons`, `Perm_split`,
`Perm_preserves`, `Perm_eq`, and `FTA_uniqueness`.

`Perm` is `predicate Perm : Seq Int -> Seq Int` — unbacked, read as Lean's
`List.Perm` through the builtin table. That is the one place the library leans on
a Lean *relation* rather than a Lean *definition*.

A ledger definition is available from what `std/` already proves: `Count(xs, p, c)`
is the number of positions reading `p`, and the finite-support exponent formula
already ties counts to valuations. Then

```
def Same_multiplicity(xs, ys) = all p in Z: all c in Z: Count(xs, p, c) => Count(ys, p, c)
def Perm(xs, ys) = length(xs) = length(ys) && Same_multiplicity(xs, ys) && Same_multiplicity(ys, xs)
```

makes `Perm_refl`, `Perm_symm` and `Perm_trans` immediate, `Perm_product` a
consequence of the exponent formula, and `Perm_cons`/`Perm_split`/`Perm_preserves`
count arguments. `Perm_sign` (a `from:` predicate) becomes a ledger `def` the same
way.

This is the change that most reduces reliance on Lean, and the one the current
design defers: `docs/shape.md` §2.5 names `Perm` as trusted because the multiset
machinery did not exist when it was declared. It exists now.

### Derived (3) — removable after either of the two above

`Gcd_exponents`, `Lcm_exponents` (min/max of valuations at an irreducible) and
`Exponent_formula` (the counts are the valuations). Each is a repackaging of the
factorization layer; with a ledger `Perm` and counts in ledger, they are ordinary
proofs.

### Attempted and blocked (8) — with the exact obstruction

Each was tried against the generic rule and the current term language; the
obstruction is a term or a reduction the kernel does not have, not a proof
ledger could not write.

| pin | obstruction |
| --- | --- |
| `Card_of_unique` | needs `n <= w` from an injection `Range(n) -> Range(w)`; no term names that injection |
| `Card_append`, `Card_partition` | `seq_induction`'s predicate may name no enclosing variable — `predicate_hole` refuses a `P` with two free variables — so `all D: all C: all xs:` cannot be induced over; and the `cons` step's index-`0` case is the normalization gap of §2.2 |
| `Pigeonhole` | needs a bound on the length of a repeat-free sequence inside an enumerated set, and the library has no distinctness predicate to state it with; it is the law it would prove |
| `Card_subsets`, `Card_remove` | need an enumeration built from another (a map/filter/delete former); `Seq` has `nil`, `cons`, `append` and a constant `repeat` only, and deleting the entry read at one index needs an entry per index |
| `PowG_*` (5) | **done**: the term former `gfold(A, O, e, xs)` folds a relation into an element inside a named carrier, and its two guarded laws (`gfold_cons`, `gfold_equal`) state what the chosen value satisfies. A fold that named no carrier would be pinned by two carriers at once, so the carrier is an argument of the term |
| `PowSeq_*` (2) | the index-reading former `[g^0, g^1, …]`; `Seq` has no `ofFn` analogue, the same obstruction as `Card_remove` |
| `Perm_*` (8), `FTA_uniqueness` | `Perm_sign` is a Lean `def` over `List.Perm` and `FTA_uniqueness` a Lean theorem about it; restating either over a ledger multiplicity equality unlinks the pin and needs prime-factorisation uniqueness in ledger |
| `Exponent_formula`, `Gcd_exponents`, `Lcm_exponents` (3) | derived from the `Perm`/`FTA_uniqueness` layer above, so blocked transitively |

The `Perm` family is a fifth class and a sharper case. `Perm_sign` is a Lean `def`
over `List.Perm` and `FTA_uniqueness` is a Lean theorem about it; restating either
over a ledger `Count`-equality unlinks `exact Test.Seq.FTA_uniqueness`, and the
ledger proof it would then need is prime-factorisation uniqueness. So the eight
`Perm_*` pins and `FTA_uniqueness` cannot be dogfooded without losing FTA
uniqueness, which is why the audit keeps them.

## 3. The irreducible core

Given today's kernel, 6 pins are irreducible and 18 are reducible:

| class | count | needs |
| --- | --- | --- |
| definitional | 4 | an index-reading former for `PowSeq`; `Image` needs an image former |
| normalization gap | 1 | a guarded zero law, `0 = k => nth(cons(t, xs), k) = t` |
| enumeration | 1 | a term that builds a symbolic-length sequence |
| **irreducible now** | **6** | |

The 6 `from:` definitions (`Min`, `Max`, `PowSeq`, `Image`,
`Class_seq`, `Perm_sign`) are the trust anchor itself, not theorems; `Min` and
`Max` are abbreviations with no laws at all.

## 4. What to change, in the order that pays

1. **Sort-generic `seq_induction`.** One kernel rule, done: it converts
   `Length_nonneg_set` and makes an induction at `Seq (Set Int)` expressible. The
   other six cardinality laws need the entries above, not this rule.
2. **`Perm` as a ledger definition over `Count`.** Removes 8 pins plus
   `Perm_sign`, and turns `FTA_uniqueness` into a provable goal.
3. **A `fold` term former over the operation.** Done: `gfold(A, O, e, xs)` and its
   two guarded laws make `PowG` a ledger `def` and remove 5 definitional pins.
   `PowSeq` still needs an index-reading former, which is the same obstruction as
   `Card_remove`.
4. **Re-derive** `Exponent_formula`, `Gcd_exponents`, `Lcm_exponents` — removes
   3 more.
5. Done, in part: the three guarded `nth` rules (`nth_cons_succ`,
   `nth_append_left`, `nth_append_right`) retire `Nth_succ`, the four guarded
   `repeat` rules (`repeat_succ`, `repeat_length`, `repeat_nth`,
   `product_repeat_succ`) over the former `repeat(a, k)` retire `Pow_zero`,
   `Pow_succ` and `Pow`'s `from:` clause, and the guarded `repeat_nonpos` states the
   reduction at a literal count at a symbolic one. `All_irreducible_cons` needs the
   zero law; an image/enumeration former retires `Image_*` and `Classes_card_of`.

After 1–4 the pins fall from 24 to about 6, and the remaining Lean surface is one
definition layer (`PowSeq`, `Image`, `Class_seq`) plus the one guarded
zero law and the six counting laws step 1 does not reach.

## 5. What must stay in Lean

- The opaque carrier `Any`, and the definition each `from:` names.
- A guarded law whose guard the kernel cannot express without a new reduction
  rule. Retiring it means extending the reducer, and that is a soundness change
  reviewed on its own merits, not a convenience. The successor, the two append and
  the five `repeat` laws are the guarded laws the kernel carries; the zero law is
  not.
- Anything the language has no term for: a symbolic-length sequence, an image of
  an enumeration. Each retired pin of this kind needs the term
  former first; a Lean theorem is the marker that the term is missing, not a
  substitute for it.
