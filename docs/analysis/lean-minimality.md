# Lean pin minimality

`std/` reads 32 `source: lean:` theorems and 8 `from:`-backed definitions from
`crates/certify/lean/Test/Seq.lean`. This audit asks which of them ledger could
prove itself, and what small language change would let it.

The design already says Lean supplies only the core the ledger cannot prove
(`docs/shape.md` §2.5). The list below is measured against that rule, not against
"could a theorem prover do this".

## 0. Where it stands

Measured on `main`: **32 `source: lean:` theorems and 8 `from:` definitions**, down
from 33 — `Length_nonneg_set` is now a ledger proof, an induction at `Seq (Set Int)`
that the generic `seq_induction` reaches. The rest are documented below with the
reason each survives, and §2.2 lists the six conversions that were attempted and
blocked by a missing term or a missing reduction rather than by a missing proof.

## 1. Why a pin exists

| reason | pins | could ledger prove it now? |
| --- | --- | --- |
| definitional: the law is the `from:` definition unfolded | 11 | no — a `symbol`'s body is not readable |
| reducer gap: the statement needs `nth`/`cons` at a symbolic index | 2 | no — the reducer fires only at literals |
| enumeration: the object is a symbolic-length sequence | 1 | no — no term builds one |
| induction gap: the statement needs a lemma or term the language lacks, not only the induction | 6 | partly — the rule is generic now, and one of the seven the rule reaches is proved; the other six need a lemma or a term former this document names |
| dogfooding gap: the relation could be defined in ledger | 9 | yes — after the `Perm` layer |
| derived: follows from pins that are themselves reducible | 3 | yes — after the same layer |
| | **32** | |

## 2. The pins, by class

### Definitional (11) — irreducible while the name is a `symbol`

`Pow_zero`, `Pow_succ` (`Pow`); `PowG_zero`, `PowG_nonpos`, `PowG_succ_eq`,
`PowG_exp`, `PowG_succ_mem_op` (`PowG`); `PowSeq_length`, `PowSeq_nth` (`PowSeq`);
`Image_length`, `Image_nth` (`Image`).

Each states the recursion clause of its own `from:` definition. They are not
mathematical facts ledger is missing; they are the only way a proof may read a
`symbol`'s body. Adding a `fold` term former (§4) turns `Pow`, `PowG` and
`PowSeq` into ledger `def`s and removes 9 of the 11; `Image` needs an image term
former or stays.

### Reducer gap (2) — irreducible while the reducer is literal-only

`Nth_succ` and `All_irreducible_cons`.

`nth(cons(t, xs), k + 1)` does not reduce at a symbolic `k`, so no rule connects
the two sides; and the unconditional successor law is false at `k = -1`
(`docs/shape.md` §2.2). The honest fix is a reduction rule carrying the
`k in Range(length xs)` guard, which is a kernel change, not a Lean one. Proving
them in Lean is the conservative choice, and they are the smallest pins in the
tree.

### Enumeration (1) — irreducible while no term builds a sequence

`Classes_card_of`, over the `Class_seq` symbol.

`Card(Seq (Set Int), Classes(n), n)` needs an enumeration of length the symbolic
`n`; `nil`, `cons` and `append` cannot produce one from a computation. This pin is
the reason `|Z/nZ| = n` is statable at all.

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
and the language has no term to name that injection; `Card_append` needs
`nth(append(xs, ys), i)` at a variable `i`, which is the reducer gap below;
`Card_partition` and `Card_subsets` need an enumeration built from another set's,
which is the enumeration gap; `Pigeonhole` needs the same guarded `nth` law;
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

### Attempted and blocked (5) — with the exact obstruction

Each was tried against the generic rule and the current term language; the
obstruction is a term or a reduction the kernel does not have, not a proof
ledger could not write.

| pin | obstruction |
| --- | --- |
| `Card_of_unique` | needs `n <= w` from an injection `Range(n) -> Range(w)`; no term names that injection |
| `Card_append`, `Card_partition`, `Pigeonhole` | the goal reads `nth(append(xs, ys), k)` at a **variable** `k`; the reducer fires only at literal indices |
| `Card_subsets`, `Card_remove` | need an enumeration built from another (a map/filter/delete former); `Seq` has `nil`, `cons`, `append` only |

The `Perm` family is a fifth class and a sharper case. `Perm_sign` is a Lean `def`
over `List.Perm` and `FTA_uniqueness` is a Lean theorem about it; restating either
over a ledger `Count`-equality unlinks `exact Test.Seq.FTA_uniqueness`, and the
ledger proof it would then need is prime-factorisation uniqueness. So the eight
`Perm_*` pins and `FTA_uniqueness` cannot be dogfooded without losing FTA
uniqueness, which is why the audit keeps them.

## 3. The irreducible core

Given today's kernel, 14 pins are irreducible and 18 are reducible:

| class | count | needs |
| --- | --- | --- |
| definitional | 11 | a `fold` term former (removes 9); `Image` needs an image former |
| reducer gap | 2 | a guarded symbolic-index reduction rule |
| enumeration | 1 | a term that builds a symbolic-length sequence |
| **irreducible now** | **14** | |

The 8 `from:` definitions (`Pow`, `Min`, `Max`, `PowG`, `PowSeq`, `Image`,
`Class_seq`, `Perm_sign`) are the trust anchor itself, not theorems; `Min` and
`Max` are abbreviations with no laws at all.

## 4. What to change, in the order that pays

1. **Sort-generic `seq_induction`.** One kernel rule, done: it converts
   `Length_nonneg_set` and makes an induction at `Seq (Set Int)` expressible. The
   other six cardinality laws need the entries above, not this rule.
2. **`Perm` as a ledger definition over `Count`.** Removes 8 pins plus
   `Perm_sign`, and turns `FTA_uniqueness` into a provable goal.
3. **A `fold` term former over the operation.** `Pow`, `PowG`, `PowSeq` become
   ledger `def`s; removes 9 definitional pins.
4. **Re-derive** `Exponent_formula`, `Gcd_exponents`, `Lcm_exponents` — removes
   3 more.
5. Optional: a guarded symbolic-index reduction rule retires `Nth_succ` and
   `All_irreducible_cons`; an image/enumeration former retires `Image_*` and
   `Classes_card_of`.

After 1–4 the pins fall from 32 to about 11, and the remaining Lean surface is one
definition layer (`Pow` until step 3, `Image`, `Class_seq`) plus two guarded
successor laws and the six counting laws step 1 does not reach.

## 5. What must stay in Lean

- The opaque carrier `Any`, and the definition each `from:` names.
- A guarded law whose guard the kernel cannot express without a new reduction
  rule. Retiring it means extending the reducer, and that is a soundness change
  reviewed on its own merits, not a convenience.
- Anything the language has no term for: a symbolic-length sequence, an image of
  an enumeration, an operation fold. Each retired pin of this kind needs the term
  former first; a Lean theorem is the marker that the term is missing, not a
  substitute for it.
