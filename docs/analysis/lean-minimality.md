# Lean pin minimality

`std/` holds 1 `source: lean:` law and no `from:` name from
`crates/certify/lean/Test/Seq.lean`. It is a counting law in
`std/set/cardinality.ledger`; every other declaration is a ledger definition or a
ledger proof, and no definition is trusted. The audit asks of each pin whether the tree
can prove it, and what blocks it where it cannot.

The design says Lean supplies only the core the ledger cannot prove (`docs/shape.md`
§2.5), so the list below is measured against that rule, not against what a theorem
prover could do.

## 0. The surface

| file | pins |
| --- | --- |
| `std/set/cardinality.ledger` | `Card_partition` |

`ledger rules` lists 64, `ledger primitives` lists 5, and
`ledger check std/main.ledger` checks 940 declarations with 0 refused.

Every declaration a `from:` clause would carry is a ledger `def`: `Pow`, `Min`, `Max`, `PowG`,
`PowSeq`, `Class_seq`, `Image`, `Map`, `Nat_abs`, `Perm_sign` and `Removed`, and `Perm` is a
`def` over the count `std/int/valuation.ledger` carries.

### 0.1 The decision procedures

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
| a witness for block enumerations each inside a `forall ... some ...` | 1 | no — `some_elim` gives one witness at one occurrence, and no term names the witness of a `some` under a bound variable (§2.1) |
| | **1** | |

No pin is definitional: `Image` is a `def` over `of_fn` and `s_union`. None is a
dogfooding or a derived gap: `Perm_sign` is a `def` over `Perm`, `Map` and
`product`, so `FTA_uniqueness` and `Exponent_formula` are ledger proofs. §2.3 names
the former or rule that holds each of those classes.

## 2. The pins, measured

### 2.1 What retired `Card_subsets`

`std/set/cardinality.ledger:648` stated

```
all A in power_set(power_set(Z)): all B in power_set(power_set(power_set(Z))):
  all xs in Seq (Set Int): all n in Z:
  Card_of(A, xs, n) => (all C in B: all x in C: x in A) =>
  some q in Z: Card(Seq (Set (Set Int)), B, q)
```

It is now a ledger proof, and the statement is the pin's byte for byte. `std/set/subsets.ledger`
writes the terms the count reads: `Sub(xs, j)` is the subset of the set `xs` reads that keeps the
entry at every index whose bit is set, `Bit` is the block predicate over `Pow(2, k)` that
`std/int/binary.ledger` proves the halving of, and `Sub_enum(xs) = of_fn(Pow(2, length(xs)), j, Sub(xs, j))`
is the power set's enumeration. Its two laws are `seq_induction` over `xs`, halving the index:
`Sub_covers` (every subset is the entry at an index below the width) and `Sub_distinct` (two indices
below the width read two subsets, with `Bit`'s parity deciding which half moves).

The witness is then computable and names no choice: `filter(Sub_enum(xs), u, u in B)` keeps the
entries `B` holds, and its four `Card_of` conjuncts are `filter_in`, `filter_out`,
`filter_distinct`, `Sub_enum_covers` and `Sub_enum_distinct`. `Card_member_read` and
`Card_of_counts` are the two `Card_of` readings the four conjuncts write at `length(xs)` and at a
count variable. The three facts §2 measured as missing are all in the tree now: `0 < Pow(2, n)` at
`n in Nonneg` is `Pow_two_pos_at`, the index of a subset needs no `gfold` because the entry is a
comprehension over the enumeration, and the binary uniqueness is `Sub_distinct`'s `Bit_digit` and
`Head_digit` over `Division`.

The pin proved the same statement from `B.Finite.toFinset.val.toList`, an enumeration the excluded
middle picks; the ledger proof writes one.

`Card_remove` is the one place a `cond` entry carries a proof: `Removed(ys, n, k)`
drops the entry at `k` by writing `nth(ys, j + 1)` from `k` on, which shifts the index
instead of filtering the enumeration.

### 2.2 `Card_partition`

`std/set/cardinality.ledger:631` states

```
all Blocks in power_set(power_set(power_set(Z))): all xs in Seq (Set (Set Int)):
  all P in power_set(power_set(Z)): all q in Z: all m in Z:
  Card_of(Blocks, xs, q) =>
  (all k in Range(q): Card(Seq (Set Int), nth(xs, k), m)) =>
  (all k in Range(q): all j in Range(q): k = j || (all u in nth(xs, k): !(u in nth(xs, j)))) =>
  (all k in Range(q): all x in nth(xs, k): x in P) =>
  (all x in P: some k in Range(q): x in nth(xs, k)) =>
  Card(Seq (Set Int), P, m * q)
```

`Card_of(Blocks, xs, q)` enumerates the `q` blocks, and the conclusion counts `P` at
`m * q`, so its witness is the concatenation of the `q` block enumerations. Each block's
enumeration is a `some ys` inside `all k in Range(q)`, so a witness needs a function out
of a `forall ... some ...`, and `some_elim` gives one witness at one occurrence whose
name is barred from the block's conclusion. No term concatenates them either: `append`
is binary, `of_fn(k, x, t)` writes one body per index, `repeat` repeats one entry, and
`gfold` folds the sequence's own entries, which are the blocks and not their
enumerations.

The filter former retires neither obstruction: it reads one sequence, and this pin needs one sequence
per block. The concatenation itself is a term — `gfold(Seq (Set Int), Append_op, nil, of_fn(q, k, y_k))`
for an operation `Append_op` over `Seq (Set Int)` — so what is missing is not the fold but `y_k`: the
block's enumeration is the witness of `some ys` inside `all k in Range(q)`, and no term reads a
witness out of that. The one trade that would close it is a former that selects one, which is a choice
principle; §3 records it as not taken.

### 2.3 What holds each retired class

| class | former or rule | what the tree holds |
| --- | --- | --- |
| index-body former | `of_fn(k, x, t)` with `of_fn_length`, `of_fn_nth` | `Image` is `of_fn(length(xs), j, s_union(...))` and `Class_seq(n)` is `of_fn(n, j, Class(j, n))`, so `Image_length`, `Image_nth` and `Classes_card_of` are ledger proofs |
| `s_union` | `s_union_in`, `s_union_out`, read with `set_ext` | an empty family's union is `{}` and a singleton's is its member, which is the single-valuedness `Image_nth` states as a premise |
| conditional | `cond(c, a, b)` with `cond_pos`, `cond_neg` | `Min(a, b) = cond(b < a, b, a)` and `Max` are `def`s with their laws proved, `Nat_abs(v) = cond(v < 0, 0 - v, v)`, and `Removed` drops one index |
| induction holes | `seq_induction`, generic in the element sort | `Length_nonneg_set` is its proof at `Seq (Set Int)`; `Gcd_exponents` and `Lcm_exponents` read `Divides_Pow` |
| `Distinct` | `def Distinct(xs)` with `Distinct_bound` | `Pigeonhole` is the bound at `length(ys) = n + 1`, and `Card_of_unique` is it both ways since `Card_of`'s fourth conjunct makes each enumeration distinct |
| a subsequence, and a power set from an enumeration | `filter(xs, y, F)` with `filter_in`, `filter_out`, `filter_distinct`; `Sub(xs, j)` over `Bit`, with `Sub_covers` and `Sub_distinct` | `Card_subsets` is a ledger proof: the filtered power set enumeration is `B`'s (§2.1), and `Removed` is a filter written as `cond` without one |
| `Map` and `Nat_abs` | `of_fn` over `Nat_abs` | `Map(xs) = of_fn(length(xs), j, Nat_abs(nth(xs, j)))` and `Perm_sign(xs, ys) = Perm(Map(xs), Map(ys)) && product(xs) = product(ys)` are `def`s |
| the count law | `Count_map_val` with `Count_map_transfer` | `FTA_uniqueness` and `Exponent_formula` are ledger proofs: a count at a positive irreducible is the exponent, its converse is `Count_map_exists` and `Val_unique`, and `Count_map_not_prime` makes a value off the irreducibles count `0` |
| a count over an append | `append_length`, `Append_index` | `Card_append_at` is a ledger proof at every element sort, with the two counts' non-negativity as premises a length can supply only at a sort a formula names; `Card_append` is its `Set Int` reading, and the count has one proof, which every element sort reads |
| a guarded sequence law | `nth_cons_succ`, `nth_cons_zero` | `Nth_succ` and `All_irreducible_cons` are ledger proofs, and `Perm` is a `def` over `Count` |

## 3. What a removal costs

1. **A function former out of a bounded `forall ... some`.** One term reaching the
   blocks' own enumerations, or a rule that carries a witness out of `all k in Range(q):
   some ys: ...` under a name the conclusion may read. It would retire `Card_partition`,
   and it is the shape a count law under a constructor also needs.
2. **A filter or subset former.** Landed: `filter(xs, y, F)` with `filter_in`, `filter_out`
   and `filter_distinct`, so the length of a filtered sequence is the number of members and
   not an index bound, and the subset enumeration `Sub_enum` with `Sub_covers` and
   `Sub_distinct`, so a set of subsets is counted by `B`'s own membership (§2.1). `Perm`'s
   missing `length` conjunct still names a sum the tree has no law for.

Neither remaining term is a convenience a lemma could replace: a lemma states a law over
terms the language has, and no term names the witness of a `some` under a bound variable.
A former out of `all k in Range(q): some ys: F(k, ys)` is a choice principle — it selects a
witness per `k` from a statement that only says one exists — so `Card_partition` keeps its
pin and this trade is recorded rather than closed.

## 4. What must stay in Lean

- The opaque carrier `Any`, and the pin module's `Ledger.length`, `Ledger.nth` and the
  set-bounded `∀`.
- A guarded law whose guard the kernel cannot express without a new reduction rule.
  Retiring it means extending the reducer, and that is a soundness change reviewed on
  its own merits, not a convenience. The successor, the zero, the two append, the five
  `repeat`, the two `powers` and the two `of_fn` laws are the guarded laws the kernel
  carries.
- A statement whose terms the language has no former for: the two of §2. The pins stand
  at 2, and the remaining Lean surface is one statement each.
