# Lean pin minimality

`std/` holds 2 `source: lean:` laws and no `from:` name from
`crates/certify/lean/Test/Seq.lean`. Both are counting laws in
`std/set/cardinality.ledger`; every other declaration is a ledger definition or a
ledger proof, and no definition is trusted. The audit asks of each pin whether the tree
can prove it, and what blocks it where it cannot.

The design says Lean supplies only the core the ledger cannot prove (`docs/shape.md`
§2.5), so the list below is measured against that rule, not against what a theorem
prover could do.

## 0. The surface

| file | pins |
| --- | --- |
| `std/set/cardinality.ledger` | `Card_partition`, `Card_subsets` |

`ledger rules` lists 63, `ledger primitives` lists 5, and
`ledger check std/main.ledger` checks 884 declarations with 0 refused.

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
| an enumeration of a set whose entries are read off the index and another enumeration | 1 | no — the entry needs a membership test the language has no former for (§2.1) |
| a witness for block enumerations each inside a `forall ... some ...` | 1 | no — `some_elim` gives one witness at one occurrence (§2.2) |
| | **2** | |

No pin is definitional: `Image` is a `def` over `of_fn` and `s_union`. None is a
dogfooding or a derived gap: `Perm_sign` is a `def` over `Perm`, `Map` and
`product`, so `FTA_uniqueness` and `Exponent_formula` are ledger proofs. §2.3 names
the former or rule that holds each of those classes.

## 2. The pins, measured

### 2.1 `Card_subsets`

`std/set/cardinality.ledger:622` states

```
all A in power_set(power_set(Z)): all B in power_set(power_set(power_set(Z))):
  all xs in Seq (Set Int): all n in Z:
  Card_of(A, xs, n) => (all C in B: all x in C: x in A) =>
  some q in Z: Card(Seq (Set (Set Int)), B, q)
```

`Card(Seq (Set (Set Int)), B, q)` needs an enumeration of a set of subsets, and each
entry of it is determined by which of `A`'s entries the subset holds: the entry at `j`
is the member of `B` that holds exactly the entries of `A` the index `j` selects. The
language has no former that writes it. `of_fn(k, x, t)` writes every index of a count,
so a `cond` entry chooses a member and does not drop an index; `repeat(a, k)` writes
one entry; `gfold` and `powers` fold one element's iterates. An entry read off an index
and a membership test is a function or filter former, and neither is in the surface.

`Card_remove` is the one place a `cond` entry carries a proof: `Removed(ys, n, k)`
drops the entry at `k` by writing `nth(ys, j + 1)` from `k` on, which shifts the index
instead of filtering the enumeration.

### 2.2 `Card_partition`

`std/set/cardinality.ledger:607` states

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

### 2.3 What holds each retired class

| class | former or rule | what the tree holds |
| --- | --- | --- |
| index-body former | `of_fn(k, x, t)` with `of_fn_length`, `of_fn_nth` | `Image` is `of_fn(length(xs), j, s_union(...))` and `Class_seq(n)` is `of_fn(n, j, Class(j, n))`, so `Image_length`, `Image_nth` and `Classes_card_of` are ledger proofs |
| `s_union` | `s_union_in`, `s_union_out`, read with `set_ext` | an empty family's union is `{}` and a singleton's is its member, which is the single-valuedness `Image_nth` states as a premise |
| conditional | `cond(c, a, b)` with `cond_pos`, `cond_neg` | `Min(a, b) = cond(b < a, b, a)` and `Max` are `def`s with their laws proved, `Nat_abs(v) = cond(v < 0, 0 - v, v)`, and `Removed` drops one index |
| induction holes | `seq_induction`, generic in the element sort | `Length_nonneg_set` is its proof at `Seq (Set Int)`; `Gcd_exponents` and `Lcm_exponents` read `Divides_Pow` |
| `Distinct` | `def Distinct(xs)` with `Distinct_bound` | `Pigeonhole` is the bound at `length(ys) = n + 1`, and `Card_of_unique` is it both ways since `Card_of`'s fourth conjunct makes each enumeration distinct |
| `Map` and `Nat_abs` | `of_fn` over `Nat_abs` | `Map(xs) = of_fn(length(xs), j, Nat_abs(nth(xs, j)))` and `Perm_sign(xs, ys) = Perm(Map(xs), Map(ys)) && product(xs) = product(ys)` are `def`s |
| the count law | `Count_map_val` with `Count_map_transfer` | `FTA_uniqueness` and `Exponent_formula` are ledger proofs: a count at a positive irreducible is the exponent, its converse is `Count_map_exists` and `Val_unique`, and `Count_map_not_prime` makes a value off the irreducibles count `0` |
| a count over an append | `append_length`, `Append_index` | `Card_append` is a ledger proof at every element sort, and no per-sort lemma of the count is stated |
| a guarded sequence law | `nth_cons_succ`, `nth_cons_zero` | `Nth_succ` and `All_irreducible_cons` are ledger proofs, and `Perm` is a `def` over `Count` |

## 3. What a removal costs

1. **A function former out of a bounded `forall ... some`.** One term reaching the
   blocks' own enumerations, or a rule that carries a witness out of `all k in Range(q):
   some ys: ...` under a name the conclusion may read. It would retire `Card_partition`,
   and it is the shape a count law under a constructor also needs.
2. **A filter or subset former.** One term whose entry at `j` is a member of a set by a
   membership test over another enumeration, so the length is the number of members and
   not an index bound. It would retire `Card_subsets`, and it is the term `Perm`'s
   missing `length` conjunct also names: the length of a sequence is the sum of its
   counts over the values it reads, and that sum is not a term.

Both are one kernel term with its guarded laws, and neither is a convenience a lemma
could replace: a lemma states a law over terms the language has, and no term names the
enumeration either pin concludes.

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
