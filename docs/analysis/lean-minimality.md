# Lean pin minimality

`std/` holds no `source: lean:` law and no `from:` name from
`crates/certify/lean/Ledger.lean`: every declaration is a ledger definition or a ledger
proof, and no definition is trusted. The audit asked of each pin whether the tree could
prove it; §2 records how each one closed.

The design says Lean supplies only the core the ledger cannot prove (`docs/shape.md`
§2.5), so the list below is measured against that rule, not against what a theorem
prover could do.

## 0. The surface

No file under `std/` carries a `source: lean:` pin and no term there cites a
`from: lean:` name: 0 pins, 0 `from:`.

`ledger rules` list 38, `ledger primitives` lists 5, and
`ledger check std/main.ledger` checks 1404 declarations with 0 refused.
`ledger report std/main.ledger` ends `tree: 1168 proved, 0 attributed`.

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

## 1. Why a pin existed

A pin stood for a witness the tree could not name: a block enumeration each inside a
`forall ... some ...`, which no term reaches and which the count's own induction answers
one index at a time (§2.2). The reason is retired, and so is the pin count.

No pin was definitional: `Image` is a `def` over `of_fn` and `s_union`. None was a
dogfooding or a derived gap: `Perm_sign` is a `def` over `Perm`, `Map` and
`product`, so `FTA_uniqueness` and `Exponent_formula` are ledger proofs. §2.3 names
the former or rule that holds each of those classes.

## 2. The last two, closed

No pin stands: the last two closed as ledger proofs, so `std/` attributes nothing.

### 2.1 What retired `Card_subsets`

`std/set/cardinality.ledger:1110` states

```
all A in power_set(power_set(Z)): all B in power_set(power_set(power_set(Z))):
  all xs in Seq (Set Int): all n in Z:
  Card_of(A, xs, n) => (all C in B: all x in C: x in A) =>
  some q in Z: Card(Seq (Set (Set Int)), B, q)
```

It is now a ledger proof, and the statement is the one the pin carried, byte for byte. `std/set/subsets.ledger`
writes the terms the count reads: `Sub(xs, j)` is the subset of the set `xs` reads that keeps the
entry at every index whose bit is set, `Bit` is the block predicate over `Pow(2, k)` that
`std/int/binary.ledger` proves the halving of, and `Sub_enum(xs) = of_fn(Pow(2, length(xs)), j, Sub(xs, j))`
is the power set's enumeration. Its two laws are induction over `xs`, halving the index:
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

The Lean statement it replaced was proved from `B.Finite.toFinset.val.toList`, an enumeration the
excluded middle picks; the ledger proof writes one.

`Card_remove` is the one place a `cond` entry carries a proof: `Removed(ys, n, k)`
drops the entry at `k` by writing `nth(ys, j + 1, {})` from `k` on, which shifts the index
instead of filtering the enumeration.

### 2.2 `Card_partition`

`std/set/cardinality.ledger:1046` states

```
all Blocks in power_set(power_set(power_set(Z))): all xs in Seq (Set (Set Int)):
  all P in power_set(power_set(Z)): all q in Z: all m in Z:
  Card_of(Blocks, xs, q) =>
  (all k in Range(q): Card(Seq (Set Int), nth(xs, k, {}), m)) =>
  (all k in Range(q): all j in Range(q): k = j || (all u in nth(xs, k, {}): !(u in nth(xs, j, {})))) =>
  (all k in Range(q): all x in nth(xs, k, {}): x in P) =>
  (all x in P: some k in Range(q): x in nth(xs, k, {})) =>
  Card(Seq (Set Int), P, m * q)
```

`Card_of(Blocks, xs, q)` enumerates the `q` blocks, and the conclusion counts `P` at
`m * q`, so its witness is the concatenation of the `q` block enumerations. Each block's
enumeration is a `some ys` inside `all k in Range(q)`, which reads as a function out of a
`forall ... some ...` — but a witness needs one block at a time, and the enumeration is
finite. `Blocks_count` induces on `xs` at `Seq (Set (Set Int))` with the count at
`m * length(z)`: `Card_partition` reads `length(xs) = q` for `q` first, so the hypotheses
are the range's own `length` and the induction names `m` alone.

The step's `some_elim` is the head block's `Card` witness read at index `0`, a `some`
reached at a concrete index and not under a quantifier, and the tail's is the induction's
hypothesis at `Tail_union(ws, Q)`, the members the tail's blocks cover; `Card_append_at`
concatenates the head's enumeration with it, and `Q = a | Tail_union(ws, Q)` follows from
the cover. No witness is selected per index, so no former out of the bounded
`forall ... some` is read, and `gfold` is not needed either: `append` composes two
enumerations at a step, which is the induction.

The induction carries one conjunct besides the count: the block sequence's length is not
negative. Index `0` of a `cons` is in `Range(length(cons(a, ws)))` only there, and
`data_induction` concludes over the sort's own constant, so `std/seq`'s
`Length_nonneg` — one statement over `carrier A` at every element sort — is a law this lemma's own
sort cannot name where that sort is unpinned; where it is written the premise is dischargeable, and
it is carried here because dropping it changes the law's signature and its callers.

### 2.3 What holds each retired class

| class | former or rule | what the tree holds |
| --- | --- | --- |
| index-body former | `of_fn(k, x, t)` with `of_fn_length`, `of_fn_nth` | `Image` is `of_fn(length(xs), j, s_union(...))` and `Class_seq(n)` is `of_fn(n, j, Class(j, n))`, so `Image_length`, `Image_nth` and `Classes_card_of` are ledger proofs |
| `s_union` | the definition `S_union(S)` in `std/set/terms.ledger`, with `s_union_in` and `s_union_out` the named theorems over it, read with `set_ext` | an empty family's union is `{}` and a singleton's is its member, which is the single-valuedness `Image_nth` states as a premise |
| conditional | `cond(c, a, b)`, its two equations the named theorems `cond_pos` and `cond_neg` | `Min(a, b) = cond(b < a, b, a)` and `Max` are `def`s with their laws proved, `Nat_abs(v) = cond(v < 0, 0 - v, v)`, and `Removed` drops one index |
| induction holes | `data_induction`, generic in the element sort | `Length_nonneg` is its proof over `carrier A` at every element sort; `Gcd_exponents` and `Lcm_exponents` read `Divides_Pow` |
| `Distinct` | `def Distinct(xs)` with `Distinct_bound` | `Pigeonhole` is the bound at `length(ys) = n + 1`, and `Card_of_unique` is it both ways since `Card_of`'s fourth conjunct makes each enumeration distinct |
| a subsequence, and a power set from an enumeration | `filter(xs, y, F)` with `filter_in`, `filter_out`, `filter_distinct`; `Sub(xs, j)` over `Bit`, with `Sub_covers` and `Sub_distinct` | `Card_subsets` is a ledger proof: the filtered power set enumeration is `B`'s (§2.1), and `Removed` is a filter written as `cond` without one |
| `Map` and `Nat_abs` | `of_fn` over `Nat_abs` | `Map(xs) = of_fn(length(xs), j, Nat_abs(nth(xs, j, 0)))` and `Perm_sign(xs, ys) = Perm(Map(xs), Map(ys)) && product(xs) = product(ys)` are `def`s |
| the count law | `Count_map_val` with `Count_map_transfer` | `FTA_uniqueness` and `Exponent_formula` are ledger proofs: a count at a positive irreducible is the exponent, its converse is `Count_map_exists` and `Val_unique`, and `Count_map_not_prime` makes a value off the irreducibles count `0` |
| a count over an append | `append_length`, `Append_index` | `Card_append_at` is a ledger proof at every element sort, with the two counts' non-negativity as premises a length can supply only at a sort a formula names; `Card_append` is its `Set Int` reading, and the count has one proof, which every element sort reads |
| a witness under a bound index | `data_induction` at the block sort, with `Card_append_at` and `Blocks_split` | `Card_partition` is a ledger proof: `Blocks_count` eliminates one block's `Card` witness at a concrete index and prepends it to the tail's count, so no former selects a witness from under `all k in Range(q)` (§2.2) |
| a guarded sequence law | `nth_cons_succ`, `nth_cons_zero` | `Nth_succ` and `All_irreducible_cons` are ledger proofs, and `Perm` is a `def` over `Count` |

## 3. What a removal costs

1. **A function former out of a bounded `forall ... some`.** One term reaching a
   family's own enumerations, or a rule that carries a witness out of `all k in
   Range(q): some ys: ...` under a name the conclusion may read. No statement in the tree
   needs it: a family is finite and enumerated, so a proof reads one index per step
   (§2.2), and the shape a count law under a constructor needs is the count's own
   induction, not a witness.
2. **A filter or subset former.** Landed: `filter(xs, y, F)` with `filter_in`, `filter_out`
   and `filter_distinct`, so the length of a filtered sequence is the number of members and
   not an index bound, and the subset enumeration `Sub_enum` with `Sub_covers` and
   `Sub_distinct`, so a set of subsets is counted by `B`'s own membership (§2.1). `Perm`'s
   missing `length` conjunct still names a sum the tree has no law for.

Neither term is a convenience a lemma could replace: a lemma states a law over terms the
language has, and no term names the witness of a `some` under a bound variable. A former out
of `all k in Range(q): some ys: F(k, ys)` would be a choice principle — it selects a witness
per `k` from a statement that only says one exists. `Card_partition` did not need one, so
neither term is traded for a pin: both are recorded as unbuilt, and `std/` cites no theorem.

## 4. What must stay in Lean

- The definitions, and no statement: `Any`, `Ledger.length`, `Ledger.seq_nth`, `Ledger.Range`,
  `Ledger.length_eq`, `Ledger.gfold` and `Ledger.powSeq`, in
  `crates/certify/lean/Ledger.lean`, module `Ledger`, the one library the lakefile builds.
- A guarded law needs no pin: the kernel's rule states it, and the emitted file proves it from
  Lean's own `List` and `Int` library under the range premise the step carries. The emitted
  prelude reads the two guard forms with `Ledger.nonneg_of_guard` and
  `Ledger.toNat_eq_zero_of_not_pos`, so retiring a guarded law means extending the reducer, and
  that is a soundness change reviewed on its own merits, not a convenience.
- A statement whose terms the language has no former for. `std/` has none: the last two
  closed as ledger proofs (§2), so the Lean surface is the seven names above.
