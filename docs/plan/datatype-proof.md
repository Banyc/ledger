# A datatype's proof, self-contained: a withdrawn plan

This plan was written to make the code-set encoding's proofs generated rather than spliced, and was
withdrawn with the encoding: `docs/plan/datatype-native.md` replaces both. This file is the record of
what the plan measured, because those measurements are the reason the encoding went rather than got
finished.

## 1. What the plan set out to do

At the point it was written, `data Tree(A) = leaf | node(Tree(A), A, Tree(A))` generated its encoding,
its constructors and its six laws, but not their proofs: `crates/kernel/src/data.rs` spliced one of
three hand-written scripts, renamed onto the declaration's names. The plan was to close that inside
first-order logic, in five stages:

- **S1** classify every declaration the three scripts held, so the work is measured and not guessed.
- **S2** move every declaration that is a library fact into `std/`, where it is stated once.
- **S3** one encoding for every shape: the four-field record with the kid count read from the tag,
  `Shift`/`Unshift` taking a slot, `Kids = {4q+1, 4q+2, 4q+3}`, and the arity-2 and arity-1 blocks
  re-proved against it.
- **S4** re-found the measure on `Card(Domain(t))` so a kid's subtree being strictly smaller needs no
  summand list, which is what made `X_rank_c` per arity.
- **S5** state the six laws once in `std/data/principle.ledger` over `Code` and the constructor graphs,
  with a bridge emitted per declaration.

## 2. What it measured

**The declarations, by class.** 494 at the first measurement: 263 in the arity-2 block, 118 in the
arity-1 block, 113 in the arity-0 block. Every one falls in exactly one of five classes.

| script | (a) library fact | (b) definitional read | (c) proof vocabulary | (d) law | (e) measure | sum |
| --- | --- | --- | --- | --- | --- | --- |
| arity 2 | 36 | 157 | 61 | 6 | 3 | 263 |
| arity 1 | 16 | 82 | 10 | 6 | 4 | 118 |
| arity 0 | 16 | 77 | 10 | 6 | 4 | 113 |

The six laws are 6 of 263. 157 state what the encoding means, and 61 are the proof's own vocabulary —
`Extra`, `Junk`, `Spine_le4`, `Tiled`, `Im`, `Level_of`, `Block_level`, `Block_in`, `Block_keep`,
`Block_seq`, `Rooted` and the lemmas that name them. 51 of the 263 are cited at most once. That
distribution is the plan's own verdict: the mass is a vocabulary the encoding forced, not the
datatype.

**The library facts did move, and that part held.** S2 moved 60 declarations and deleted 4, and the
scripts went 263/118/113 → 229/103/98: `std/set/cardinality` 58 → 73, `std/seq/mod` 22 → 24,
`std/int/order` 32 → 53, `std/int/binary` 25 → 29. No statement moved, `std/main.ledger` checked with 0
refused, `report` printed 0 attributed.

**The measure could be re-founded, and that part held too.** S4 replaced the step that ran `X_rank_c`
into `m = 1 + m1 + m2` with a per-kid decrease stated at each slot, so the induction no longer read a
summand list — the statement an arity-3 shape can also make.

**The interface did not deliver five of the six laws.** S5's `std/data/principle.ledger` could be
instantiated for `Data_induction` and for nothing else: the given each of the other five takes *is* the
shape's own statement, or the conclusion is weaker than the one the shape states. `Data_mem` derives
nothing, `Data_cases` needs the split that proves `X_cases`, `Data_inj` the field readbacks
(`Unshift_left_eq`, `Unshift_right_eq`) — a re-proof of `X_inj` — and `Data_rank_c` the
`Im_count`/`Root_card`/`Rank_append` count. At arity one the interface could not be instantiated at all:
`C1/4`'s fourth hole is a code the constructor does not write, and `Data_rank_c` concludes
`(1 + m1) + m2` where the unary block states `1 + m`.

So the plan's end state was one encoding with three per-shape law bodies still carried as text, arity 3
reached only by widening the record to four slots, and `std/data/tree.ledger` still 258 declarations —
a smaller version of the same cost, not the absence of it.

## 3. Why it was withdrawn

The measurement above says the encoding's cost is its own: 6 laws against 257 declarations of reading,
vocabulary and arithmetic, three blocks for three arities, and a proof per arity because a summand list
cannot be written at an arbitrary one. Making that arithmetic arity-free would have kept every one of
those declarations and added a fourth slot to the record. The declaration-and-schema reading in
`docs/plan/datatype-native.md` §2 states the same six laws in six lines, one given per constructor, at
any arity.

Nothing from the plan's kernel work was wasted: `docs/plan/datatype-solutions.md`'s arity-*k*
instantiation with ordered holes, which S5 needed, is what `data_induction` now uses to instantiate its
principle at a formula with several holes.

## 4. What replaced it

`data_induction` is the principle, admitted by the one trusted item — a declared inductive sort is its
initial algebra — and the emitter writes Lean's own `inductive`, whose recursor Lean's kernel builds and
checks. There is no encoding to prove anything about, so a datatype's file is a `data` line and one law
(`std/data/{tree,list,nat}.ledger`, 13, 13 and 23 lines) and nothing is generated to be proved.
