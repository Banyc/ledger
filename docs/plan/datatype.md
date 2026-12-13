# Datatypes as code sets: a withdrawn encoding

This plan was built and then withdrawn. `data X(p…) = c₀ | c₁(fields…)` used to *expand* into a set of
`Seq Int` records with its constructors as `def`s and its six laws as generated lemmas. It now declares
a sort directly; `docs/plan/datatype-native.md` is the plan that replaced it, and `docs/shape.md`
§2.4 is the design that shipped. This file is the record of what the encoding was and of the cost that
withdrew it.

## 1. What the encoding was

A `data Tree(A) = leaf | node(Tree(A), A, Tree(A))` wrote `Tree` as a comprehension over
`power_set(Seq Int * (Int * Seq A))`: one record per constructor application, carrying its address, its
level, a tag and a payload sequence.

- **Thirteen definitions** made the record mean something: `Ok`, `Label`, `Domain`, `Kids`, `Shift`,
  `Unshift`, `Arity`, `Arity_of`, `Level`, `X`, `X_leaf`, `X_node`, `X_rank`.
- **The six laws were lemmas**, each proved from that arithmetic: membership (`_mem`), the case split
  (`_cases`), injectivity (`_inj`), disjointness (`_disjoint`), the rank's equations (`_rank_c`) and
  induction (`_induction`) over a rank relation built on `Card(Domain)`.
- **The proofs were text, not generation.** `crates/kernel/src/data_script.ledger` (arity 2),
  `data_script_unary.ledger` (arity 1) and `data_script_nullary.ledger` (arity 0) were three
  hand-written derivations, spliced in at the declaration and renamed onto its names, with `# @@`
  section markers around each arity's block. `data.rs` was 1,253 lines and dispatched on shape at 18
  `Variant::` sites.
- **A `data` line was a macro.** `Decl::Data` never reached the replay: `kernel::data::expand` turned
  it into the `Vec<Decl>` of the block, and `schedule::build` spliced that in before ordering.

## 2. What it cost, measured

At its last revision the three blocks were 8,158, 2,874 and 2,459 lines — 13,491 lines of proof text —
holding 240, 101 and 96 `lemma` or `def` declarations.

| shape | the block | a declaration's carried declarations |
| --- | --- | --- |
| arity 2 (`Tree`) | `data_script.ledger` | 242: 24 `def`s and 218 proved lemmas |
| arity 1 (`List`) | `data_script_unary.ledger` | its own 101-declaration block, no line shared with the above |
| arity 0 (`Nat`) | `data_script_nullary.ledger` | its own 96-declaration block |

So one datatype cost about 270 declarations where the declaration itself is one line, and a second
datatype of another shape cost another block: the three blocks shared twelve declaration *names* and no
proof text.

`docs/plan/datatype-proof.md` classified every one of those declarations, and the classification is the
argument: of the 263 in the arity-2 block, 157 state what the encoding means and 61 are the proof's own
vocabulary (`Junk`, `Tiled`, `Im`, `Block_*, Rooted`, …), against 6 that are the datatype's laws. The
mass is about the coding, not about the sort.

## 3. Why it was withdrawn

**Arity above two had no address.** `Kids(t, q) = {2q, 2q+1}` gives a binary node two children and a
successor shape `q + 1`. A third recursive field has no address to hold, so
`data Tern(A) = z | t(Tern(A), A, Tern(A), Tern(A))` was refused with `fork has 3 recursive fields`,
and the width guard that refused it was the arithmetic's, not the language's.

**Each arity was a second encoding.** The one-kid port was not a rename: the unary block pinned the kid
slot in two definitions of its own, and `Kids(t, q) = {p in Domain(t): p = 2q}` with `Ok`'s closure
`q = 2p || q = 2p + 1` admitted a set whose root carried a stray chain `3, 6, 12, …` as a second kid —
`Card(Kids(t, 1), 1)` forced `2`, `Arity`'s row counted one kid, and no `Ok` conjunct refused it. That
measurement is why `X_cases` was per shape and why `Arity`, `Level` and `Unshift` are in the definition
list at all.

**The laws could not be stated once.** A lemma's parameter is a value or a predicate, and a citation
could instantiate a predicate only at arity 0 or 1, so a constructor — a function term of arbitrary
arity — could not be passed to a statement. `_cases`, `_induction`, `_mem` and `_disjoint` therefore
stayed per shape, and no amount of kernel work inside the encoding could state them once
(`docs/plan/datatype-solutions.md` measures the three ways out that were considered).

**The encoding was also unsound as stated, twice, and the defects were found in it rather than in the
datatype.** The deleted `tests/refusals/tree_tag_gap.ledger` recorded the first: `Arity` admitted
exactly the two tags the constructors write, and the three-record set `{[1, 1, 5, 0], [2, 2, 0, 0],
[3, 2, 0, 0]}`
satisfied all nine `Ok` conjuncts under the row `!(nth(u, 1) = 0) && nth(u, 2) = 2` while being
neither the leaf nor any `Tree_node(l, x, r)`, so `Tree_cases` was refutable. The tiled level, the
level-indexed sum and the `Ok_payload_at` step were the same kind of repair: a defect of the address
arithmetic, patched by a stronger conjunct.

## 4. What replaced it

A declaration declares: `data X(p…) = c₀ | c₁(fields…)` writes a sort, one constructor term per clause,
and its principle as a schema over a formula. The three rules are `data_inj`, `data_disjoint` and
`data_induction`; the one new trusted item is that a declared inductive sort is its initial algebra;
`primitives` stays 5 and no axiom is added. Arity is the declaration's, so the four-field `Tern` above
checks and certifies. The emitter writes Lean's own `inductive`, so a second kernel builds the recursor.

`docs/plan/datatype-native.md` §2 states the mechanism and §4 the stages that landed it; the deletion
removed the three scripts, the nine internals (`Ok`, `Label`, `Domain`, `Kids`, `Shift`, `Unshift`,
`Arity`, `Arity_of`, `Level`), `data.rs`'s splice and shape dispatch, and the base-four lemmas the
encoding had added to `std/int/binary.ledger`.
