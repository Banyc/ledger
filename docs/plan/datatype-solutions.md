# Closing the datatype proof: three solutions, and the one that survived

This file was written to close the code-set encoding's proof problem. The encoding is withdrawn
(`docs/plan/datatype.md`), so two of the three solutions went with it; the third, a kernel capability and
not a proof about a coding, is what the language uses today.

## The blocker that was measured

The six datatype laws could not be stated once, for two reasons, both in the kernel:

- a lemma's parameter is a value or a predicate (`crates/ast/src/decl.rs`), and a constructor is a
  function term, so a law could not take one;
- a citation could instantiate a predicate only at arity 0 or 1 (`crates/kernel/src/subst.rs`), so a
  constructor's four-field graph could not fill a hole.

So `_cases`, `_induction`, `_mem` and `_disjoint` stayed per shape, and the per-shape text in
`data_script*.ledger` could not be replaced by citations.

## Solution A — instantiation at arity k, with ordered holes: shipped

A citation to a `P/n` parameter passes the formula and names its `n` holes, in the order the parameter
applies them. `predicate_hole` became `predicate_holes(body, arity, bound, defined, holes)`: exactly
`arity` entries, distinct, each free in the formula, every other free variable bound by the enclosing
scope; arity 0 and arity 1 keep their behaviour and their messages, including the convenience that reads
the single free variable when no hole is named. The substitution generalises by repeating what arity 1
already did — a capture-avoiding rename per hole — so every instance is still a first-order formula, the
rule list still checks every step, and no axiom is added.

It shipped as `kernel::subst::predicate_holes` with its four refusals pinned: the wrong count
(`two_argument_predicate`), a hole named twice (`predicate_hole_twice`), a hole that is not free
(`predicate_hole_not_free`), and a free variable that is neither (`predicate_hole_left_free`).
`data_induction` is the caller: the principle is a schema over a formula, instantiated at each
constructor with the ordered holes.

What A was written *for* — the `std/data/principle.ledger` interface that stated the six laws once over
`Code` — did not survive, because five of the six laws could not be discharged from it
(`docs/plan/datatype-proof.md` §2). The capability outlived its first customer.

## Solution B — a proof generator, no language change: withdrawn

The generator would compose the per-shape proofs instead of splicing them, from four step schemas:
membership by comprehension, a record read per field, kid decomposition per recursive slot, and the tag
and arity row. It needed no kernel change and reached the same end state as A, at several times the
cost: each schema is a small prover over the step language, and every composed declaration had to
reproduce a proof the script already proved by hand.

It went with the encoding: there is no record to read, no kid to decompose and no arity row to write,
so there is nothing for a schema to compose.

## Solution C — one encoding and arity 3, laws stay per shape: withdrawn

Two measured pieces: finish the four-field heap for all three shapes (`Shift`/`Unshift` taking a slot,
`Kids = {4q+1..3}`), deleting the unary and nullary blocks; and admit arity 3 by widening the closure to
`q = 4p+1 || q = 4p+2 || q = 4p+3`, which removes the width guard and re-proves the 70
constructor-naming declarations over the slot family `s in {4,5,6}`.

It was complete in itself and delivered the encoding and the arity-3 acceptance criterion, but it left
the six law bodies per shape, as text, because the language could not state them once. That is the cost
the withdrawal measured rather than paid: `docs/plan/datatype-native.md` reaches arity 3 and the six laws
without a record at all.

## What the three decided

Solutions A, B and C all assumed the encoding was the thing to keep. The measurement that ended them is
`docs/plan/datatype.md` §2: 6 of 263 declarations in the arity-2 block are the datatype's laws. A
declaration that declares a sort, and a principle that is a schema over a formula, need none of them.
