# Inventory: one home for the trusted base

The kernel's soundness rests on a rule list, one axiom (`well_ordering`), and the
oracles `arith`, `rat_arith`, `ring` and `nlinarith`. Nothing in the tree names that set: a reader who
wants to doubt the system has to grep for rules that are not inferences. This
train gives the trusted base a home, a closed enumeration, and an audit.

## Decisions

- Every primitive is one value of a closed enum, `kernel/src/primitives`, with an id, the sorts it reads, and one sentence of claim.
- The enum is the only list: `ledger primitives` prints it, and `docs/shape.md` §10 must have one row per id and no others, pinned by a test.
- A primitive is one of two kinds, and the kind is part of the enum: a `decision` (an oracle, which can be wrong by being incomplete) or an `axiom` (a claim taken as true).
- `ledger check --audit` prints, per lemma, the primitives it read. A proof's trust is then a list, not a reading.
- The rule list stays as it is: a primitive is not a rule, and no rule gains a spelling it did not have.
- `well_ordering` keeps its spelling and moves its statement into the registry; the rule and the primitive are the same thing named once.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| U1 | the registry: closed enum, `Rule::primitive`, `ledger primitives`, `check --audit` | `crates/kernel/src/primitives/*.rs` new, `crates/ast/src/decl.rs`, `crates/cli/src/{main,output}.rs`, `crates/kernel/src/lib.rs` | spine |
| U2 | the design says where the trusted base lives | `docs/shape.md` | docs |
| U3 | the registry is pinned: one row per id and an audit fixture | `crates/cli/tests/*.rs`, `tests/machinery/` | fixtures |

## Queue

- U1 first: it is the hub.
- U2 in parallel: `docs/shape.md` is disjoint from U1's files.
- U3 after U1: it pins the shape U1 creates.

## Not in this inventory

- Any analytic primitive beyond the two linear oracles. ζ is not statable yet: it needs a function symbol and a real-valued limit, and each is a new primitive with its own claim. This train builds the place those will go, not the things.
- Relative provability. `std/zeta/mod.ledger` stated what the zero-free region rests on and was removed because it proves nothing, so its claim is made nowhere, and no sentence may say a zero-free region is proved.

## Status

- U1, U2, U3, U4 landed: the registry, `ledger primitives`, `check --audit`, a total `Rule::primitive()`, the doc pin, the audit fixtures, and `std/zeta/mod.ledger`, which was removed because it proves nothing, so its claim is made nowhere.
- Found in review and fixed: `Display for Kind` swallowed `f.width()`, the same defect the id formatter had; the doc pin compared ids only, so a wrong `kind` survived; `tests/machinery/audit.ledger`'s comment claimed three lemmas and the file held two.
- The sorts a primitive reads are pinned: `docs/shape.md` §2.5's third column and
  `Primitive::sorts()` are one list, by `crates/cli/tests/sorts_it_reads.rs`.
