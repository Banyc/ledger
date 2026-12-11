# Inventory: complete the chain, and count what it assumes

`std/zeta/mod.ledger` composed the five steps of the 2026 proof into
`No_zero_with_real_part_above_one`, and stated what a zero-free region would rest on. It was honest
and it was unfinished: a lemma that restated on only `given` premises audited as reading **no
primitive**, so the one number a reader looks at said "assumes nothing" about a file that assumed
all of analysis. It was removed because it proves nothing, so its claim is made nowhere.

## Decisions

- The audit counts a lemma's premises as well as its primitives: a lemma with `given` steps reports them by their statement, and a lemma with neither says `nothing`.
- The count is the audit's whole job. A lemma that reads no primitive but rests on `given` premises must never print `none` again.
- The chain is a library lemma: `std/zeta/mod.ledger` carried the composition and was removed because it proves nothing, so its claim is made nowhere.
- `No_zero_with_real_part_above_one` is a lemma whose conclusion is conditional on its givens, and no file, comment, or document may write it as an unconditional proof of the Riemann hypothesis.
- The analytic givens stay givens. Turning the Euler product into an axiom primitive would move the same trust into the registry and make the audit look cleaner while the system got no stronger; it is refused.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| V1 | the audit counts premises, not only primitives | `crates/cli/src/{main,output}.rs`, `crates/kernel/src/check.rs` or `primitives/`, `crates/cli/tests/` | spine |
| V2 | the chain is a library lemma, and the note cites it | `lib/riemann.ledger` new, `tests/notes/analysis/riemann.ledger`, `crates/cli/tests/machinery.rs` | library |
| V3 | the design records what the audit counts | `docs/shape.md` | docs |

## Queue

- V1 first: the output format is what V2's fixtures assert.
- V3 in parallel: `docs/shape.md` is disjoint.
- V2 after V1.

## Not in this inventory

- A function symbol for `zeta`, a real sort, and a limit. Each is a primitive with its own claim, and together they are the next train's subject, not this one's.
- Any statement that the Riemann hypothesis has been proved here. What is checked is a composition whose givens are the analysis.

## Status

- V1, V2, V3 landed: the audit counts premises and citation chains, and `std/zeta/mod.ledger` carried the composition and was removed because it proves nothing, so its claim is made nowhere.
- Found in review and fixed: a lemma whose trust arrives through a citation printed `nothing`; three live instances, `Half_between`, `Induction`, and one nobody reported. `Subset_id` prints `nothing` still, and now it is true: rules alone.
- Not propagated by design: a citing proof supplies the premises itself, so `Induction` reports `arith, well_ordering` and no given.
- Open: `zeta` as a term needs a function symbol in `std/` and a limit, each a new primitive with its own claim. Everything upstream of that is in place.
