# Inventory: where a primitive lives, at Mathlib scale

The criterion, decided: a primitive the checker **executes** stays in the kernel enum;
a fact it only **records** becomes a declaration in a module tree. `arith`, `rat_arith`,
`ring` and `nlinarith` are executed, and `well_ordering` is taken as true. Mathlib's stubs and
the Lean development's 6,192 declarations are cited, so they are data in `assumptions/`, never code.

## Decisions

- `assumptions/` is a crate tree with a root `assumptions/main.ledger`, so a fact is declared once and cited by `use` instead of copied into every consumer.
- The tree names the system: `assumptions/mathlib/` for Mathlib stubs, `assumptions/lean/` for the development. `develop/` is renamed; a reader must be able to tell which system a fact came from without opening it.
- The generator emits the `mod` wiring and is checked structurally: `ledger structure assumptions/main.ledger` must refuse a generated file that no `mod` reaches.
- The audit aggregates by the system of a `source:`, and lists names only on request: `imported: 412 (mathlib 391, lean 21)`, full list under `--audit=full`. An unreadable audit is how it starts lying.
- The kernel enum does not grow. Four decided primitives and one axiom are the claim §10 makes, and it stays one sentence.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| Q1 | `assumptions/` becomes a crate tree | `assumptions/{main,zeta,riemann}.ledger`, `crates/cli/tests/machinery.rs` | tree |
| Q2 | the audit aggregates by system, `--audit=full` | `crates/cli/src/{main,output}.rs`, `crates/kernel/src/primitives/*`, `crates/cli/tests/audit.rs` | audit |
| Q3 | the generator emits `lean/` and the `mod` wiring | `crates/generate/src/*.rs`, `crates/cli/tests/generate.rs`, `tests/machinery/generated/*` | generator |

## Queue

- Q1, Q2, Q3 in parallel: the three file sets are disjoint.

## Not in this inventory

- Any Mathlib stub. This train makes the tree that will hold them; generating 200,000 of them is a later item with its own audit problem.

## Status

- Q1, Q2, Q3 landed: `assumptions/` is a crate tree, the audit counts by system with `--audit=full`, and `gen` emits `lean/` plus the `mod` wiring and checks the tree it emits.
- Not a defect, checked: the audit cannot under-report — the summary count and `--audit=full`'s list come from one map, and a `source:` with no `:` still counts and still prints.
