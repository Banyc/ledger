# Cardinality, quotients, functions, exponents

Plan: `docs/plan/expressiveness.md`.

| id | item | files | status |
| --- | --- | --- | --- |
| E1 | generic `nth` explicit fallback and `Card(S,A,n)` | `crates/kernel/src/{env,reduce}.rs`, `std/set/cardinality.ledger`, `std/main.ledger`, `crates/cli/tests/tree.rs` | done |
| E2 | pairs, relations, equivalence, quotient, the two `power_set` rules (both since retired: named theorems over `Power_set` in `std/set/terms.ledger`) | `crates/ast/src/decl.rs`, `crates/kernel/src/rules/mod.rs`, `crates/kernel/src/rules/sets.rs`, `crates/certify/src/emit/mod.rs`, `crates/certify/src/emit/sets.rs`, `crates/certify/src/emit/structure.rs`, `std/set/relation.ledger`, `std/set/mod.ledger`, `crates/cli/tests/tree.rs`, `docs/shape.md` | |
| E3 | functional relations and bijections | `std/set/function.ledger`, `std/set/mod.ledger`, `crates/cli/tests/tree.rs` | done |
| E4 | `Pow`, valuations, exponent formulas | `crates/certify/lean/Ledger.lean`, `std/int/valuation.ledger`, `std/int/factorization.ledger`, `std/int/mod.ledger`, `docs/plan/expressiveness.md`, `crates/cli/tests/tree.rs` | done |
| E5 | docs and release gate | `docs/shape.md`, `docs/analysis/algebra.md` | done |
| E6 | shape-rule soundness gate | `crates/kernel/src/subst.rs`, `crates/cli/tests/certify.rs`, `tests/shape/**`, `docs/shape.md` | done |

## Status

- E2 landed: `std/set/relation.ledger`, 46 checked, with `power_set_in` and `power_set_out`. Both rules
  are since retired: the two facts are named theorems over the comprehension definition `Power_set` in
  `std/set/terms.ledger`, and `std/set/relation.ledger` cites them as lemmas.
- Found in review and fixed: both power-set emitters wrote `Set.mem_powerset_iff.mpr` and `.mp`,
  names Lean does not have, so `certify std/main.ledger` refused five steps of
  `std/set/relation.ledger`. `Set.mem_powerset_iff` takes its two sets explicitly, so the emitters
  now write `(Set.mem_powerset_iff _ _).mpr` and `.mp`, and the emit test pins that text.
- Routed, not this train: a cyclic sort is reported to recurse without bound in
  `crates/kernel/src/sort.rs`. E2 reaches no such sort.
