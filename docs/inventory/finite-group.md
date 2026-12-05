# Finite groups, Lagrange, FLT, and RSA

Plan: `docs/plan/finite-group.md`.

| id | item | files | status |
| --- | --- | --- | --- |
| G0 | sort-polymorphic algebra hierarchy and coset/cyclic layer | `std/algebra/{group,ring,finite,coset,cyclic}.ledger`, `crates/cli/tests/tree.rs` | done |
| G0c | certificate emitter: unresolved `nil` bare, solved `nil` annotated | `crates/certify/src/translate.rs` | done |
| G1 | structural sequence image and `Card_bijection` | `std/set/image.ledger`, `crates/certify/lean/Test/Seq.lean`, `docs/shape.md` | done |
| G2 | `Card_append`, `Card_partition`, `Card_subsets`, `Card_remove` | `std/set/cardinality.ledger`, `crates/certify/lean/Test/Seq.lean` | done |
| G3 | element order, cyclic subgroup order, `Lagrange`, `Group_pow_order` | `std/algebra/{finite,power,cyclic}.ledger` | done |
| G4 | residue class group, `Fermat_unit`, `Fermat` | `std/int/{fermat,residue,valuation,modular}.ledger` | done |
| G5 | `RSA` over `Congruent`/`Pow` | `std/int/rsa.ledger`, `std/int/mod.ledger` | done |
| G6 | review, certify, docs, landing (landed; superseded by the sort/pin train) | `docs/{shape.md,analysis/algebra.md,inventory/finite-group.md}`, `tree.rs` | done |

## Evidence at current `main`

- `std/algebra/group.ledger`: 15 checked.
- `std/algebra/ring.ledger`: 10 checked.
- `std/algebra/finite.ledger`: 32 checked.
- `std/algebra/coset.ledger`: 31 checked.
- `std/algebra/cyclic.ledger`: 14 checked.
- `std/algebra/power.ledger`: 86 checked.
- `std/set/image.ledger`: 28 checked.
- `std/set/cardinality.ledger`: 22 checked.
- `std/int/fermat.ledger`: 43 checked.
- `std/int/rsa.ledger`: 35 checked.
- `std/` has no `axiom`; no `source: lean` names a group, Lagrange, FLT, or RSA theorem.
- The structural pins are list/set/arithmetic laws: `Image_*`, `Card_*`, `Pigeonhole`,
  `Length_nonneg_set`, `Classes_card_of`, `PowG_*`, `PowSeq_*`, `Pow_zero/succ`, plus the
  pre-existing sequence/FTA facts.

## Review findings fixed

- `Normal_subgroup_on` was vacuous (`P => P`); it now uses `Right_coset` and states
  `Coset(A,O,H,g) = Right_coset(A,O,H,g)` for every `g`.
- `std/algebra/coset.ledger`'s header said the partition has three conjuncts; it has
  two, with subset-ness by construction.
- The docs no longer say FLT/RSA are outside `std/`; the library-root list and the
  RSA derivation are in `docs/shape.md`; this inventory no longer marks G1–G5 pending.

## Review

Adversarial review returned SOUND at `0f944349`; the final landing commit is this
inventory status change. All gates were rerun before landing.
