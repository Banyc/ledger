# Finite groups, Lagrange, FLT, and RSA

Plan: `docs/plan/finite-group.md`.

| id | item | files | status |
| --- | --- | --- | --- |
| G0 | sort-polymorphic algebra hierarchy and coset/cyclic layer | `std/algebra/{group,ring,finite,coset,cyclic}.ledger`, `crates/cli/tests/tree.rs` | done |
| G0c | certificate emitter: unresolved `nil` bare, solved `nil` annotated | `crates/certify/src/translate.rs` | done |
| G1 | structural sequence image and `Card_bijection` | `std/set/image.ledger`, `crates/certify/lean/Ledger.lean`, `docs/shape.md` | done |
| G2 | `Card_append`, `Card_partition`, `Card_subsets`, `Card_remove` | `std/set/cardinality.ledger`, `crates/certify/lean/Ledger.lean` | done |
| G3 | element order, cyclic subgroup order, `Lagrange`, `Group_pow_order` | `std/algebra/{finite,power,cyclic}.ledger` | done |
| G4 | residue class group, `Fermat_unit`, `Fermat` | `std/int/{fermat,residue,valuation,modular}.ledger` | done |
| G5 | `RSA` over `Congruent`/`Pow` | `std/int/rsa.ledger`, `std/int/mod.ledger` | done |
| G6 | certify, docs, landing | `docs/{shape.md,analysis/algebra.md,inventory/finite-group.md}`, `tree.rs` | done |

## Evidence at current `main`

- `std/algebra/group.ledger`: 15 checked.
- `std/algebra/ring.ledger`: 10 checked.
- `std/algebra/finite.ledger`: 31 checked.
- `std/algebra/coset.ledger`: 32 checked.
- `std/algebra/cyclic.ledger`: 14 checked.
- `std/algebra/power.ledger`: 95 checked.
- `std/set/image.ledger`: 30 checked.
- `std/set/cardinality.ledger`: 110 checked.
- `std/int/fermat.ledger`: 43 checked.
- `std/int/rsa.ledger`: 23 checked.
- `std/` has no `axiom`; no `source: lean` names a group, Lagrange, FLT, or RSA theorem.
- The pin is 0 (`docs/analysis/lean-minimality.md` §0): `Card_partition` and
  `Card_subsets` are ledger proofs in `std/set/cardinality.ledger`, and no `from:` name is left.
  `length_nonneg_set`, `PowG_*`, `PowSeq_*`, `Pow_zero`, `Pow_succ`, `Card_append`,
  `Card_of_unique`, `Pigeonhole`, `Distinct_bound`, `Image_length`, `Image_nth`,
  `Classes_card_of`, `Gcd_exponents` and `Lcm_exponents` are ledger proofs.

## What the files state

- `Normal_subgroup_on` states `Coset(A,O,H,g) = Right_coset(A,O,H,g)` for every `g`,
  over `Right_coset`.
- `std/algebra/coset.ledger`'s header says the partition has two conjuncts, with
  subset-ness by construction.
- The library-root list and the RSA derivation are in `docs/shape.md`; G1–G5 are done.
