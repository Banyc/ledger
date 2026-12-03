# Finite groups, Lagrange, FLT, and RSA

Plan: `docs/plan/finite-group.md`.

The goal is paused at the structural boundary. The structure and coset layer is
landed; the counting primitives are not.

| id | item | files | status |
| --- | --- | --- | --- |
| G0 | sort-polymorphic algebra hierarchy and coset/cyclic layer | `std/algebra/{group,ring,finite,coset,cyclic}.ledger`, `crates/cli/tests/tree.rs` | done |
| G0c | certificate emitter: unresolved `nil` emitted bare, solved `nil` annotated | `crates/certify/src/translate.rs` | done |
| G1 | structural sequence-image primitive (`Image` or `card_image`) | `crates/ast`, `crates/parse`, `crates/kernel`, `crates/certify`, `crates/certify/lean/Test/Seq.lean`, `docs/shape.md` | next |
| G2 | `Card_bijection`, `Card_append`, `Card_partition`/`Card_product` | `std/set/cardinality.ledger`, `std/set/function.ledger` | pending |
| G3 | element order, cyclic subgroup order, `Lagrange`, `Group_pow_order` | `std/algebra/{finite,cyclic}.ledger` | pending |
| G4 | residue class group, `Fermat_unit`, `Fermat` | `std/int/residue.ledger`, `std/int/fermat.ledger`, `std/int/modular.ledger` | pending |
| G5 | `RSA` over `Congruent`/`Pow` | `std/int/rsa.ledger` | pending |
| G6 | review, certify, docs, landing | `docs/shape.md`, `docs/analysis/algebra.md`, `tree.rs` | pending |

## Current evidence

- `std/algebra/group.ledger`: 16 checked.
- `std/algebra/ring.ledger`: 10 checked.
- `std/algebra/finite.ledger`: 11 checked.
- `std/algebra/coset.ledger`: 31 checked.
- `std/algebra/cyclic.ledger`: 14 checked.
- `certify std/main.ledger` is green at `1d6291a0` after the emitter fix.
- No `axiom` and no `source: lean` group theorem.

## Blocker

`Card_bijection` needs a sequence former: from `Card(S,D,n)` and a bijection
`D -> C`, produce `Card(S,C,n)`. Ledger has no term/rule that builds the image
enumeration. `Perm` and `seq_induction` are `Seq Int` only. The chosen next step is
the structural sequence-image primitive G1; it must not mention a group, identity,
subgroup, coset, or divisor.
