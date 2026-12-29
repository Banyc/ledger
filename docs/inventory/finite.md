# Finite sequences

Plan: `docs/plan/finite.md`.

| id | item | files | status |
| --- | --- | --- | --- |
| F1 | sequence sort, terms, parser, printer, sort check, Lean translation | `crates/ast`, `crates/parse`, `crates/kernel`, `crates/certify`, `docs/shape.md` | done |
| F2 | sequence reduction and the checked laws | `crates/kernel/src/env.rs`, `crates/kernel/src/check.rs`, `std/seq/mod.ledger`, `std/main.ledger`, `crates/cli/tests/tree.rs` | done |
| F3 | `axiom` declaration kind, `Perm` as a definition over `Count`, its laws as ledger proofs, parser, Lean `List.Perm` | `crates/ast`, `crates/parse`, `crates/kernel`, `crates/certify`, `docs/shape.md` | done |
| F4 | FTA existence and uniqueness over `Seq` | `std/int/factorization.ledger`, `std/int/mod.ledger`, `crates/cli/tests/tree.rs` | done |
| F7 | certify emits the right `eq_subst` direction | `crates/certify/src/emit/equality.rs`, `crates/cli/tests/certify.rs` | done |
| F6 | certify unfolds a `def` macro used as a schema argument | `crates/certify`, `crates/kernel/src/env.rs`, `crates/cli/tests/certify.rs` | done |
| F12 | Lean-proved imports replace every unproved sequence/Perm axiom | `crates/certify/lean/Ledger.lean`, `std/seq`, `std/int/factorization.ledger` | done |
| F9 | `seq_induction` (retired: the sequence is a declared sort, so `data_induction` is its principle), the 28th of the 69 rules, and total `nth(nil,i,d)=d` | `crates/ast`, `crates/parse`, `crates/kernel`, `crates/certify`, `docs/shape.md` | done |
| F10 | derive `Nth_succ`, `Seq_induction`, `All_irreducible_cons` and the extra `Perm` laws | `std/seq`, `std/int/factorization.ledger`, `crates/cli/tests/tree.rs` | done |
| F11 | FTA uniqueness for all signs via `Perm_sign` | `std/int/factorization.ledger`, `docs/plan/finite.md` | done |
| F8 | total explicit-fallback `nth`, `Int` `length`, and the `Seq_induction` instantiation certify under the pin | `crates/certify`, `crates/cli/tests/certify.rs` | done |
| F5 | classes indexed by `Range(n)` | `std/int/modular.ledger`, `crates/cli/tests/tree.rs` | done |
