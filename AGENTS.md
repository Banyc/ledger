# ledger, for a coding agent

- **Commit and push every change.** `jj commit -m '<scope>: <summary>'`, then
  `jj git push --bookmark main`. Nothing waits for a review round.
- The checkout is the default workspace, so a mutating `jj` command exits 2 until it is given
  `JJ_ROOT_OK=1`. That is the guard, not a failure: re-run it with the variable.
- `main` sits on the last finished change, never on the empty working copy. Move it with
  `jj bookmark set main -r @-` before pushing when the change was committed in several steps.
- Before the commit, in this order: `cargo fmt --all`,
  `cargo clippy --workspace --all-targets -- -D warnings`,
  `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`.
- The release gate is part of the pre-commit checks: `certify` for `std/` and `assumptions/`, with
  `LEDGER_LEAN` naming the pin. `crates/cli/tests/certify.rs` is `#[ignore]`d so the fast suite stays
  offline; run `LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --run-ignored only -E
  'binary_id(/certify/)'`, which selects every `certify` test binary.
- `docs/shape.md` is the design; `std/*.ledger` is the derived library. A convenience that could be
  a lemma is a lemma, not Rust.
