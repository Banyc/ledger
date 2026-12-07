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
- The release gate is part of the pre-commit checks: `certify` for `std/`, with
  `LEDGER_LEAN` naming the pin. The split is `.config/nextest.toml`: a plain
  `cargo nextest run` selects no Lean test, and `--profile certify`
  selects only those. Run the gate as
  `LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`.
  Do not mix the two: the `certify` profile runs four Lean tests at a time, and the default
  profile's timeout is for tests that run no Lean at all.
- **Rebuild the pin before the gate when `crates/certify/lean/Test/*.lean` moved.** The olean is
  not rebuilt by the test: a stale `Test/Seq.olean` fails `the_release_gate_certifies_std_main` with
  a defeq or unknown-identifier message that looks like a proof defect. `cd crates/certify/lean &&
  lake build Test` costs seconds once Mathlib is built.
- **Run the Lean release gate only when the change can move it.** It re-emits `std/` and re-runs
  Lean, which takes minutes per pass, so a docs change, a Rust change to a non-`certify` crate, or a
  `std/` edit that touches no `source: lean:` clause and no `from:` primitive does not need it. The
  fast suite plus `ledger check` is the gate then. Run the full gate when the change touches
  `crates/certify/lean/Test/*.lean`, any `source: lean:` or `from: lean:` clause, `std/int/valuation.ledger`,
  `std/algebra/power.ledger`, `std/set/{image,cardinality}.ledger`, `std/seq/perm.ledger`, or the
  emitter (`crates/certify/src/`). Say which in the report: `certify: run` or `certify: skipped`.
- `docs/shape.md` is the design; `std/*.ledger` is the derived library. A convenience that could be
  a lemma is a lemma, not Rust.
- **Do not ask; decide.** The user's standing instruction: choose the best option the tree allows,
  carry it through, and state what was chosen and why in the report. A question that the code can
  answer is not asked.
- **Prefer the general mechanism to the special case.** Every construct added here generalizes one
  already in the language. A rule that needs a case for one term, a second spelling of a sort, or an
  exception in the emitter is a defect of the construct, not of the caller.
