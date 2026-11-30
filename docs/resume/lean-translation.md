# Resume: the Lean development, translated

State written down on 2026-11-30 to stop cleanly mid-goal. Nothing below is a plan
for later; it is what exists, what was measured, and where the next step starts.

## The goal

- Id `mx2om4o2-oakejz`, file `.pi/goals/active_goal_2026113011014281_mx2om4o2-oakejz.md`.
- Objective: turn the Lean 4 development and Mathlib into a checked ledger tree by
  translating every declaration's conclusion into a ledger predicate plus an
  attributed import, with Mathlib facts stubbed and nothing invented.

## Where the work is

- `main` is at `078566f41c9b` and has moved on its own: commits titled `plan: …`
  from other work landed while this train waited. The train's base is `15ac338e`, an
  ancestor of `main`, so **the train must be rebased before it lands**:
  `JJ_ROOT_OK=1 jj rebase -s mvyxxkqwtkyk -d main` (the chain-first commit, not the
  bookmark).
- The train is bookmark `next/translate` at `zqwzpslytznt`, nine commits, no
  conflicts:

  | change | subject |
  | --- | --- |
  | `mvyxxkqwtkyk` | gen: a declaration translates to its sorts, or it is skipped with a reason |
  | `lxtszyslzlsk` | cli: a report that prints the proved count, including when it is zero |
  | `krxvrxvsyxmw` | kernel: an opaque sort, so a parameter of any type can be named |
  | `knzxnnunlrkx` | cli: a citation is verified against the tree it names |
  | `umtwyxrsmyzv` | gen: an unmapped type is any, not a skip |
  | `lpvvplwvwyyt` | docs: an opaque sort, two verbs, and what verify does not check |
  | `wmtrlxntwlmo` | gen: Mathlib, generated and verified at its own scale |
  | `tyzwwyznpzso` | gen: the wiring file and the system token are each spelled once |
  | `zqwzpslytznt` | docs: verify resolves an entry, it does not prove the index complete |

- Workspaces alive under `$TMPDIR/implwork/ledger/`: `d1 gate review1 t1 t2a t2b t3
  t4 t5 t7 u1`, plus `/tmp/resume-ws`. They are disposable: every commit lives in the
  repo, so forgetting a workspace loses nothing. `u1` holds no commit.

## Measured, by running the binary

Compact edition (`grh-compact`, 794 files):

- `gen`: 6,190 of 6,205 declarations emitted, 15 skipped, 6,666 hypotheses dropped;
  arity 2,080 nullary / 1,479 one / 2,631 two or more.
- `verify`: `cited 6190, resolved 6190, unresolved 0`.
- fixed for every annotation form: `private`, `protected`, `public`, `nonrec`, `@[…]`.

Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` (`/tmp/mathlib/md`, 147 MB):

- `gen`: 3.0 s, 9,839 mod units, 8,624 files, 176,817 declarations, 13,672 skipped
  (4,714 already declared, 8,958 not a ledger name), 133,124 hypotheses dropped, 65 MB.
- `verify`: 1.6 s, `cited 176817, resolved 176817, unresolved 0, not-checkable 0`.
- `structure`: 9,839 modules, no orphan. `check`: 0.85 s, nothing refused.
- `report`: `tree: 0 proved, 176817 attributed (lean 176817)`.
- arity 48,072 / 46,751 / 81,994.
- Reconciliation: 176,817 + 13,672 = 190,489 declaration heads. An independent grep
  gives 190,699; the 210 excess is prose at column 0 inside `/-! … -/`, which the
  scanner blanks and the grep does not.
- The clone is complete: 1,883 imports, 0 missing.

## Open, in order

1. **U1 (unfinished, no commit).** One authority for the wiring file name:
   `mod.ledger` is spelled in `crates/generate/src/ledger.rs` (`WIRING`) and
   `crates/modules/src/layout.rs:216`. Its agent was interrupted; nothing of it
   survived. Re-dispatch against the current tip with the same brief: one constant,
   imported, plus a test that fails if the two drift.
2. **Rebase onto `main`**, chain-first, then re-run every gate at the tip.
3. **One review pass** at the tip with the discipline that has found a defect in
   every pass this session: mutate, do not read. The two questions worth asking
   again are whether `gen` and `verify` share one head scanner, and whether the
   `Mod`/`mod.ledger` case-insensitive reservation is pinned by a test that fails
   without it.
4. **Land**: mark the goal's tasks, `jj bookmark set main -r <tip>`, read it back,
   `jj git push --bookmark main`, delete `next/translate`, forget every workspace in
   `$TMPDIR/implwork/ledger/` and `/tmp/resume-ws`, `rm -rf` them and the scratch
   trees `/tmp/md3`, `/tmp/gt2`, `/tmp/gt`, `/tmp/md-tree`, and leave the root empty
   on `main`.

## What is deliberately not done

- Nothing is proved. `report` prints `0 proved` for both trees, and that zero is the
  point: the tree indexes statements, it does not discharge them.
- The four analytic facts behind `assumptions/riemann.ledger` stay attributed, and
  the composition there is the one proved lemma in the repository.
- `docs/shape.md` §10 carries both limits and they must not be softened: `verify`
  checks a citation *resolves*, never that the ledger formula means what the Lean
  declaration states, and never that the index is *complete*.
