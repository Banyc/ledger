# Handoff

State of the sort-and-pin work, and what is left. Written at local `main` =
`kxttkupw` (`0c94d472`), `origin/main` = `132779f1`.

## 1. Where the tree stands

`main` locally carries the complex-ring train, which **has not had a review pass**:
the one reviewer that started on it died on a connection error before reaching a
verdict. `origin/main` is one train behind, so nothing unreviewed is published.

| area | state |
| --- | --- |
| ring audit (Chapter 3) | landed, reviewed SOUND |
| sort registry: one row per sort, row owns the set constant | landed, reviewed SOUND |
| `ring` reads `Int`, `Rat`, `Real`, `Complex` (equalities at `Complex`) | landed, reviewed SOUND |
| `nlinarith`: a primitive decided by a Lean certificate, not a kernel rule | landed, reviewed SOUND (5 rounds) |
| one scalar authority for the three solvers | landed, reviewed SOUND |
| one cancellation at `Int`, `Rat`, `Real` | landed, reviewed SOUND |
| one cancellation at `Complex` | **in `main`, unreviewed** |
| parameter sorts explicit | 366 of 577 declarations; 211 left at `?n` |

Counts: 24 `source: lean:` theorems, 6 `from: lean:` definitions, 45 rules,
5 primitives, 5 sort rows. `docs/analysis/lean-minimality.md` records the reason
each surviving pin survives.

## 2. First thing: close the review pass

The train is sound on inspection but only a pass decides.

```sh
cd /Users/charliesmith/code/ledger
JJ_ROOT_OK=1 jj --no-pager bookmark set next/complexring -r <tip>   # already there
JJ_ROOT_OK=1 jj workspace add /tmp/implwork/ledger/cx-rev --name cx-rev -r next/complexring
```

Brief a reviewer per `implwork` §The review pass: stand at the tip with
`jj edit next/complexring`, gate `main..<parents>..next/complexring`, amend-only,
until SOUND. What to attack: whether a **sign** step can reach `Complex` by any
route (`nlinarith::gate` must refuse it); whether `ring` with cited facts at
`Complex` is accepted by `check` while the emitter writes `nlinarith`, which has no
`Complex` instance — that one is disclosed and unfixed; and whether the 23 `std/complex`
statements say what they claim at `0/1 i` and `i - i + 1/1`.

Then land it: `jj bookmark set main -r next/complexring`, push, forget the
workspace, delete the bookmark.

## 3. The gap that matters most

`check` is a pre-filter and `certify` the authority, and the two still disagree in
four recorded places. Three are soundness holes in the pre-filter, i.e. `check`
accepts what Lean refuses:

| gap | where |
| --- | --- |
| a citation never binds the callee's declared parameter sorts | `docs/inventory/sorts.md` §"A citation does not bind the callee's sort"; a second-sort citation of an `Int` lemma checks and Lean refuses |
| a binder shadowing a parameter or an outer binder is not refused | `docs/inventory/surface-gaps.md`; `check` proves a false `all k` statement, Lean refuses it |
| `ring` with cited facts at `Complex` emits `nlinarith`, which has no `Complex` instance | `docs/inventory/surface-gaps.md` §"Kernel and emitter"; one line in the emitter's tactic choice |
| `nil` at an unsolved element sort emits bare `[]`; `nth` at `Seq Any` has no `Inhabited` | `docs/inventory/surface-gaps.md` |

Each is a kernel or emitter change with its own train. The first is the sharpest:
it is why "one proof serves every numeric sort" is true in `check` and false in
`certify` — the emitter writes one declaration at the sort the proof resolved.

## 4. Optional: the remaining pins

24 `source: lean:` theorems. Each is documented with its obstruction in
`docs/analysis/lean-minimality.md` §2.2; the reducible ones need:

- **`PowSeq`** (2 pins): an index-reading former (`[g^0, g^1, …]`); `Seq` has no
  `ofFn` analogue. Same obstruction as `Card_remove`.
- **`Perm_*` (8) and `FTA_uniqueness` (1)**: `Perm_sign` is a Lean `def` over
  `List.Perm`; restating it over a ledger multiplicity equality unlinks the pin and
  needs prime-factorisation uniqueness in ledger.
- **`Gcd_exponents`/`Lcm_exponents` (2)**: `Min`/`Max` have no ledger laws, so
  converting costs as many pins as it removes.
- **the six cardinality facts**: `seq_induction`'s predicate may name no enclosing
  variable, and `nth(append(xs,ys), k)` at a variable `k` needs the guarded rules
  that exist for `cons` but not yet for `append`.

## 5. Deferred by the user

- `Z` becomes `Int` everywhere (the consistent end state after the row owning the
  constant). Mechanical, large, demoted to a future goal.
- A `Real` completeness or limit primitive: out of scope; `Real` is decided for
  polynomial identities, linear inequalities and certified nonlinear steps, and for
  nothing else.

## 6. Traps

- **The pin's olean is not rebuilt by the tests.** If `crates/certify/lean/Test/*.lean`
  moved, `cd crates/certify/lean && lake build Test` first (seconds). A stale olean
  fails the gate with a defeq or unknown-identifier message that reads like a proof
  defect.
- **The gate is split** (`.config/nextest.toml`): `cargo nextest run` is the fast
  suite and runs no Lean; the release gate is
  `LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`
  (27 tests, ~6–9 min, one Lean run at a time). Run it only when the change can move
  it — `AGENTS.md` lists the trigger files.
- **`jj bookmark set` needs a commit id or a change-id prefix that parses**; the
  long change id from an agent's report often does not.
- Disk hovers at 13–16 GiB free; the pin's `.lake` is ~8 GiB of it. Build no second
  pin, and `rm -rf` a workspace in the same breath as forgetting it.
- `.git/info/exclude` carries a `crates/certify/lean/.lake` line, added so a
  symlinked pin stays untracked. Nothing tracked depends on it.
