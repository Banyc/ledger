# Plan: a kernel-checked ledger, surface unchanged

The surface stays the numbered-step language of `docs/shape.md` §5: one formula per line, a rule and
its references, blocks that open and close. Behind it, every checked script compiles to a proof term
that a kernel checks, so the trusted base is a kernel rather than the 32 rules `kernel/src/rules/`
holds as 24 rule functions and two block dispatchers. The type theory is the kernel's; no user writes
it.

## Decisions

- The surface grammar is frozen but for one optional clause, `from:`, on a `predicate` or a
  `symbol`. `def`, `lemma`, `symbol`, `predicate`, `mod`, `use`, the step syntax, the refusals, the
  numbering and the printed form do not change, so every file under `lib/`, `tests/` and
  `assumptions/` parses and checks exactly as it does today. `check` reads `from:` and ignores it.
- Two backends read one file. `check` is the existing replay: fast, offline, trusted base of the 32
  rules and the four primitives. `certify` is a subcommand that elaborates the same declarations to
  Lean and has Lean's kernel check them. `check` stays the default for every edit; `certify` is the
  release authority.
- The kernel is Lean's, not a new implementation of the calculus of inductive constructions. Lean's
  kernel is the one component this project does not re-derive; a second kernel would be a second
  project with a second soundness argument.
- `ledger certify <files...> [--emit-lean <dir>] [--core]` emits Lean source, one file per
  `.ledger` file, against a pinned toolchain and a pinned Mathlib. Version one trusts Lean's
  elaborator plus its kernel; version two emits fully elaborated terms and trusts the kernel alone.
- Both versions trust more than the kernel, and the trust ledger names it: Mathlib's definitions, and
  the axioms a Mathlib or `Classical` proof may reach (`propext`, `Classical.choice`,
  `Quot.sound`). That is why every certified declaration is gated on `#print axioms`, and a reachable
  `sorryAx` fails the run rather than proving anything.
- The statement translation is the only new trusted code: a total function from one surface
  declaration or justification to Lean text. A tactic is untrusted because a wrong term is rejected;
  a mistranslated statement is not, because the kernel would check the wrong theorem. It is a
  function of the *elaborated* formula, not of the syntax: it reads the sort the surface elaboration
  gave every node, so `1` is `(1 : ℤ)` in an integer sum and `(1 : ℚ)` in a rational one
  (`tests/notes/arithmetic/real.ledger:18` rewrites `x + 1 = 3/2` at `x = 1/2`, so the `1` is
  emitted `(1 : ℝ)`).
- The number sorts map to Mathlib: `Int` to `ℤ`, `Rat` to `ℚ`, `Real` to `ℝ`, `Complex` to `ℂ`,
  `Set T` to `Set T`, and the four set constants to `Set.univ` at their sorts, because `z_in`
  concludes `t in Z` from no premise at all (`kernel/src/rules/sets.rs:64`). The surface `Real` is the
  complete ordered field there, so analysis is *statable* in a certified file, but no certified proof
  is required to use it.
- `def` stays a macro at the surface and is unfolded by `kernel::env` before translation, so a
  certified file sees its body, as `check` does.
- The 32 rules become tactics: one function per rule that emits the Lean term or tactic it names,
  and the recipe each one needs is in Rules and tactics. `arith` becomes `omega`, `rat_arith`
  becomes `linarith` over `ℚ` and `Complex.ext` plus `linarith` on each coordinate over `ℂ`,
  `ring` becomes `ring` for an identity and `nlinarith` for a polynomial constraint, and
  `well_ordering` becomes `Nat.find` plus `omega` over `ℤ`, so none of the four is a ledger axiom of
  `certify`.
- A `predicate` or `symbol` may carry a `from:` clause naming the Lean *definition* that is what it
  means: a `Prop`-valued `def` for a nullary predicate, a function into `Prop` for an applied one, a
  function for a symbol. The emitted file abbreviates the ledger name to that constant, so a step
  stating `Short(i)` and a lemma citing a theorem about it are both checked against that definition.
  An unbacked declaration is emitted as a Lean `axiom` and the audit names it. The clause is the
  existing source token after the signature: `predicate Short from: lean:New.Endgame.Short`,
  `symbol zeta : Complex -> Complex from: lean:New.zeta`. The production is
  `("from" ":" source)?`, optional, last, and the only addition §5 of `shape.md` takes.
- A theorem cannot back a predicate. Naming one would make the ledger atom the proof term rather than
  the proposition, and recovering the proposition would mean re-elaborating Lean's printed type here,
  which is the translation trusting the printer. A theorem is cited by a lemma's `source:`, as today;
  the two clauses name different things, a definition and a theorem, so nothing compares their
  spellings and the kernel compares the theorem's statement to the translated proposition instead.
- Certified output is never printed unless `--core` is asked for. `--emit-lean` writes the tree and
  calls nothing; `--core` prints the elaborated terms and needs version two. Errors name the
  `.ledger` line, the step number, and the surface rule; a Lean error is reported under that line as
  a reason, not as the message.
- Refused in the surface: raw Lean or core terms, user-written tactics, implicit arguments, user
  instance or typeclass syntax, universe variables, and `simp` sets. The surface stays explicit and
  line-local. A tactic inside `certify` may use typeclass search, and does: `linarith` over `ℚ`
  resolves instances for a sort the surface already fixed.
- No new primitive is introduced by this plan. `arith`, `rat_arith`, `ring` and `well_ordering` keep
  their ids and their meaning in `check`; in `certify` they are derived, and
  `ledger primitives --certify` prints the Lean and Mathlib revisions and the unbacked names instead.

## Layers

| layer | holds | trusted in `check` | trusted in `certify` |
| --- | --- | --- | --- |
| `parse` | the frozen surface grammar | reading | reading |
| `ast` | terms, formulas, declarations | — | — |
| `kernel::{env,subst,sort}` | unfolding, substitution, the sorted elaboration | yes | yes: they fix the terms and the coercions the translation sees |
| `kernel::rules` | the 32 rules | yes | no; replaced by tactics |
| `certify` | statement translation, tactics, Lean emission | absent | the translation and the emission |
| Lean elaborator | emitted text to a term | absent | yes in version one, absent in version two |
| Lean kernel | typing and definitional equality | absent | yes |
| Mathlib | the number tower and set theory | absent | pinned, plus the three axioms it may reach |
| `modules`, `cli` | paths and printing | — | — |

`certify` may see `ast`, `parse`, `modules` and `kernel::{env,subst,sort}`, and may not see
`kernel::rules`. That module becomes `pub(crate)`, which is the pin: the compiler refuses the edge,
and a rule keeps one authority, so the two backends cannot share a bug it would take two reviews to
find. A `cargo tree` assertion would pin a crate edge and could not express this, since `certify`
must depend on `kernel` for the elaboration and `crates/generate` already does.

## What each mode claims

| mode | claim | when it runs |
| --- | --- | --- |
| `check` | this follows from these premises by these 32 rules and these four primitives | every edit; the pre-filter |
| `certify` | Lean's kernel accepts a proof of the translated statement, from the translated premises | the release set: `lib/`, `assumptions/`, and the files a release names |

Both modes prove the same proposition: `check`'s sorts are approximations of the intended model that
cost provability and never truth (Backend semantics), so the disagreement rule is about defects, not
about meaning. `certify` is the authority for a released claim, because its support is a kernel check
rather than 24 Rust functions.

`certify` may accept a step `check` refuses. Lean's tactics are stronger than the one-variable linear
oracle; that is allowed and the audit prints `certified, not checked`. `certify` may not accept a
step whose translation or certificate is missing. A file in the release set that `check` accepts and
`certify` refuses is a `certify` defect, not a waiver; and a lemma whose audit says
`checked, not certified` carries no released claim at all.

## Translation

`Formula`, `Term`, and each of the three `Justification` forms translate structurally, from the
elaborated tree the kernel handed the translation:

| surface | Lean |
| --- | --- |
| `a = b`, `a < b`, `a in b` | `a = b`, `a < b`, `a ∈ b` |
| `false`, `!F`, `F && G`, `F || G`, `F => G` | `False`, `¬F`, `F ∧ G`, `F ∨ G`, `F → G` |
| `all x in a: F` | `∀ x, x ∈ a → F` |
| `some x in a: F` | `∃ x, x ∈ a ∧ F` |
| `{}`, `{x in a: F}`, `power_set(a)` | `∅`, `{x ∈ a | F}`, `𝒫 a` |
| `Z`, `Rat`, `Real`, `Complex` | `Set.univ` at `Set ℤ`, `Set ℚ`, `Set ℝ`, `Set ℂ` |
| `a \| b`, `a & b` | `a ∪ b`, `a ∩ b` |
| `a - b` | `a \ b` when both sides are sets, `a - b` when both are numbers, the sort the elaboration unified deciding which |
| `a + b`, `a * b` | `a + b`, `a * b` at the wider of the two sorts |
| `n`, `p/q`, `i`, `p/q i` | `(n : ℤ)`, `(p : ℚ) / q`, `Complex.I`, `(p : ℚ) / q * Complex.I` |
| `f(a, ...)` for a `symbol` or `def` | the same application, at the translated sorts |
| `P(a, ...)` for a `predicate` or parameter | the same application to a `Prop`-valued function |
| `sort` | `ℤ`, `ℚ`, `ℝ`, `ℂ`, `Set T` |

Every coercion is written, not left to Lean. The surface's tower widens a literal by the sort the
node ended at (`kernel/src/sort.rs`, `Sorts::embed`), so `x + 1` at `x : Real` emits `x + (1 : ℝ)`,
and a `Rat` written where a `Complex` is stated emits `((p : ℚ) / q : ℂ)`. A literal's spelling never
decides its Lean sort, and no numeric literal is emitted without its sort.

The translation is injective at a fixed sort and commutes with `substitute` and `rename`
(`kernel/src/subst.rs`). That is what makes `hypothesis`, `eq_refl` and `eq_subst` survive it: those
rules compare structurally, and Lean's `exact`, `rfl` and `rw` compare up to definitional equality,
so the translated step is accepted wherever the surface one was. The property is a test, not a hope
(Acceptance).

A declaration is more than a formula: `given n: F` becomes a Lean hypothesis, `let` is unfolded
before translation like any other `def`, and `by Lemma(...)` becomes the Lean theorem with its
premises applied in the cited order. A `Param::Predicate{arity 1}` is a binder `{P : T → Prop}` and
an `arity 0` one is `{P : Prop}`, so `Induction(P/1)` keeps its schematic statement; the renaming
`shape.md` §3 describes for a zero-argument instance is the same substitution the emitted term
carries.

`?n` is a parameter's sort before a use pins it. The elaboration resolves it or leaves it, and a
resolved `?n` is emitted at its sort. An unresolved one becomes `{α : Type}`, and the operators the
surface put over it decide the instance binders the emitted declaration carries: `[Add α]` for `+`,
`[Mul α]` for `*`, `[Sub α]` for `-`, from the closed list the grammar's operators name. No binder is
authored and no instance is reached by search, so such a lemma is emitted for every type with exactly
the structure its formulas mention — `a + b = b + a` at two unresolved parameters, which `check`
accepts today, is emitted and certified that way. `<` never leaves a `?n` unresolved, because
`Sorts::numeric` pins an ordered comparison to `Int`.

## Rules and tactics

`certify` has one function per rule, and each writes the step it names. The inferential rules are one
term; the ones with a block or an oracle need the recipe below, and the recipe is the whole of what a
reviewer has to doubt.

| rule | emitted |
| --- | --- |
| `hypothesis(n)` | `exact h{n}` |
| `modus_ponens`, `and_*`, `or_intro_*`, `not_elim`, `ex_falso`, `all_elim` | the matching elimination or introduction, applied to the cited hypotheses |
| `eq_refl` | `rfl` |
| `eq_subst(h, F)` | `rw [h]` on `F`, in whichever direction closes the goal |
| `z_in` | `Set.mem_univ _` |
| `set_ext` | `Set.ext` with both directions read off the two `all` facts |
| `comprehend_in`, `comprehend_out` | `Set.mem_setOf_eq`, both directions |
| `empty_elim` | `False.elim` on `Set.not_mem_empty` |
| `duality` | `not_forall`, `not_exists` and `Classical.not_imp`; the `¬∀` direction is the one that needs classical logic |
| `classical` | `Classical.byContradiction` |
| `arith` | `omega` |
| `rat_arith` | `linarith` over `ℚ`; `Complex.ext` and one `linarith` per coordinate over `ℂ` |
| `ring` | `ring` for an identity, `nlinarith` for a polynomial constraint |
| `well_ordering(k, bound)` | `Nat.find` over `n ↦ (n : ℤ) ∈ a`, the witness from `k`, `Classical.decPred` for the decidability `Nat.find` requires, and `omega` for `m < n || m = n` |
| `intro`, `suppose`, `witness` | the block's opening line, emitted as the hypothesis it names |
| `imply_intro`, `not_intro`, `all_intro`, `some_elim`, `or_elim` | one `have` per numbered step of the block, closing at what `kernel::rules::conclusion` requires |

Every numbered step is a named `have`, because that is what maps a Lean error to a `.ledger` line:
Lean's position is the emitted one and the name is the step number. `well_ordering` is classical and
noncomputable. `rat_arith` over `ℂ` decides over `ℝ` on `Complex.re` and `Complex.im`, not over `ℚ`,
so a certified complex step may hold where the rational-coordinate oracle refuses: that is the
allowed direction, and it is the one place a tactic is deliberately stronger than the rule it
replaces.

## Modules and use

`mod` and `use` decide which files a `.ledger` file may name, and the emitted tree mirrors the ledger
tree:

| surface | Lean |
| --- | --- |
| `mod lean;` in `assumptions/main.ledger` | `import lean`, for `assumptions/lean/mod.ledger` |
| `mod Statements;` in `assumptions/lean/mod.ledger` | `import lean.Statements` |
| `use crate::order::Nonneg;` | `import` of the module that declares `Nonneg`, and citations written as that module's Lean name |
| `use super::super::root::Ring;` | the same, resolved from the file's module path |

The Lean module name is the file's path below the directory the verb is given, with a trailing `mod`
dropped and `/` turned into `.`: `assumptions/main.ledger` is `main`, `assumptions/lean/mod.ledger` is
`lean`, and `assumptions/lean/Main.ledger` is `lean.Main`. `mod X;` emits the import of `X`'s module
in the file that declares it, so the import graph is the `mod` graph and not a flattening of it. A
`use` binds a short name in the surface and emits the module of the file that provides the symbol,
so a citation is written as that module's Lean name; `crates/modules` refuses a `use` that names
nothing before Lean runs.

`check` never builds this tree: it is per file, and `mod` and `use` are declarations the replay does
not see (`shape.md` §6). So `certify` resolves the tree itself, and a file no `mod` reaches is emitted
as a module with no imports — which is what `lib/*.ledger` is, four files with no root and no `use`.
`certify` then checks the emitted graph with Lean's own import resolution, so a missing module is a
refusal, not a warning.

## Backend semantics

The two backends read the same words with the same intended model, and differ in how much of that
model they can see:

| surface | `check` | `certify` |
| --- | --- | --- |
| `Int` | `i64`, overflow refused | `ℤ` |
| `Rat` | an exact reduced pair of `i128`, overflow refused | `ℚ` |
| `Real` | an opaque ordered sort, no completeness, no division | `ℝ`, the complete ordered field |
| `Complex` | two exact coordinates, not ordered | `ℂ` |

`Real` exists in `check` so a statement can be written: no rule reads it, the three oracles refuse
it, and the only facts a checked file has about a real are the ones it assumed. It is an approximation of
`ℝ` in the only direction that matters: every axiom `check` has of it holds there, so a `check`
refusal caused by `i64`, by `i128`, or by the missing `Real` axioms costs a proof and never a
statement. Neither backend is the stronger claim, because both prove the same proposition; the
difference is what each can decide, and `--audit` prints the backend per lemma because the prover
that accepted it is part of what the line reports.

Two consequences the audit must not blur. `certify` is an independent check of the *statement* and
not of `check`: a shared bug is impossible because the two share no rule, and a `check` verdict that
is false in the intended model is a `check` defect `certify` cannot mask, because `certify` never
reads it. And a lemma both accept has one proposition with two supports, of which only the kernel is
a proof in the sense a release may cite.

## Stages

| stage | buys | files | acceptance |
| --- | --- | --- | --- |
| K1 | the translation, `--emit-lean`, and `kernel::rules` made `pub(crate)`; no kernel call | `crates/certify/src/{lib,translate,emit}.rs`, `crates/kernel/src/lib.rs`, `crates/cli/src/main.rs`, `Cargo.toml` | one golden test per constructor; a translation that does not commute with `substitute` fails; `crates/certify` fails to compile against `kernel::rules` |
| K2 | the propositional and quantifier tactics; `certify` invokes Lean | `crates/certify/src/tactics/{connectives,quantifiers,blocks,sets}.rs` | every `tests/notes/logic` fixture certifies; deleting one emitted `have` from an emitted fixture makes the run exit nonzero |
| K3 | arithmetic certificates: `arith` to `omega`, `rat_arith` to `linarith`, `ring` to `ring` and `nlinarith` | `crates/certify/src/arith.rs` | every `lib/*.ledger` certifies; `tests/machinery` certifies |
| K4 | `from:` on `predicate` and `symbol`; `gen --lean` writes the clause it read | `crates/ast/src/decl.rs`, `crates/parse/src/decl.rs`, `crates/generate/src/ledger.rs`, `crates/cli/src/output.rs`, `docs/shape.md` | a backed predicate certifies; an unbacked one prints `unbacked`; a `from:` naming a definition of the wrong arity or sort is refused; the roundtrip test reads it back |
| K5 | the gate: `certify` required for `lib/` and `assumptions/`; `--audit` prints the backend | `crates/cli/src/output.rs`, `crates/cli/tests/audit.rs`, `crates/cli/tests/certify.rs`, `docs/shape.md` | the certify test refuses an edited certificate, refuses a missing toolchain by exit 2, and passes twice in a row with identical emitted bytes |
| K6 | optional typed declaration header for structures and type variables | `crates/parse/src/decl.rs`, `crates/ast/src/decl.rs`, `crates/certify/src/tactics/` | only if a target statement needs it |

K1 and K4 write no new file in common. The CLI surface (`crates/cli/src/main.rs` in K1 and K4, plus
`crates/cli/src/output.rs` in K4 and K5) and `crates/certify/src/lib.rs`, which K1 writes and K2 and
K3 each append one `mod` line to, are shared: the stages are serial on them and no partition is
claimed. K5 depends on K2–K4. K6 supersedes the frozen grammar and queues behind K4, touching the
same two declaration files; it is not in this train.

The stage list is the order of work, not an order of belief: K1's translation is trusted as soon as
it exists, so `crates/certify` is not run against a fixture until K2 and no file is certified until
Lean runs in the same stage that first calls it.

## Trust ledger

| component | `check` | `certify` | why |
| --- | --- | --- | --- |
| the 32 rules, in `kernel::rules` | trusted | untrusted tactics | a wrong term is rejected by the kernel |
| `kernel::{env,subst,sort}` | trusted | trusted | the unfolding and the coercions decide the term |
| `arith`, `rat_arith`, `ring` | trusted oracles | `omega`, `linarith`, `ring` and `nlinarith` | the certificate is checked |
| `well_ordering` | trusted axiom | `Nat.find`, `Classical.decPred`, `omega` | Lean core, not Mathlib; classical, hence noncomputable |
| `symbol`, `predicate` without `from:` | trusted | trusted axioms | nothing defines them |
| `predicate`, `symbol` with `from:` | trusted | the named definition, by abbreviation | identity is the whole check; the definition's meaning is the author's |
| the statement translation | absent | trusted | it decides which theorem is checked |
| Lean's elaborator | absent | trusted in version one | it fills every implicit the emitted text leaves |
| Mathlib | absent | pinned, `propext`, `Classical.choice`, `Quot.sound` | a proof may reach any of them |
| parser, printer, CLI | trusted reading | trusted reading | reading is not a mathematical claim |

`ledger primitives --certify` prints the Lean revision, the Mathlib commit, the statement
translation's version, and every unbacked `symbol` and `predicate` in the files it is given. A
certified file with no unbacked name and no `given` premise prints `nothing`, as the audit does
today. The count the honesty paragraph needs is on that line: `unbacked: 10` beside the ten names.

## Acceptance

- Every existing fixture parses and checks under `check` with no edit, `assumptions/` included: the
  ten predicates stay unbacked and `certify` prints them as axioms.
- Every fixture under `lib/` and `tests/notes/` certifies; a copy with one step's formula changed
  fails `certify`.
- For each tactic, a fixture that is accepted and a mutation of that fixture that is refused.
- The statement translation has one test per constructor, a test that it commutes with `substitute`
  and `rename`, and a mutation test that swaps two constructors and is caught.
- `crates/certify` cannot name `kernel::rules`: `pub(crate)` is the pin, and the compile failure is
  the test.
- A `from:` naming a definition of the wrong arity or sort is refused, with both sides printed.
- `ledger check` on the whole tree still exits `0`; `ledger check --audit` still prints the
  primitives and premises it prints today.
- Two `--emit-lean` runs write identical bytes, and the emitted tree is emitted in path order.
- A missing or mismatched toolchain exits `2` with the pin it wanted; it never skips a test.
- `#print axioms` on every emitted theorem names no `sorryAx`, and the list is part of the run's
  output, not a log a reader has to find.

## Risks

- A Lean and Mathlib dependency makes `certify` slow and network-bound. Mitigation: `certify` is a
  separate verb and a separate CI job; `check` stays offline and fast.
- The translation is small but total, and a mistake is unsound. Mitigation: one test per constructor,
  a substitution test, a mutation test, and no environment or tactic inside the translation.
- Emission can drift from the surface as the grammar grows. Mitigation: the grammar is frozen but for
  `from:`; a new constructor is a new translation case and a new test in the same change.
- The two backends can disagree, and a reader can take one for the other. Mitigation: the audit prints
  the backend per lemma, and the release gate requires `certify`.
- `from:` ties a predicate to a definition in a tree outside this repository. Mitigation: the tree
  path is an argument, the revision is recorded in the emitted file, and a missing definition is a
  refusal rather than a warning. What no check can settle is whether the named definition is the
  meaning the author intended; that stays theirs, as `shape.md` §10 says of an import.

## Toolchain, CI and refusals

- Two pins, not one: `lean-toolchain` names the toolchain and `lake-manifest.json` holds the Mathlib
  commit and the six dependencies Mathlib brings. A toolchain file alone does not pin Mathlib, and a
  Mathlib revision alone does not pin the elaborator.
- An offline build is `lake exe cache get` once against the Mathlib cache, then `lake build`; the
  artifacts are 5 GB, so the CI job caches `~/.elan` and `.lake` and the emitter refuses to run
  without them rather than downloading mid-run.
- The `certify` job is separate from the `check` gate, and the release-set test runs `certify` only
  when `LEDGER_LEAN` names a toolchain root; without it the test fails with that name, because a
  skipped certificate test is a green that proves nothing.
- `--core` is `certify --core` and prints the elaborated terms; it is version two, and version one
  refuses the flag rather than printing Lean text and calling it core.
- `--audit` gains one field per lemma, `backend:` followed by the backends that accepted it in the
  order `check, certify`, so `backend: check, certify` is the release state and `backend: check`
  alone is an unreleased lemma; the field sits after the primitives and before `given`, and
  `primitives --certify` prints the two pins, the translation's version, and each unbacked name with
  a count.
- A refusal names the `.ledger` file, the step number and the surface rule; the Lean message is
  appended as a reason, never as the message, because its position is the emitted one.
- `gen --lean` keeps its meaning: it reads a Lean tree and writes ledger under `<out>/lean`, and
  K4 only adds the `from:` line it already knows the name for. It is not an emitter of Lean.

## Not in this plan

- A native CIC kernel, or any second implementation of Lean's kernel.
- Exposing dependent types, universes, or tactics in the surface.
- Proving Mathlib, or replacing `assumptions/` with proofs. The plan makes the *statements* Lean
  declarations and the *proofs* attributable; it does not make the attributed proofs derived, and a
  backed predicate is a stand-in for a definition rather than a proof of it.
- A fidelity check for a `from:` definition. The name is chosen by the author, so the abbreviation is
  exact and the meaning is still theirs; no check inside the tree can settle it.
- The `A`/`B` rungs of `docs/analysis/mathlib.md`: wider arithmetic and the coding library are
  orthogonal and stay separate. `certify` makes `arith` free, so A1 and A2 lose most of their value
  for the release set.

## Honesty

`certify` moves trust from `kernel::rules` — 32 rules, 24 functions and two dispatchers — to Lean's
kernel, its elaborator in version one, and Mathlib's definitions and axioms. It does not move trust
out of the tree: a file whose `predicate`s are unbacked still rests on the author's claim about their
meaning, and a file that imports a theorem still rests on the theorem. `primitives --certify` prints
the unbacked names with a count and `--audit` prints the `given` premises, so a certified file with
ten unbacked predicates cannot read as ten proved theorems.
