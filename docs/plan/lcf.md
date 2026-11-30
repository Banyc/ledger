# Plan: a kernel-checked ledger, surface unchanged

The surface stays the numbered-step language of `docs/shape.md` §5: one formula per line, a rule and
its references, blocks that open and close. Behind it, every checked script compiles to a proof term
that a kernel checks, so the trusted base is a kernel rather than the 31 rules `kernel/src/rules/`
holds as 23 rule functions and two block dispatchers. The type theory is the kernel's; no user writes
it.

## Decisions

- The surface grammar is frozen but for one optional clause, `from:`, on a `predicate` or a
  `symbol`. `def`, `lemma`, `symbol`, `predicate`, `mod`, `use`, the step syntax, the refusals, the
  numbering and the printed form do not change, so every file under `lib/`, `tests/` and
  `assumptions/` parses and checks exactly as it does today. `check` reads `from:` and ignores it.
- Two backends read one file. `check` is the existing replay: fast, offline, trusted base of the 31
  rules and the three primitives. `certify` is a subcommand that elaborates the same declarations to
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
  (`tests/notes/arithmetic/real.ledger:13` rewrites `x + 1 = 3/2` at `x = 1/2`).
- The number sorts map to Mathlib: `Int` to `ℤ`, `Rat` to `ℚ`, `Real` to `ℝ`, `Complex` to `ℂ`,
  `Set T` to `Set T`, and the four set constants to `Set.univ` at their sorts, because `z_in`
  concludes `t in Z` from no premise at all (`kernel/src/rules/sets.rs:64`). The surface `Real` is the
  complete ordered field there, so analysis is *statable* in a certified file, but no certified proof
  is required to use it.
- `def` stays a macro at the surface and is unfolded by `kernel::env` before translation, so a
  certified file sees its body, as `check` does.
- The 31 rules become tactics: one function per rule that emits the Lean term or tactic it names,
  and the recipe each one needs is in Rules and tactics. `arith` becomes `omega`, `rat_arith`
  becomes `linarith` over `ℚ` and `Complex.ext` plus `linarith` on each coordinate over `ℂ`, and
  `well_ordering` becomes `Nat.find` plus `omega` over `ℤ`, so none of the three is a ledger axiom of
  `certify`.
- A `predicate` or `symbol` may carry a `from:` clause naming the Lean *definition* that is what it
  means: a `Prop`-valued `def` for a nullary predicate, a function into `Prop` for an applied one, a
  function for a symbol. The emitted file abbreviates the ledger name to that constant, so a step
  stating `Short(i)` and a lemma citing a theorem about it are both checked against that definition.
  An unbacked declaration is emitted as a Lean `axiom` and the audit names it. The clause is the
  existing source token after the signature: `predicate Short from: lean:New.Endgame.Short`,
  `symbol zeta : Complex -> Complex from: lean:New.zeta`.
- A theorem cannot back a predicate. Naming one would make the ledger atom the proof term rather than
  the proposition, and recovering the proposition would mean re-elaborating Lean's printed type here,
  which is the translation trusting the printer. A theorem is cited by a lemma's `source:`, as today.
- Certified output is never printed unless `--core` is asked for. `--emit-lean` writes the tree and
  calls nothing; `--core` prints the elaborated terms and needs version two. Errors name the
  `.ledger` line, the step number, and the surface rule; a Lean error is reported under that line as
  a reason, not as the message.
- Refused in the surface: raw Lean or core terms, user-written tactics, implicit arguments, user
  instance or typeclass syntax, universe variables, and `simp` sets. The surface stays explicit and
  line-local. A tactic inside `certify` may use typeclass search, and does: `linarith` over `ℚ`
  resolves instances for a sort the surface already fixed.
- No new primitive is introduced by this plan. `arith`, `rat_arith` and `well_ordering` keep their
  ids and their meaning in `check`; in `certify` they are derived, and `ledger primitives --certify`
  prints the Lean and Mathlib revisions and the unbacked names instead.

## Layers

| layer | holds | trusted in `check` | trusted in `certify` |
| --- | --- | --- | --- |
| `parse` | the frozen surface grammar | reading | reading |
| `ast` | terms, formulas, declarations | — | — |
| `kernel::{env,subst,sort}` | unfolding, substitution, the sorted elaboration | yes | yes: they fix the terms and the coercions the translation sees |
| `kernel::rules` | the 31 rules and the replay | yes | no; replaced by tactics |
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
| `check` | this follows from these premises by these 31 rules and these three primitives | every edit; the pre-filter |
| `certify` | Lean's kernel accepts a proof of the translated statement, from the translated premises | the release set: `lib/`, `assumptions/`, and the files a release names |

Both modes prove the same proposition: `check`'s sorts are approximations of the intended model that
cost provability and never truth (Backend semantics), so the disagreement rule is about defects, not
about meaning. `certify` is the authority for a released claim, because its support is a kernel check
rather than 23 Rust functions.

`certify` may accept a step `check` refuses. Lean's tactics are stronger than the one-variable linear
oracle; that is allowed and the audit prints `certified, not checked`. `certify` may not accept a
step whose translation or certificate is missing. A file in the release set that `check` accepts and
`certify` refuses is a `certify` defect, not a waiver; and a lemma whose audit says
`checked, not certified` carries no released claim at all.

## Translation

`Formula` and `Term` translate structurally:

| surface | Lean |
| --- | --- |
| `a = b`, `a < b`, `a in b` | `a = b`, `a < b`, `a ∈ b` |
| `false`, `!F`, `F && G`, `F || G`, `F => G` | `False`, `¬F`, `F ∧ G`, `F ∨ G`, `F → G` |
| `all x in a: F` | `∀ x, x ∈ a → F` |
| `some x in a: F` | `∃ x, x ∈ a ∧ F` |
| `{}`, `{x in a: F}`, `power_set(a)` | `∅`, `{x ∈ a | F}`, `𝒫 a` |
| `a | b`, `a & b`, `a - b` | `a ∪ b`, `a ∩ b`, `a \ b` |
| `n`, `p/q`, `a i`, `i` | `(n : ℤ)`, `(p : ℚ) / q`, `(a : ℂ) * Complex.I`, `Complex.I` |
| `f(a, ...)` for a `symbol` or `def` | the same application, at the translated sorts |
| `P(a, ...)` for a `predicate` or parameter | the same application to a `Prop`-valued function |
| `sort` | `ℤ`, `ℚ`, `ℝ`, `ℂ`, `Set T`, `?n` as a metavariable |

`?n` is a surface parameter whose sort the first use pins; in Lean it is an implicit type parameter
on the generated declaration, solved by the translated body. It never appears in a user-visible
position.

## Modules and use

`mod` and `use` translate to Lean modules and imports, and the emitted tree mirrors the ledger tree:

| surface | Lean |
| --- | --- |
| `mod order;` in `dir/x.ledger` | `import Dir.X.Order` |
| `use crate::order::Nonneg;` | `import Dir.X.Order` and a reference to `Order.Nonneg` |
| `use super::super::root::Ring;` | the same, resolved from the file's module path |

The surface checker resolves the tree first (`crates/modules`), so the emitter never invents a path:
a `use` that `ledger structure` refuses is refused before Lean runs. A generated Lean file carries
one `import` per module its `use` lines reach, and the declaration names the imports bind are the
same names the surface uses. `certify` checks the emitted module graph with Lean's own import
resolution, so a missing module is a refusal, not a warning.

## Backend semantics

The two backends read the same words with the same intended model, and differ in how much of that
model they can see:

| surface | `check` | `certify` |
| --- | --- | --- |
| `Int` | `i64`, overflow refused | `ℤ` |
| `Rat` | an exact reduced pair of `i128`, overflow refused | `ℚ` |
| `Real` | an opaque ordered sort, no completeness, no division | `ℝ`, the complete ordered field |
| `Complex` | two exact coordinates, not ordered | `ℂ` |

`Real` exists in `check` so a statement can be written: no rule reads it, both oracles refuse it, and
the only facts a checked file has about a real are the ones it assumed. It is an approximation of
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
| K1 | the translation and `--emit-lean`, no kernel call | `crates/certify/src/{lib,translate,emit}.rs`, `crates/cli/src/main.rs`, `Cargo.toml` | one golden test per constructor; a mutated translation changes the golden and fails |
| K2 | the propositional and quantifier tactics; `certify` invokes Lean | `crates/certify/src/tactics/{connectives,quantifiers,blocks,sets}.rs` | every `tests/notes/logic` fixture certifies; a broken tactic is rejected |
| K3 | arithmetic certificates: `arith` to `omega`, `rat_arith` to `linarith` | `crates/certify/src/arith.rs` | every `lib/*.ledger` certifies; `tests/machinery` certifies |
| K4 | `from:` on `predicate` and `symbol`; `gen --lean` emits it from the tree | `crates/ast/src/decl.rs`, `crates/parse/src/decl.rs`, `crates/generate/src/lean.rs`, `crates/generate/src/ledger.rs` | a backed predicate certifies; an unbacked one audits as `unbacked`; a wrong `from:` is refused |
| K5 | the gate: `certify` required for `lib/` and `assumptions/`; `--audit` prints the backend | `crates/cli/src/output.rs`, `crates/cli/tests/audit.rs`, `docs/shape.md` | `cargo nextest` runs `certify` on the release set; a fixture with a deleted certificate fails |
| K6 | optional typed declaration header for structures and type variables | `crates/parse/src/decl.rs`, `crates/ast/src/decl.rs`, `crates/certify/src/tactics/` | only if a target statement needs it; the proof language does not change |

K1 and K4 are disjoint: the translation does not read declarations. K2 and K3 share the tactic
module and queue. K5 depends on K2–K4. K6 is a separate decision and does not gate K1–K5.

## Trust ledger

| component | `check` | `certify` | why |
| --- | --- | --- | --- |
| the 31 rules, in `kernel::rules` | trusted | untrusted tactics | a wrong term is rejected by the kernel |
| `kernel::{env,subst,sort}` | trusted | trusted | the unfolding and the coercions decide the term |
| `arith`, `rat_arith` | trusted oracles | `omega`, `linarith` | the certificate is checked |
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

- Every existing fixture parses and checks under `check` with no edit.
- Every fixture under `lib/` and `tests/notes/` certifies; a copy with one step's formula changed
  fails `certify`.
- For each tactic, a fixture that is accepted and a mutation of that fixture that is refused.
- The statement translation has one test per constructor and a mutation test that swaps two
  constructors and is caught.
- `crates/certify` does not depend on `crates/kernel`'s rule module; a `cargo tree` test pins it.
- A `predicate` with `from: lean:X` and a declaration `X` whose type is not the predicate's
  statement is refused, with the two translations printed.
- `ledger check` on the whole tree still exits `0`; `ledger check --audit` still prints the
  primitives and premises it prints today.

## Risks

- A Lean and Mathlib dependency makes `certify` slow and network-bound. Mitigation: `certify` is a
  separate verb and a separate CI job; `check` stays offline and fast. The toolchain and Mathlib are
  pinned by revision in one file.
- The translation is small but total, and a mistake is unsound. Mitigation: one test per constructor,
  a mutation test, and no environment or tactic inside the translation.
- Emission can drift from the surface as the grammar grows. Mitigation: the grammar is frozen; a new
  constructor is a new translation case and a new test in the same change.
- The two backends can disagree, and a reader can take the weaker one. Mitigation: the audit prints
  the backend per file, and the release gate requires `certify`.
- `from:` ties a predicate to a declaration name in a tree outside this repository. Mitigation: the
  tree path is an argument, the revision is recorded in the emitted file, and a missing declaration
  is a refusal rather than a warning.

## Not in this plan

- A native CIC kernel, or any second implementation of Lean's kernel.
- Exposing dependent types, universes, or tactics in the surface.
- Proving Mathlib, or replacing `assumptions/` with proofs. The plan makes the *statements* checked
  and the *proofs* attributable; it does not make the attributed proofs derived.
- The `A`/`B` rungs of `docs/analysis/mathlib.md`: wider arithmetic and the coding library are
  orthogonal and stay separate. `certify` makes `arith` free, so A1 and A2 lose most of their value
  for the release set.

## Honesty

`certify` moves trust from thirty-one Rust functions to Lean's kernel. It does not move trust out of
the tree: a file whose `predicate`s are unbacked still rests on the author's claim about their
meaning, and a file that imports a theorem still rests on the theorem. The audit must keep printing
both counts, so a certified file with ten unbacked predicates cannot read as ten proved theorems.
