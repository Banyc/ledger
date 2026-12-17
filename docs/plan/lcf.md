# Plan: a kernel-checked ledger, surface unchanged

> Trust is a declaration's kind — `symbol`, `predicate`, `opaque` or `source:` — not a directory;
> the paths below name the tree as it was when the plan landed.

The surface stays the numbered-step language of `docs/shape.md` §5: one formula per line, a rule and
its references, blocks that open and close. Behind it, every certified script compiles to a proof term
that a kernel checks, so the trusted base is a kernel rather than the `ast::Rule::ALL` rules
`kernel/src/rules/` holds as 24 rule functions and two block dispatchers. The type theory is the
kernel's; no user writes it.

## Decisions

- The surface grammar is frozen: this plan adds one optional clause, `from:`, on a `predicate` or a
  `symbol`, and inherits the opaque sort `Any` from the unlanded `next/translate`. `def`, `lemma`,
  `symbol`, `predicate`, `mod`, `use`, the step syntax, the refusals and the numbering do not change,
  and the printed form gains only the clause, so every
  file under `std/`, `tests/` and `assumptions/` parses and checks as it does today, but for the one
  lemma K5 restates at a single sort. `check` reads `from:` and ignores it.
- Two backends read one file. `check` is the existing replay: fast, offline, trusted base of
  `ast::Rule::ALL` and the primitive registry — `arith`, `rat_arith`, `ring` and `well_ordering`.
  `certify` is a subcommand that elaborates the
  same declarations to Lean and has Lean's kernel check them. `check` stays the default for every
  edit; `certify` is the release authority.
- The kernel is Lean's, not a new implementation of the calculus of inductive constructions. Lean's
  kernel is the one component this project does not re-derive; a second kernel would be a second
  project with a second soundness argument.
- `ledger certify <files...> [--emit-lean <dir>] [--lean-root <dir>] [--audit] [--core]` emits Lean
  source, one file per module at that module's path under `--emit-lean` — module `A.B` is `A/B.lean`
  — against a pinned toolchain and a pinned Mathlib. Version one trusts Lean's elaborator for the
  type and for nothing else: the emitted terms build a proof, and Lean's kernel checks it. Version
  two prints the elaborated terms, one per step, so the term an emitter built can be read against the
  statement; the type is the elaborator's either way.
- Both versions trust more than the kernel, and the trust ledger names it: Mathlib's definitions,
  Lean's own three axioms, which a `Classical` proof or a Mathlib lemma may reach (`propext`,
  `Classical.choice`, `Quot.sound`), and the prelude's `Any`. That is why every certified declaration
  is gated on `#print axioms`: a name on that list that is none of the three, `Any`, or a declaration
  the audit already prints as unbacked or attributed fails the run, so `sorryAx` and the axiom
  `native_decide` asserts are refused rather than passing as proofs.
- The statement translation and its emitter are the new trusted code: a function from one
  elaborated declaration or justification to Lean text, refusing the shapes Translation names, and
  the `import`, `abbrev` and `axiom` lines it writes. An emitter is untrusted because a
  wrong term is rejected; a mistranslated statement is not, because the kernel would check the wrong
  theorem. It is a function of the *elaborated* formula, not of the syntax: it performs the replay's
  elaboration — `well_sorted` and `sort_of` (`kernel/src/env.rs`) over one `Sorts` per file,
  declaration by declaration in `schedule`'s order and statement by statement in step order, binding
  each block's scope through `kernel::block`, as the replay does — and records the sort each node was
  unified at. The recording is the elaboration's, not a second pass: `well_sorted` and `sort_of` take
  a recorder and `check` passes it a no-op, so the sorts have one authority and the translation sees
  the sorts the replay unified. A later `sort_of` query would not do: `sort_of` on `{}` mints a
  fresh sort, so the
  query would name a `?n` the enclosing `unify` never met and the emitted `∅` would not carry the
  element sort its parameter has.
  Source order would not do: `Sorts` is one index space for the file and `bind_params` hands out
  one index per value parameter, so a walk in another order names the file's `?n`s differently, and
  the emitted `{α : Type}` with them. A literal is written at the sort its node unified: in
  `tests/notes/arithmetic/real.ledger`'s `The_embedded_rat_rewrites(x, y)` the `1/2` of
  `1/2 + y = 3/2` is emitted `(1/2 : ℝ)`, because `y` is a real.
- The number sorts map to Mathlib: `Int` to `ℤ`, `Rat` to `ℚ`, `Real` to `ℝ`, `Complex` to `ℂ`,
  `Set T` to `Set T`, and the five set constants to `Set.univ` at their sorts, because `z_in`
  concludes `t in Z` from no premise at all (`kernel/src/rules/sets.rs:64`). The surface `Real` is the
  complete ordered field there, so analysis is *statable* in a certified file, but no certified proof
  is required to use it.
- `def` stays a macro at the surface and is unfolded by `kernel::env` before translation, so a
  certified file sees its body, as `check` does.
- Every rule `ast::Rule::ALL` holds becomes an emitter: one function per rule that writes the Lean
  term or Lean tactic it names, and the recipe each one needs is in Rules and emitters. That is 32.
  `arith` becomes `omega`, `rat_arith` becomes `linarith` over
  `ℚ` and `Complex.ext` plus `linarith` on each coordinate over `ℂ`, `ring` becomes `ring` for an
  identity and `nlinarith` for a polynomial constraint, and `well_ordering` becomes `Nat.find` plus
  `omega` over `ℤ`, so none of the four is a ledger axiom of `certify`. An emitter is not a Lean
  tactic: it has no goals and no metavariables, it runs outside Lean, and a wrong output is rejected;
  a Lean tactic (`omega`, `linarith`, `ring`) is what it may write.
- A `predicate` or `symbol` may carry a `from:` clause naming the Lean *definition* that is what it
  means: a `Prop`-valued `def` for a nullary predicate, a function into `Prop` for an applied one, a
  function for a symbol that takes arguments, a value for one that takes none, since `symbol c :
  Complex` is a term and not an application. The emitted file abbreviates the ledger name to that
  constant, annotated with the translated signature — `abbrev Short : ℂ → Prop :=
  New.Endgame.Short`, `abbrev zeta : ℂ → ℂ := New.zeta` — so a step stating `Short(i)` and a
  lemma citing a theorem about it are both checked against that definition, and a definition of the
  wrong arity or sort fails at the declaration. An unbacked declaration is emitted as a Lean `axiom`
  and the audit names it. The
  clause is the existing source token after the signature: `predicate Short : Complex from:
  lean:New.Endgame.Short`, `symbol zeta : Complex -> Complex from: lean:New.zeta`. The production is
  `("from" ":" source)?`, optional, last, and the only addition this plan makes to §5 of `shape.md`;
  `from` is read only in that position: `parse::lexeme::KEYWORDS` already lists it, so no identifier
  spells it and the clause reserves no name. The clause is authored only where its declaration may
  stand: `under_assumptions` refuses a `symbol` or a `predicate` outside `assumptions/`, so a backed
  name is a trusted-base declaration and a `from:` in `std/` is refused with it, by the gate and not
  by the parser. The identifier's module part is a path under
  `--lean-root <dir>`, a Lake package whose sources the system names: `lean:New.Endgame.Short` is
  `New/Endgame.lean` declaring `Short`, and the import resolves
  `<dir>/.lake/build/lib/lean/New/Endgame.olean`, so `certify` writes `import New.Endgame` and
  prepends that build directory to the `LEAN_PATH` the pinned package already sets. The prepend
  trusts the tree and not only the constant a clause names: its oleans come first, so a module it
  holds under the name of one the prelude imports is that module for the run, and the `backed`
  count names the constant, never the tree behind it. An import
  resolves an artefact and not a source file: the tree `--lean-root` names is the caller's to build
  with `lake build`, `certify` builds nothing, and a root whose build directory holds no
  `New/Endgame` is refused rather than handed to Lean as a missing module. An identifier with no
  dot names no module, so there is no path to resolve and it is refused, and a `from:` with no
  `--lean-root` has no tree to resolve against, so it is refused too when Lean is asked to run,
  since `certify` resolves an artefact only in a tree it was given. The system the token names
  must be `lean`: nothing else is resolved here, so any other is refused. The arity and the sort are
  Lean's to check and not the emitter's: the emitted abbreviation and its applications are
  elaborated, and a definition of the wrong type fails under the declaration's line, its message
  carried as the reason.
- A theorem cannot back a predicate. A theorem's type is a proposition, so no theorem has an
  abbreviation's type — `ℂ → Prop` for `predicate Short : Complex`, `Prop` for a nullary one, `ℂ`
  or `ℂ → ℂ` for a symbol — and Lean refuses the `abbrev` under the declaration's line, as it
  refuses a definition of the wrong arity or sort. Recovering a theorem's statement instead would
  mean re-elaborating Lean's printed type here, which is the translation trusting the printer. A
  theorem is cited by a lemma's `source:`, as today; the two clauses name different things, a
  definition and a theorem, so nothing compares their spellings, and an import is emitted as a Lean
  `axiom` of the translated statement — which is why its fidelity is the author's claim in both
  modes, as `shape.md` §10 says, and no certificate here settles it.
- Certified output is never printed unless `--core` is asked for. `--emit-lean` writes the tree and
  calls nothing; `--core` prints the elaborated terms and needs version two.
- Refused in the surface: raw Lean or core terms, user-written Lean tactics, implicit arguments,
  user instance or typeclass syntax, universe variables, and `simp` sets. The surface stays explicit
  and line-local. An emitter may call a Lean tactic that uses typeclass search, and does: `linarith`
  over `ℚ` resolves instances for a sort the surface already fixed.
- No new primitive is introduced by this plan. `arith`, `rat_arith`, `ring` and `well_ordering` keep
  their ids and their meaning in `check`; in `certify` they are derived, and
  `ledger primitives --certify` prints the pin files and the unbacked, backed and attributed names
  instead. `docs/inventory/division.md` added `ring`, a `decision` over `Int` with a proof that
  cites it, and its D3 edits this plan for that reason: a step citing an id in `Rule::ALL` with no
  arm is a step `certify` refuses, so `ring` is a fourth arithmetic arm, with the recipe in Rules
  and emitters, and `std/int/division.ledger` is in K3's acceptance.

## Layers

| layer | holds | trusted in `check` | trusted in `certify` |
| --- | --- | --- | --- |
| `parse` | the frozen surface grammar | reading | reading |
| `ast` | terms, formulas, declarations | — | — |
| `kernel::{env,subst,sort}` | unfolding, substitution, the sorted elaboration | yes | yes: they fix the terms and the coercions the translation sees |
| `kernel::{block,schedule}` | what a block opens with, the step-number frame and `let` scope it binds, where it ends, and the order a file's declarations take | yes | yes: the emitter binds a block's scope and frame and writes a file in that order |
| `kernel::check` | the step replay and the primitive gate | yes | the replay runs for the audit's `backend:` field and never as the certificate; a step it refuses is a step `certify` may still accept |
| `kernel::primitives` | the primitive registry, and the audit's unbacked, backed and attributed classification | yes | yes for the audit's counts, never for the certificate |
| `kernel::rules` | `ast::Rule::ALL` | yes | no; replaced by emitters |
| `certify` | statement translation, emitters, Lean emission, the runner | absent | the translation, the emission and the runner's reading of Lean's answer |
| Lean elaborator | emitted text to a term | absent | the type, in both versions |
| Lean kernel | typing and definitional equality | absent | yes |
| Lean's axioms | `propext`, `Classical.choice`, `Quot.sound` | absent | reachable, and listed by `#print axioms` |
| Mathlib | the number tower and set theory | absent | pinned |
| `modules`, `cli` | paths and printing | — | — |

`certify` may see `ast`, `parse`, `modules` and
`kernel::{check,env,subst,sort,block,schedule,primitives}`, and may not see `kernel::rules`.
`kernel::check`'s step replay is called to fill the audit's `backend:` field and for nothing else:
no step is accepted or refused on the replay's word. The declaration gate is not that replay, and
`certify` shares it: `env` checks a signature and a name's ownership, `schedule` orders the
declarations, and `under_assumptions` confines a symbol, predicate or import, so a declaration the
gate refuses is a declaration `certify` refuses. `kernel::rules` becomes
`pub(crate)`, which is the pin: the compiler refuses the edge, and a rule keeps one authority, so the
two backends cannot share a bug it would take two reviews to find. The block contract is not a rule:
`expectations` and `conclusion` (`rules/blocks.rs`) decide what a block must open with and end at,
both backends read them, and they move to `crates/kernel/src/block.rs` with `Expectation`, `Side`
and the `Opening` a block binds — the scope, the witness name `witness_name` reads off the witness
line, and the `escapes` refusal — because `certify` derives a block's scope to sort its steps, and
that derivation duplicated would fix the sorts the translation emits, which is the one mistake the
kernel cannot catch. The derivation is the two arms of `Checker::block_rule` and `Checker::nested_scoped`
that bind the variable: `Intro` at `element(set)` and `Witness` at `element(bind.set)` after
`witness_name`. Those arms move as one `block::open` over a `&mut Sorts` and an `&Env`, so `check`
calls it at both sites and no caller composes the bind itself. The frame around those arms moves with
them: the step-number map that says which statement each number names and which are in scope, the
`let`/`Env` scope a block opens and closes, and the `owned`/`claimed` refusal of a bound name. A
`well_ordering(k, bound)`, a `duality` and a `set_ext` read the cited fact's shape and terms, not
only its Lean name, so a frame duplicated in `certify` would build a term from the wrong statement;
one `block::frame` over the same `&mut Sorts` and `&Env` gives both backends that map. The declaration
order is the same kind of shared authority: `schedule` (`check.rs`) decides which declaration comes first, `certify` must
write a file's declarations in
that order because Lean has no forward reference, and it moves to `crates/kernel/src/schedule.rs`
beside it. `tests/machinery/forward.ledger` cites `Nonneg_of_subset` above the line that declares
it, so a source-order emitter refuses a file `check` accepts. A `cargo tree` assertion would pin a
crate edge and could not express this, since `certify` must depend on `kernel` for the elaboration
and `crates/generate` already does.

## What each mode claims

| mode | claim | when it runs |
| --- | --- | --- |
| `check` | this follows from these premises by these rules and these primitives | every edit, and never a gate on `certify` |
| `certify` | Lean's kernel accepts a proof of the translated statement, from the translated premises | the release set: `std/`, `assumptions/`, and the files a release names |

Both modes prove one proposition where every sort resolved and no name is backed: `check`'s sorts are
approximations of the intended model that cost provability and never truth (Backend semantics), so
the disagreement rule is about defects, not about meaning. A `from:` name is the one exception:
`check` reads it as the relation or function its signature gives, a trusted name nothing defines,
and `certify` as the definition the clause names (Translation), so a step that mentions one is not
the same proposition in the two modes. Where a sort did not resolve and the translation binds it,
`certify`'s statement is the same formula at a type parameter (Translation), which is stronger; it
refuses the shapes Translation names instead, and either outcome costs a proof and never a claim.
`certify` is the authority for a released claim, because its support is a kernel check
rather than the replay and its rule functions.

`certify` may accept a step `check` refuses. Lean's tactics are stronger than the one-variable linear
oracle; that is allowed and the audit prints `backend: certify` for it. A declaration is not a step:
the declaration gate is shared, so `certify` refuses a symbol, predicate, import or definition the
gate refuses, and a lemma the gate refuses for its name, parameters or premises; it may still accept
a lemma whose only refusal was a step. `certify` may not accept a step whose translation or
certificate is missing. A file in the release set that `check` accepts and
`certify` refuses is a defect in one of the two — the replay over-accepted or `certify` under-proves —
and never a waiver; none of the refusals Translation names stands in `std/` or `assumptions/`, so
none excuses one. A file that rests on a `from:` name is outside that rule, because the two modes
read the name differently: `certify` judges it against the definition the clause names, so a refusal
there is the author's definition and not the replay's over-acceptance. A lemma whose audit says
`backend: check` alone carries no released claim at all.

## Translation

`Formula`, `Term`, and each of the three `Justification` forms translate structurally, from the
elaborated tree the kernel handed the translation:

| surface | Lean |
| --- | --- |
| `a = b`, `a < b`, `a in b` | `a = b`, `a < b`, `a ∈ b` |
| `false`, `!F`, `F && G`, `F || G`, `F => G` | `False`, `¬F`, `F ∧ G`, `F ∨ G`, `F → G` |
| `all x in a: F` | `∀ x, x ∈ a → F` |
| `some x in a: F` | `∃ x, x ∈ a ∧ F` |
| `{}`, `{x in a: F}`, `power_set(a)` | `(∅ : Set T)`, `{x ∈ a | F}`, `𝒫 a` |
| `Z`, `Rat`, `Real`, `Complex`, `Any` | `Set.univ` at `Set ℤ`, `Set ℚ`, `Set ℝ`, `Set ℂ`, `Set Any` |
| `a \| b`, `a & b` | `a ∪ b`, `a ∩ b` |
| `a - b` | `a \ b` when both sides are sets, `a - b` when both are numbers, the sort the elaboration unified deciding which |
| `a + b`, `a * b` | `a + b`, `a * b` at the wider of the two sorts |
| `n`, `p/q` | `(n : S)`, where `S` is the sort of the position the literal fills, and `((p : ℚ) / q)` when `S` is `ℚ`, `(↑((p : ℚ) / q) : S)` otherwise |
| `i`, `p/q i` | one `Imag(p/q)` node, `i` being the ratio `1/1`: `Complex.I` when the ratio is `1/1`, `(↑((p : ℚ) / q) : ℂ) * Complex.I` otherwise |
| `f(a, ...)` for a `symbol` | the same application, at the translated sorts |
| `P(a, ...)` for a `predicate` or parameter | the same application to a `Prop`-valued function |
| `sort` | `ℤ`, `ℚ`, `ℝ`, `ℂ`, `Any`, `Set T` |

Every coercion is written, not left to Lean, and so is every grouping. Every compound operand is
written with its own parentheses, and not left to Lean's precedence either: the surface's `||` and
`&&` are left-associative and its `|`, `&`, `+` and `-` share one left-associative level
(`parse/src/formula.rs` holds both parsers), while Lean's `∨` and `∧` are right-associative and
its `∪` and `∩` sit at two levels where the surface has one, so a bare join parses `a || b || c`
as `a ∨ (b ∨ c)` where the tree is `(a ∨ b) ∨ c`, and `a | b & c` as `a ∪ (b ∩ c)` where the tree
is `(a | b) & c`. The
surface printer already groups this way for the same reason (`ast::Formula`'s `disj_rhs_text`,
`ast::Term`'s `binary`), and the emitter does the same, so the text parses back to the tree the
translation was handed. `sort_of` (`kernel/src/env.rs`) returns a literal's own sort and never the
sort it embeds into: `Int` for `n`, `Rat` for `p/q`. The
embedding is
`Sorts::embed`'s result at the enclosing `=`, `<`, `+`, `*` or `-`, so a literal is emitted at the
sort of the position it fills, read from the parent, and not at `sort_of`'s answer for the literal
alone. `x + 1` at `x : Real` emits `x + (1 : ℝ)`, `1/2 + 1` at `Rat` emits `((1 : ℚ) / 2) + (1 : ℚ)`,
and a `Rat` written where a `Complex` is stated emits `(↑((p : ℚ) / q) : ℂ)`: the quotient is formed
at `ℚ` and the cast is written around it, because Lean reads an operator inside a cast's position at
the cast's type, so `((p : ℚ) / q : ℂ)` would divide in `ℂ`, which `ratCast_re` does not rewrite. A
literal's spelling never decides its Lean sort, and no numeric literal is emitted without its sort.

The translation is injective at a fixed sort and commutes with `substitute` (`kernel/src/subst.rs`)
and `rename` (`ast::Formula::rename`). That is what makes `hypothesis`, `eq_refl` and `eq_subst`
survive it: those rules compare structurally, and Lean's `exact`, `rfl` and `rw` compare up to
definitional equality, so the translated step is accepted wherever the surface one was at one sort.
`eq_subst` is the one rule whose step can land at another sort, because it rewrites a term of one
sort into a position at another, and `same` compares the `ast`, which carries no sorts; so such a
step is accepted by `check` and refused by `certify`:
`tests/notes/arithmetic/real.ledger`'s `The_embedded_rat_rewrites(x, y)` was the case; K5 restated
it at one sort (`1/2 + y = 3/2` at `Real`), so no cross-sort `eq_subst` remains. The direction is a
refusal, never a wrong theorem.

A declaration is more than a formula: a value parameter becomes a binder on the emitted theorem, at
the sort the elaboration gave it, `given n: F` becomes a Lean hypothesis, `let` is unfolded
before translation like any other `def`, and `by Lemma(...)` becomes the Lean theorem with its
parameters applied — a value parameter as its translated term, a predicate parameter as the lambda
below — and then the cited premises in the cited order: an arity-one argument is `fun x => F*` at
the parameter's sort, `x` being the argument's one free variable, and an arity-zero one is the
translated formula, which is the whole atom the replay's `substitute_predicate` replaces. `Nonneg_of_subset(P = !P(n))` in `std/int/induction.ledger` is
`Nonneg_of_subset (P := fun n => ¬ P n)`. A `Param::Predicate{arity 1}` is a binder `{P : T → Prop}` at
the one sort its applications have, which the translation collects because `well_sorted_atom`
(`kernel/src/env.rs`) reads an application's argument sort and discards it, holding only the
parameter's arity: `T` is `{T : Type}` where that sort is an unresolved `?n`, and a lemma that
applies one such parameter at two sorts has no single `T`, so `check` accepts it and `certify`
refuses it. An `arity 0` one is `{P : Prop}`, and an arity-one one at `ℤ` is `{P : ℤ → Prop}`:
`Induction(P/1)` keeps its schematic statement, and the renaming `shape.md` §3 describes for a
zero-argument instance is the same substitution the emitted term carries.

`?n` is a sort before a use pins it. `Sorts::numeric` pins `+` and `*` to `Int` (`sort_of`) and `<`
to an ordered number sort (`well_sorted_atom`), both in `kernel/src/env.rs`, so `a + b = b + a` at
two parameters is a statement about `ℤ` and not about a polymorphic `+`. `=`, `-` and `in` never call
it: they `embed` or `unify`, so a parameter's sort can still be `?n` when the declaration is done
(`a = b`, `x in {}`). A resolved `?n` is emitted at its sort. An unresolved one becomes
`{α : Type}`, named by the variable's index, unless it sits at one of the four shapes below. `{}`
and a comprehension's element sort are fresh sorts that belong to no parameter, and a parameter's
own sort is still `?n` when only `=` meets it; each of the three becomes a type parameter. No
instance binder is authored, because every operator that reaches an instance has a concrete sort
by then, and `=` and `in` need none at any type.

`Any` is the one sort that is neither: it is not a `?n` and it does not become a `{α : Type}`. A
`symbol identity : Any -> Any` denotes one function, so a type parameter per declaration would emit
`axiom identity : ∀ {α β : Type}, α → β`, which proves `False`. `Any` is therefore a single
opaque Lean type for the whole tree, declared once in the pin's `Test.Seq` module that every emitted
file imports, as
`axiom Any : Type`: a definition would narrow it to a type the kernel proves things about —
`Any := Unit` gives `identity x = x` for a symbol nothing defines — and an `opaque` would be equally
trusted while `#print axioms`, which reports an axiom and not an opaque constant, could not show it.
`#print axioms` therefore lists `Any` on every theorem that mentions it, beside the four number
sorts: `x in Any` is `x ∈ (Set.univ : Set Any)`, and K4 adds the two `translate.rs` cases the sort
needs.

Four unresolved shapes are refused instead of bound. A set-or-number operator at an unresolved
sort — `a - b`, `a | b`, `a & b`: `-` is subtraction on a number and difference on a set, `∪` and
`∩` are instances of `Set`, and unification leaves both operands at the one unsolved sort rather
than fixing them as sets, so `a | b = b | a` at two parameters is a step `check` accepts (as a
premise, `hypothesis` reads it back) and the emitter has no set sort to write them at: forcing
`Set α` would be the emitter fixing a sort the replay never fixed. And a primitive's step at an
unresolved sort: the oracle gate is
`Sorts::compatible`, which does not bind (`reads`, `kernel/src/check.rs:1005`), so `1. x = x by
arith` is accepted today at a sort that is never fixed, while the recipes are about `ℤ` and `ℚ`. A
term is emitted at its own sort or not at all, so such a step is refused rather than narrowed to the
primitive's sort. All four are refusals, not wrong claims, and no fixture in the tree has any of the
four shapes (`a | b` and `a & b` appear in no fixture).

## Rules and emitters

`certify` has one function per rule, and each writes the step it names. The inferential rules are one
term; the ones with a block or an oracle need the recipe below, and the recipe is the whole of what a
reviewer has to doubt.

| rule | emitted |
| --- | --- |
| `hypothesis(n)` | `exact h{n}` |
| `modus_ponens`, `and_*`, `or_intro_*`, `not_elim`, `ex_falso`, `all_elim` | the matching elimination or introduction, applied to the cited hypotheses; `modus_ponens` and `not_elim` read their two citations in either order (`kernel/src/rules/connectives.rs`), and `std/int/induction.ledger` cites `not_elim` both ways, `:63` with the negation first and `:72` with it second, so the emitter tries both |
| `some_intro` | `⟨t, h_mem, h_F⟩`: the witness, then the membership, then the body, which is the order `∃ x, x ∈ a ∧ F` reads |
| `eq_refl` | `rfl` |
| `eq_subst(h, F)` | `rw [h]` on `F`, in whichever direction closes the goal |
| `z_in` | `Set.mem_univ _` |
| `set_ext` | `Set.ext` with both directions read off the two `all` facts |
| `comprehend_in`, `comprehend_out` | `Set.mem_sep_iff`, both directions |
| ~~`empty_elim`~~ retired: `std/set/terms.ledger` proves it as a theorem, the `false` body of `Empty_set(W) = {x in W: false}` read through `comprehend_out` |
| `duality` | `Classical.not_forall` with `Classical.not_imp` out of `¬∀`, the one direction that needs classical logic; the other three — out of `¬∃`, into `¬∃`, and into `¬∀` — are constructive |
| `classical` | `Classical.byContradiction` |
| `arith` | `omega` |
| `rat_arith` | `linarith` over `ℚ`; over `ℂ`, `Complex.ext`, then each cited premise, a complex equality, split into its two coordinates by `Complex.ext_iff.mp`, then `simp only` of the coordinate lemma of every constructor the translation emits — `Complex.add_re`/`add_im`, `sub_re`/`sub_im`, `mul_re`/`mul_im`, `neg_re`/`neg_im`, `ofReal_re`/`ofReal_im`, `ratCast_re`/`ratCast_im`, `intCast_re`/`intCast_im`, `natCast_re`/`natCast_im`, `one_re`/`one_im`, `zero_re`/`zero_im`, `I_re`/`I_im` — on the goal and on those coordinate facts, then one `linarith` per coordinate, because a coordinate of a product, of a numeral, of `i` or of a negation is not linear until it is rewritten, and an unsplit premise is an atom of type `ℂ` that `linarith` cannot read; a goal of `false` takes no `Complex.ext` and closes with one `linarith` on whichever coordinate the split premises contradict, which is what `kernel/src/rules/arithmetic.rs` accepted when it read the two coordinates apart |
| `ring` | `ring` for an identity, `nlinarith` for a polynomial constraint |
| `well_ordering(k, bound)` | `Nat.find` over `n ↦ (n : ℤ) ∈ a`, with `k.toNat` as the `∃ n` it needs — `k in a` and the bound at `k` give `0 ≤ k` — `Classical.decPred` for the decidability `Nat.find` requires, `Nat.find_min'` at `n.toNat` for each `n in a` with the bound at `n` giving `0 ≤ n`, so `(n.toNat : ℤ) = n`, and `omega` for `m < n || m = n` |
| `intro`, `suppose`, `witness` | the block's opening line, emitted as the hypothesis it names |
| `imply_intro`, `not_intro`, `all_intro` | the opening line as the binder the block introduces, then one `have` per step after it, closing at what `kernel::block::conclusion` requires |
| `some_elim` | `obtain ⟨x, h{n}⟩ := h` on the cited fact, the nested pattern binding the opening line — step `n` — as the conjunction it states, then the block's steps as `have`s; the witness is a fresh name, because `check` refuses a conclusion that mentions it |
| `or_elim` | `Or.elim` on the cited disjunction, one branch per block, the opening line as the branch's binder and each step after it a `have`, both closing at `conclusion` |

The surface writes `a ≤ b` two ways the kernel reads — `a < b || a = b` in either order, and
`!(a < b)` — and `omega` takes both. `linarith` and `nlinarith` take a comparison, so `rat_arith`
and `ring` rewrite those two shapes in the goal and in the cited facts to `a ≤ b` and `b ≤ a`
(`le_iff_lt_or_eq`, `not_lt`) before them: without the rewrite `linarith` ignores a disjunctive
premise and turns a disjunctive goal into `False`.

Every numbered step is a named hypothesis — a `have`, or the binder a block's opening line
introduces — because that is what maps a Lean error to a `.ledger` line:
Lean's position is the emitted one and the name carries the step's number. `well_ordering` is classical and
noncomputable. Every step a `rat_arith` reads in `tests/notes/arithmetic/complex.ledger` writes `i`,
so `Complex.I_re` and `Complex.I_im` are part of the rewrite and not an optimisation. `check` splits
a step that writes `i` into two `Rat` coordinates and decides each with the
one-variable interval oracle (`kernel/src/rules/arithmetic.rs`, `coordinates`), while `linarith` is
asked about the two real coordinates, so a certified complex step may hold where the oracle refuses:
that is the allowed direction.

## Modules and use

`mod` decides which files the tree holds and `use` which symbol a module takes from another, and the
emitted tree mirrors the ledger tree:

| surface | Lean |
| --- | --- |
| `mod lean;` in `assumptions/main.ledger` | `import lean`, for `assumptions/lean/mod.ledger` |
| `mod Statements;` in `assumptions/lean/mod.ledger` | `import lean.Statements` |
| `use crate::order::Nonneg;` | `import order`, and the citation written `order.Nonneg` |
| `use super::super::root::Ring;` | the same, resolved from the file's module path |

The Lean module name is `modules::Layout::build`'s module path for the file with `crate` dropped and
`::` written `.`, except that `crate` itself — the root file — is named by its stem, or by the name
of its own directory when the file is a `mod.ledger`, since a directory module takes the directory's
name. That function is the one authority on which file is which module; the dotted spelling and the
root's name are the whole of what `certify` adds to it. `certify` is given the root file, as `ledger
structure` is: `assumptions/main.ledger` is `main`, `assumptions/lean/mod.ledger` is `lean`,
`assumptions/lean/Main.ledger` is `lean.Main`, and `assumptions/riemann.ledger` is `riemann`. A
directory module is a Lean module of its own, so its emitted file is `lean.lean` beside the `lean/`
directory its children become, which is the one layout Lean's import resolution accepts. `mod X;`
emits the import of `X`'s module in the file that declares it, so the import graph is the `mod` graph
and not a flattening of it. Every emitted file also writes the prelude's import, because `Any` is
one type for the tree and a copy in each file would be a second type, and because the prelude imports
Mathlib, which is where `Set`, `ℂ`, `Complex.ext` and `Nat.find` come from and what puts
`Classical.decPred` and the Lean tactics in scope: a file that imported only the prelude's `Any` could not
state its first formula. A `use` names a symbol a file may cite from another module. `check <main.ledger>` binds it; a
single-file `check` still replays one file and registers no `use`, so a formula that spells one is
refused there. `certify` resolves the same binding, loads the target declaration's signature, emits
the target module's `import`, and writes the citation under that module's namespace; a `use` that
resolves to no symbol is refused before Lean runs, because `Layout::build` resolves every one. Each
emitted file wraps its declarations in `namespace <its Lean module name>`, so no ledger name meets a
Mathlib constant: `Statements.ledger` declares `riemannZeta` and `std/int/induction.ledger` declares
`Zero`, and both are root-namespace names there. A same-file citation is the bare name; a `use`d
citation is qualified by the target module's namespace.

`check <main.ledger>` builds this tree; `check <file>` replays one file and the per-file replay does
not see `mod` or `use` (`shape.md` §6). `certify` resolves the same tree: the file it is given is the
root of its walk, as `ledger structure` reads one. A root that declares a `mod` has its directory
walked, and a file no `mod` reaches is refused because `layout` refuses it. A root that declares no
`mod` is a module of its own with no import but the prelude, and nothing beside it is read — the
standalone fixtures under `tests/` are that shape, while `std/main.ledger` reaches the library
modules. A module that declares nothing writes no file and is not imported, so an empty module
named `mathlib` does not shadow Mathlib on a case-insensitive filesystem.
`certify` then
checks the emitted graph with Lean's own import resolution, so a missing module or an import cycle is
a refusal, not a warning, and a run that would write one module twice is refused before Lean is
asked: a root is named by its stem and a child by its `mod` name, so `std/order.ledger` and the
`order` of `tests/machinery/tree/main.ledger` are the module `order`, and one emit directory holds
one file of that name.

## Backend semantics

The two backends read the same words with the same intended model, and differ in how much of that
model they can see:

| surface | `check` | `certify` |
| --- | --- | --- |
| `Int` | `i64`, overflow refused | `ℤ` |
| `Rat` | an exact reduced pair of `i128`, overflow refused | `ℚ` |
| `Real` | an opaque ordered sort, no completeness, no division | `ℝ`, the complete ordered field |
| `Complex` | two exact coordinates, not ordered | `ℂ` |
| `Any` | an opaque sort, no primitive reads it | one opaque type, the same for every file |

`Real` exists in `check` so a statement can be written: no primitive reads it, and the only
arithmetic facts a checked file has about a real are the ones it assumed. It is an approximation of
`ℝ` in the only direction that matters: every axiom `check` has of it holds there, so a `check`
refusal caused by `i64`, by `i128`, or by the missing `Real` axioms costs a proof and never a
statement. Neither backend is the stronger claim where every sort resolved and no name is backed,
because both prove one proposition; a `from:` name is the exception (What each mode claims). The
difference is what each can decide, and `certify --audit` prints the backend per
lemma because the prover that accepted it is part of what the line reports.

Two consequences the audit must not blur. `certify` is an independent check of the *statement* and
not of `check`: the two share no rule, and what they do share — the unfolding, the substitution and
the sorts — is trusted by both (Layers), so a bug there is the one shared defect, and a `check`
verdict that is false in the intended model is a `check` defect `certify` cannot mask, because
`certify` takes no step on the replay's word: it runs it to fill the audit's `backend:` field and
nothing else. And a lemma both accept has one proposition with two supports, of which only the
kernel is a proof in the sense a release may cite — one proposition but for a step through a
`from:` name, which the two read as different things.

## Stages

| stage | buys | files | acceptance |
| --- | --- | --- | --- |
| K1 | the translation, `--emit-lean`, the emitted prelude that imports Mathlib and declares `Any`, `--core` refused as version two, the block contract, the frame and the declaration order in their own modules, and `kernel::rules` made `pub(crate)`; no Lean invocation | `crates/certify/src/{lib,translate,emit}.rs`, `crates/certify/Cargo.toml`, `crates/certify/lean/{lean-toolchain,lakefile.toml,lake-manifest.json,Test/Defs.lean}`, `crates/kernel/src/{lib,block,schedule,check,env}.rs` (the 12 `rules::Expectation` reads follow the re-export, `Opening`, `open`, `witness_name`, `escapes`, `Frame` and `owned`/`claimed` move out, and `well_sorted` and `sort_of` take the recorder), `crates/kernel/src/rules/{mod,blocks}.rs`, `crates/cli/src/main.rs`, `crates/cli/Cargo.toml`, `Cargo.toml`, `Cargo.lock`, `.gitignore` | one golden test per constructor; a translation that does not commute with `substitute` fails; `crates/certify` fails to compile against `kernel::rules`; a `forward.ledger`-shaped file emits its citing lemma second |
| K2 | the propositional, quantifier and set-theoretic emitters, `hypothesis`, `eq_refl`, `eq_subst`, `set_ext`, `ex_falso`, `classical` and `duality`; the Lean runner, which reads the pin files and maps Lean's message to the step that failed, so `certify` invokes Lean | `crates/certify/src/{lib,lean}.rs`, `crates/certify/src/emit/{mod,connectives,quantifiers,blocks,sets,structure,equality}.rs` | every `tests/notes/logic` fixture certifies; deleting one emitted `have` from an emitted fixture makes the run exit nonzero |
| K3 | arithmetic certificates: `arith` to `omega`, `rat_arith` to `linarith`, `ring` to `ring` and `nlinarith`, `well_ordering` to `Nat.find` | `crates/certify/src/{lib,arith,order}.rs`, `crates/certify/src/emit/mod.rs` (the arithmetic dispatch arms) | every file under `std/` certifies from `std/main.ledger`, `induction.ledger`'s `well_ordering` step and `std/int/division.ledger` included; `tests/machinery` certifies but for `tests/machinery/assumptions/opaque_sort.ledger`, which K4's `Any` cases close |
| K4 | `from:` on `predicate` and `symbol`, `Any` in the translation, and `primitives --certify` with the unbacked, backed and attributed counts | `crates/ast/src/decl.rs`, `crates/parse/src/decl.rs`, `crates/parse/tests/roundtrip.rs`, `crates/certify/src/{translate,emit}.rs`, `crates/kernel/src/primitives/mod.rs`, `crates/cli/src/main.rs`, `crates/cli/src/output.rs`, `crates/cli/tests/certify.rs`, `docs/shape.md` | a backed predicate certifies and prints `backed: 1` with the constant it names; an unbacked one prints `unbacked`; an import prints `attributed`; a `from:` under a system other than `lean`, or naming a module the given root has not built, is refused by `certify`; an emit-only run writes the `abbrev` without resolving the artefact; a definition of the wrong arity or sort fails Lean's elaboration under the declaration's line; `tests/machinery` certifies, `opaque_sort.ledger` included; the roundtrip test asserts the printed clause, which a dropped clause fails |
| K5 | the gate: `certify` required for `std/` and `assumptions/`; `certify --audit` prints the backend | `crates/cli/src/output.rs`, `crates/cli/tests/audit.rs`, `crates/cli/tests/certify.rs`, `tests/notes/arithmetic/real.ledger`, `docs/shape.md`, `AGENTS.md` | the certify test refuses a step whose `.ledger` formula is mutated, exits `2` when the pin directory or the Mathlib manifest is missing, and passes twice in a row with identical emitted bytes |
| K6 | optional typed declaration header for structures and type variables | `crates/parse/src/decl.rs`, `crates/ast/src/decl.rs`, `crates/certify/src/emit/` | only if a target statement needs it |

The shared files are `crates/cli/src/main.rs` (K1, K4), `crates/cli/src/output.rs` (K4, K5),
`crates/certify/src/lib.rs` (K1, which writes it, and K2 and K3, which append their `mod` lines),
`crates/certify/src/translate.rs` (K1, which writes it, and K4, which adds the `Any` cases),
`crates/certify/src/emit.rs` (K1, which writes it, and K4, which adds the `abbrev` and its
`import`), `crates/certify/src/emit/mod.rs` (K2, which writes it, and K3, which adds the
arithmetic arms), `crates/cli/tests/certify.rs` (K4, which starts it, and K5, which adds the gate's
cases), and `docs/shape.md` (K4, K5): the stages are serial on them and no partition is claimed. K5
depends on K2–K4. K6 supersedes the frozen grammar and queues behind K4, touching the same two
declaration files; it is not in this train.

That list is against `main`. `next/translate` is unlanded, and five of the files it edits are K4's
and K5's: `crates/ast/src/decl.rs`, `crates/parse/src/decl.rs`, `crates/cli/src/main.rs`,
`crates/cli/src/output.rs` and `docs/shape.md`. It adds an opaque sort `Any` to a signature, a term
and the kernel's `Sort`, and it edits `crates/kernel/src/{check,env,sort,subst}.rs`. K4 and K5 wait
for it to land and rebase onto `main`; `Any`'s two
`crates/certify/src/translate.rs` cases are then K4's, because
`tests/machinery/assumptions/opaque_sort.ledger` arrives with the train. The translation matches
`Sort` and `Term` exhaustively, so the pair is also the arms that refuse `Any`
until K4's cases replace them: K1 carries them if the train lands first, the train's rebase
carries them if K1 does, and the tree compiles either way. K1's new kernel files are
disjoint from it; the four files both touch are `crates/kernel/src/{check,env}.rs`,
`crates/cli/src/main.rs` and `Cargo.lock`, which K1 writes too, and K1 rebases on the train over all
four if it lands first.

The stage list is the order of work, not an order of belief: K1's translation is trusted as soon as
it exists, so `crates/certify` is not run against a fixture until K2 and no file is certified until
Lean runs in the same stage that first calls it.

## Trust ledger

| component | `check` | `certify` | why |
| --- | --- | --- | --- |
| `kernel::rules` | trusted | untrusted emitters | a wrong term is rejected by the kernel |
| `kernel::check` | trusted | untrusted: its step replay is called only to fill the audit's `backend:` field | the replay fixes which rule a line cites; its declaration gate is `env`, `schedule` and `under_assumptions`, shared with `certify` |
| `kernel::{env,subst,sort}` | trusted | trusted | the unfolding and the coercions decide the term |
| `kernel::{block,schedule}` | trusted | trusted | the frame, the block scope and the declaration order decide the terms and the order the translation sees |
| `kernel::primitives` | trusted | trusted for the audit's unbacked, backed and attributed counts | `stood_on` and `declared` decide what the gate reads, and a second count would be a second authority |
| `arith`, `rat_arith`, `ring` | trusted oracles | `omega`, `linarith`, `ring` and `nlinarith` | the certificate is checked |
| `well_ordering` | trusted axiom | `Nat.find`, `Classical.decPred`, `omega` | Mathlib's `Nat.find`, Lean's `Classical.decPred` and `omega`; classical, hence noncomputable |
| `symbol`, `predicate` without `from:` | trusted | trusted axioms | nothing defines them |
| `imported`, a lemma whose tail is `source:` | trusted | a Lean `axiom` of the translated statement, and the audit groups it under its system | nothing in either tree derives it |
| `predicate`, `symbol` with `from:` | trusted | the named definition, by abbreviation | identity is the whole check; the definition's meaning is the author's |
| the `--lean-root` tree | absent | trusted | its oleans precede the pin's on `LEAN_PATH`, so a module it holds under a name the prelude imports is that module for the run, and no count names it |
| the statement translation and its emitter, the Lean runner's reading of the exit status and of the `#print axioms` line, and that gate | absent | trusted | it decides which theorem is checked, which constant a name abbreviates, and — reading the printed axioms — whether the proof reached more than the three |
| Lean's elaborator | absent | the type, in both versions | it fills every implicit the emitted text leaves, and its printing is how a type reaches the kernel; a term it writes is the kernel's to reject |
| Lean's axioms | absent | `propext`, `Classical.choice`, `Quot.sound`, reachable and listed by `#print axioms` | Lean core: `Classical.byContradiction` alone reaches all three |
| the prelude's `Any` | absent | one `axiom`-declared type, listed by `#print axioms` | a type with no equations, so an unbacked symbol keeps its freedom (Translation) |
| Mathlib | absent | pinned | the number tower, `Set` and their lemmas; `#print axioms` covers what a proof reaches and not whether `ℂ` is the intended `ℂ` |
| parser, printer, CLI | trusted reading | trusted reading | reading is not a mathematical claim |

`ledger primitives --certify` prints the Lean revision, the Mathlib commit, the statement
translation's version, and every `symbol`, `predicate` and `imported` in the files it is given,
counted apart: `unbacked` for the names nothing defines, `backed` for the names a `from:`
abbreviates, each with the constant it names, and `attributed` for the statements another system is
trusted for. A file with none of the three prints `nothing` for its counts. The counts `assumptions/` needs are on that line — `unbacked: 21`,
`attributed: 15` — beside the eighteen predicates and three symbols and the fifteen imports those
files declare.

## Acceptance

- Every existing fixture parses and checks under `check`, `assumptions/` included;
  `The_embedded_rat_rewrites(x, y)` is the one lemma K5 restated at one sort, so no cross-sort
  `eq_subst` remains.
- `assumptions/main.ledger` certifies: its eighteen predicates and three symbols stay unbacked — ten
  predicates in `riemann.ledger`, three symbols and three predicates in `lean/Statements.ledger`, five
  predicates in `lean/Main.ledger` — and `certify` emits an axiom for each; the ten imports of
  `riemann.ledger` and the five of `lean/Main.ledger` are a Lean axiom each as well, the audit prints
  `unbacked: 21` and `attributed: 15`, and `#print axioms` on a lemma that reaches one lists it.
- Every fixture under `std/` and `tests/notes/` certifies, the restated lemma included; a copy with
  one step's formula changed fails `certify`.
- For each emitter, a fixture that is accepted and a mutation of that fixture that is refused.
- The statement translation has one test per constructor, a test that it commutes with `substitute`
  and `rename`, and a mutation test that swaps two constructors and is caught.
- `crates/certify` cannot name `kernel::rules`: `pub(crate)` is the pin, and the compile failure is
  the test.
- A `from:` under a system other than `lean`, or naming a module the given root has not built,
  is refused by `certify`; an emit-only run writes the `abbrev` without resolving the artefact,
  and a definition of the wrong arity or sort fails Lean's elaboration under the declaration's
  line. The pin package carries the test definitions the backed and ill-typed cases name, so the
  test needs no other tree.
- `ledger check` on every fixture the tree accepts still exits `0`; `ledger check --audit` still
  prints the primitives and premises it prints today.
- Two `--emit-lean` runs write identical bytes, and the emitted tree is emitted in path order.
- A missing or mismatched toolchain exits `2` with the pin it wanted, and the release gate runs the
  certify test rather than skipping it.
- `#print axioms` on every emitted theorem names no axiom the gate rejects, and the list is part of
  the run's output, not a log a reader has to find.

## Risks

- A Lean and Mathlib dependency makes `certify` slow, and its first run network-bound. Mitigation:
  `certify` is a separate verb and an ignored test, provisioning happens once, and `check` stays
  offline and fast.
- The translation is small and covers every constructor, and a mistake is unsound. Mitigation: one
  test per constructor, a substitution test, a mutation test, and no environment or Lean tactic inside the
  translation.
- Emission can drift from the surface as the grammar grows. Mitigation: the grammar is frozen but for
  `from:` and the `Any` inherited from `next/translate`; a new constructor is a new translation case
  and a new test in the same change.
- The two backends can disagree, and a reader can take one for the other. Mitigation: `certify
  --audit` prints the backend per lemma, and the release gate requires `certify`.
- `from:` ties a predicate to a definition in a tree outside this repository. Mitigation: the tree
  path is an argument (`--lean-root`), the toolchain and Mathlib pins are the three files under
  `crates/certify/lean/`, and a missing definition is a refusal rather than a warning. What no check
  can settle is whether the named definition is the meaning the author intended; that stays theirs,
  as `shape.md` §10 says of an import.

## Toolchain, CI and refusals

- Three pin files, not one, under `crates/certify/lean/`, beside the `Test/Defs.lean` fixture:
  `lean-toolchain` names Lean v4.35.0,
  `lakefile.toml` requires Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, and
  `lake-manifest.json` holds that requirement resolved, with the dependencies it brings — the commit
  `docs/resume/lean-translation.md` measured. A toolchain file alone does not pin Mathlib, a Mathlib
  revision alone does not pin the elaborator, and the two build nothing without the lakefile that
  names the package and its dependency.
- Provisioning is one networked `lake exe cache get`, then `lake build` in `crates/certify/lean/`,
  which writes a `.lake` beside the lakefile; the artifacts are 5 GB, so K1 adds
  `crates/certify/lean/.lake` to `.gitignore`, because jj snapshots every path the ignore rules do
  not cover. The release gate keeps `~/.elan` and that `.lake` between runs, and `certify` refuses
  to run without them rather than downloading mid-run. `--emit-lean` alone calls nothing, so it
  needs neither.
- The tree has no CI, so the release gate is a second command, which K5 adds to `AGENTS.md` beside
  the per-commit list. `crates/cli/tests/certify.rs` is `#[ignore]`d, which keeps `cargo nextest run`
  offline, and the release gate runs
  `LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`. The pin
  directory is `crates/certify/lean` unless `LEDGER_LEAN` names another; `certify` reads the three
  pin files and the `.lake` beside them there, so a missing directory or a missing
  `lake-manifest.json` is exit `2` with the pin it wanted. A run that does not happen is not a
  green, which is why the audit's `backend:` field, and not the test's absence, is what a reader
  reads.
- `--core` is `certify --core` and prints the elaborated terms; it is version two, and version one
  refuses the flag rather than printing Lean text and calling it core.
- `certify --audit` gains one field per lemma, `backend:` followed by the backends that accepted it in
  the order `check, certify`, so `backend: check, certify` is the release state and `backend: check`
  alone is an unreleased lemma; `check --audit` never runs Lean and keeps today's line. The field sits
  after the primitives and before `given`, and `primitives --certify` prints the pin files, the
  translation's version, and each unbacked, backed and attributed name with a count.
- A refusal names the `.ledger` file, the step number and the surface rule; the Lean message is
  appended as a reason, never as the message, because its position is the emitted one.
- `gen --lean` writes no `from:`: it reads a Lean tree's `theorem` and `lemma` names and writes a
  `predicate` and an `_attributed` import for each, so the only name it holds is a theorem's, and a
  theorem cannot back a predicate. `next/translate` changes the signature it writes and the
  declarations it skips, and adds no clause. A `from:` is authored, and `gen` is not an emitter of
  Lean.

## Not in this plan

- A native CIC kernel, or any second implementation of Lean's kernel.
- Exposing dependent types, universes, or Lean tactics in the surface.
- Proving Mathlib, or replacing `assumptions/` with proofs. The plan makes the *statements* Lean
  declarations and the *proofs* attributable; it does not make the attributed proofs derived, and a
  backed predicate is a stand-in for a definition rather than a proof of it.
- A fidelity check for a `from:` definition. The name is chosen by the author, so the abbreviation is
  exact and the meaning is still theirs; no check inside the tree can settle it.
- The second ceiling `docs/analysis/mathlib.md` names, which is the arithmetic a ledger proof cannot
  reach: `certify` narrows it and does not close it. `ring`, the primitive
  `docs/inventory/division.md` landed, already decides a polynomial identity and a polynomial
  constraint over `Int`, so `x * y = y * x` is a ledger theorem and not part of the ceiling; what no
  recipe decides is integrality across two variables, a quotient, a term a product does not
  normalize to, and a disjunction of equalities, such as `x * x = y * y` giving
  `x = y || x = 0 - y`. `certify` also proves a step the one-variable oracle declines, `x + y = y + x`
  by `omega` where `check` refuses the step that cites `arith`.
  The first ceiling, the statements only Lean can form, stays out, and so does `docs/plan/alpoge.md`'s
  P5, the analysis, and P6, the proofs that follow it.

## Honesty

`certify` moves trust from `kernel::rules` — `ast::Rule::ALL`, one function per inferential rule and
two block dispatchers — to Lean's kernel, its elaborator (the type in both versions), Mathlib's
definitions, Lean's three axioms and the prelude's `Any`, and it adds trusted code `check` did not
have: the statement translation and its emitter, which writes that prelude, the runner that
reads Lean's answer, and the tree a `from:` resolves against, whose oleans come first.
It does not move trust out of the tree: a file whose `predicate`s are unbacked still rests on
the author's claim about their meaning, and a file that imports a theorem still rests on the theorem.
`primitives --certify` prints the unbacked, backed and attributed names with a count each, and
`certify --audit` prints the `given` premises, so a tree of twenty-one unbacked names and fifteen
attributed statements cannot read as thirty-six proved theorems.
