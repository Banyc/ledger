# Plan: first-order structural expressiveness over opaque sorts

`ledger` proves first-order facts over `Int`, `Rat`, `Real`, `Complex` and sets of them. Structural
facts — a group, a ring, a module, a topological space — are Lean's. This plan adds the *carrier*
and the *laws* of a structure to ledger as imported facts, so a ledger proof can state and prove
their first-order consequences, while the 99% path stays byte-identical.

The contract is: **Lean proves the laws of a structure; ledger proves their first-order
consequences and composes them.** It is not a type theory, and it does not make `∀ α`, quotients or
`funext` statable.

## Decisions

- An **opaque sort** is a declaration: `opaque Group : Type from: lean:Algebra.Group`. The carrier
  is the Lean type the token names; ledger never unfolds it. `Any` is the existing anonymous one.
- The declaration introduces two names: the sort `Sort::Opaque(Group)` and the set constant
  `Group`, of sort `Set Group`, as `Rat` names both a sort and the set constant `Rat`. A quantifier
  or a membership reaches the carrier through the constant.
- A `symbol` or `predicate` signature may mention an opaque sort. `mul : Group -> Group -> Group`
  and `Subgroup : Group -> Group` are applications of uninterpreted constants; nothing decides them.
- `all g in Group: F` and `some g in Group: F` are the existing set-bounded quantifier over the set
  constant `Group`. `=` and `in` unify; `<`, `arith`, `rat_arith`, `ring` and `well_ordering` refuse
  an opaque sort, as they refuse `Any`.
- `z_in` widens from `t in Z` to the set constant of the term's own sort: `t in Z`, `t in Rat`,
  `t in Real`, `t in Complex`, `t in Any`, and `t in Group` for a term of an opaque sort. The rule
  keeps its id and the count stays 32; the arm reads the statement's set term as one of the sort
  constants, and `well_sorted` has already unified the term's sort with that constant's element
  sort, so the arm needs no environment. Without the widening no rule concludes `mul(a, b) in
  Group`, and `all_elim` over a carrier would need a membership premise no rule supplies.
- The laws are **`imported` lemmas** or `from:`-backed predicates/operations. No new axiom kind:
  `imported lemma Assoc: prove: all a in Group: ... source: lean:...` is a law, and the audit names
  it. A law proved in ledger would be a structural proof; that is not this plan.
- `check` treats an opaque sort as an atom: no rule id changes, `z_in` widening its
  statement and no rule added, and a file with no `opaque` declaration parses, checks and prints
  exactly as today. `certify` emits the Lean type and the constants a `from:` names.
- An `opaque`, `symbol`, `predicate` or `imported` declaration is trusted by its kind, wherever it
  stands; the audit names every such declaration. The 99% tree never sees one.
- A `structure` declaration, typeclasses and instances are **not** in this plan. They are sugar over
  opaque sorts and can be a later item; the first-order core is the deliverable.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| S1 | `Sort::Opaque(Name)`, `SortName::Opaque(Name)` and the opaque set constant: `well_sorted`, `sort_of`, substitution, printing; `=`/`in`/sets; the widened `z_in`; `<` and the four primitives refuse; `check` fixtures | `crates/ast/src/{decl,term,formula}.rs`, `crates/kernel/src/{sort,env,subst,check,schedule,arith,linear,ring,rational}.rs`, `crates/kernel/src/rules/{arithmetic,sets}.rs`, `crates/certify/src/{translate.rs,emit/structure.rs}`, `crates/generate/src/ledger.rs`, `tests/notes/structural/*.ledger` | kernel |
| S2 | `opaque` declaration and signatures over opaque sorts; `from:` resolution on `opaque`/`symbol`/`predicate`; roundtrip; the trusted-base gate | `crates/ast/src/decl.rs`, `crates/parse/src/{decl,lexeme}.rs`, `crates/parse/tests/roundtrip.rs`, `crates/kernel/src/{check,schedule,lib}.rs`, `crates/kernel/src/primitives/mod.rs`, `crates/certify/src/emit/mod.rs`, `crates/generate/src/lean.rs`, `crates/cli/src/{output,verify,renumber,structure}.rs` | surface |
| S3 | `certify` emits the Lean type and constants; `import` the module; a backed opaque; wrong arity/type fails Lean under the declaration | `crates/certify/src/{translate.rs,emit/structure.rs}`, `crates/certify/tests/structural.rs` | certify |
| S4 | `imported` laws over an opaque sort: the group toy tree (`Group`, `mul`, `one`, `Assoc`, `One_mul`, `Mul_one`, `Inverse_unique`); `--audit` prints opaque and imported | `tests/structure/std/mathlib/structural.ledger`, `crates/cli/tests/{audit,certify}.rs` | library |
| S5 | the design records the sort, the declarations, the refusals and the contract | `docs/shape.md`, `docs/plan/structural.md` | docs |

S1 is the gate: no surface work starts until `Sort::Opaque` and the set-bounded quantifier agree.
S2 and S3 are disjoint after S1. S4 depends on S2 and S3. S5 is the master's.

A variant added to `Sort`, `Term`, `SortName` or `Decl` breaks every exhaustive match on it, so the
stage that adds one owns the arms, or the workspace does not compile at its tip.

- S1 adds the `Sort` variant, the `SortName` variant and the opaque set constant, so S1 owns
  every arm those three force: the kernel's `Term` and `Sort` arms, `sort_of_name` in
  `crates/kernel/src/env.rs` and `sort_name` in `crates/certify/src/translate.rs`, the sort name to
  set constant `set` in `crates/generate/src/ledger.rs`, and the refusal arms in
  `crates/certify/src/{translate.rs,emit/structure.rs}` that S3 replaces.
- S2 adds `Decl::Opaque` and the parser production for an opaque sort in a signature — which
  constructs S1's `SortName::Opaque` — and owns `Decl::Opaque`'s arms in `crates/parse/`,
  `crates/kernel/src/{schedule,primitives/mod}.rs`, `crates/generate/src/lean.rs` and
  `crates/cli/src/{output,verify,renumber,structure}.rs`.
- S4 writes the toy tree at `tests/structure/std/mathlib/structural.ledger`; the path is a fixture
  location, not a trust rule, because trust is the declaration's kind.
- The toy tree is one fixture file whose module is its own stem, and `std/mathlib/mod.ledger` keeps
  declaring nothing: a module that declares anything writes `<module>.lean`, the emit directory
  precedes the pin on `LEAN_PATH`, and on a case-insensitive filesystem a `mathlib` module is the
  `Mathlib` the prelude imports.
- S1 and S3 are serial on those two `crates/certify` files; S2 and S3 stay disjoint.
- Four exhaustive matches on `SortName` exist, and S1 writes all four: `kernel/src/env.rs:36`,
  `ast/src/decl.rs:46`, `generate/src/ledger.rs:468` and `certify/src/translate.rs:399`. The last is
  a file S3 also writes, so a `SortName` variant added in S2 would make S2 and S3 one cluster.

## Acceptance

- The group toy tree checks and certifies: `opaque Group`, `mul`, `one`, `imported Assoc`,
  `One_mul` and `Mul_one`, and a ledger `Inverse_unique(a, b, c)` stated as `mul(a, b) = one &&
  mul(b, c) = one => a = c` over `a`, `b`, `c` in `Group`, proved by `all_elim`, `z_in` and
  `eq_subst` — `mul(a, b) in Group` and `mul(b, c) in Group` are `z_in`'s, not premises. Two laws
  do not reach it: `Assoc` and a one-sided identity leave `mul(one, c) = mul(a, one)` and neither
  side equal to `a`, so the toy tree names the identity on each side.
- `z_in` concludes `t in Group` for a term of an opaque sort and `t in Rat` for a rational; `<` and
  the four primitives still refuse the opaque sort, and no compound membership is assumed.
- `arith`, `rat_arith`, `ring` and `well_ordering` on a `Group` constraint refuse; `<` over `Group`
  refuses; `=`, `in`, `all`, `some`, `comprehend_in/out` and `set_ext` work on it.
- A core tree with no `opaque`/`imported` is byte-identical in `check` and `certify`; the 99% path
  pays nothing.
- `--audit` prints the opaque sort and every imported law; `primitives --certify` counts the
  unbacked, backed and attributed names.
- A `from:` of the wrong type or arity fails Lean under the declaration's line; an opaque
  declaration's kind is the tag the audit names, wherever the declaration stands.

## Not in this plan

- `∀ α : Type`, dependent pairs, universes, typeclasses/instances, quotients, `funext`, `propext`.
  Those need the type theory; they stay Lean's.
- Proving a structural law in ledger. The law is imported; the plan proves its consequences.
- `structure`/`class` sugar; a later item over S2.
- Constructors on a carrier. A datatype is `docs/plan/datatype.md`'s subject: the type is a set of
  codes and its laws are proved, so a carrier stays one unanalysed sort and a `symbol` stays
  unfolded.
- First-class functions or function spaces. A function is a `symbol` of a fixed signature.

## Risks

- `Set::Opaque` and `power_set` need a set of opaque elements; the sort checker must not widen them.
- `eq_subst` on an opaque term; `Formula::rename` and `Fresh` must not invent an opaque name.
- Lean instance resolution for `Group.mul`/`Group.one`; a missing instance is a Lean refusal, not a
  ledger one.
- The `std/mathlib` empty-module and case-insensitive module-name rules already exist; a structural
  module must not reintroduce the `lean`/`mathlib` collision.
- The audit must count opaque/imported, or a toy tree reads as “proved” when its laws are imported.

## Review contract

The plan pass follows `implwork/SKILL.md` §Plan pass: one reviewer at a time, a `SOUND` or `DEFECT`
verdict, fixes appended at the tip. Only a **fundamental** defect blocks: one whose fix changes the
trusted base, the statement or translation language, the kernel or toolchain, a stage boundary, or
whether the acceptance set can be met. Names, paths, counts, citations, prose, fixtures and flags go
to `DEFERRED`; `SOUND` needs no fundamental defect, not an empty `DEFERRED`.
