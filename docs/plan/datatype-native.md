# A datatype is a declaration, not an encoding

The code-set encoding is the wrong foundation. This is the plan that replaces it, and it is built:
N1–N7 landed, `docs/plan/datatype.md` is the record of what the encoding was, and `docs/shape.md` §2.4
is the design that shipped. The measurements in §1 and §7 are from before the build.

## 1. Why the encoding is withdrawn

`data Tree(A) = leaf | node(Tree(A), A, Tree(A))` today expands into a *set of `Seq Int` records*:
`Label`, `Domain`, `Kids`, `Shift`, `Unshift`, `Arity`, `Level`, `X_rank`, plus `Ok` — eleven `def`s
and ~270 declarations of proof per datatype, carried as text in `crates/kernel/src/data_script*.ledger`
and spliced in by `crates/kernel/src/data.rs`.

Everything expensive follows from that choice. Constructor injectivity has to be *proved* from the
address arithmetic; disjointness from the tag rows; induction from a rank relation built on
`Card(Domain)`; and because the address arithmetic is per-arity, each arity needs its own proof block
(`# @@ two kids`, `# @@ one kid, with a payload`, `# @@ one kid, no payload`), which is why the last
attempt at a one-kid shape ran into slot and cardinality arguments that the two-kid shape never needed.

Measured cost, at the point this plan starts: `Tree` 259 declarations, one-kid shapes at 204 with three
refusals still open, 5,333 lines of script deleted and not yet replaced, and no path to arity ≥ 3.

None of that work is about the datatype. It is about the encoding of the datatype.

## 2. What replaces it

`data X(p…) = c₀ | c₁(fields…)` declares:

- a **sort** `X(p…)`;
- **constructors** as terms: `X_c₀`, `X_c₁(_, …, _)`, each field typed by an existing sort (a parameter,
  `Z`, a sequence, a set, or another `X`);
- **the initiality schema**: `X_induction(P/1)` —
  `given P(c₀)`, `given all f…: P(recursive fields) ⇒ P(c₁(f…))`, `prove all u in X: P(u)`;
- and, as a definitional consequence, constructor **injectivity** and **disjointness**.

Each parameter is bound by the declaration as **the set its elements belong to**: an opaque set
constant, as `Nonneg` in `std/int/induction.ledger` is one. So `Tree(A)` is a set term, `A` is a set,
`P/1` may mention either, and the principle states at a family as it does at a sort.

So the laws stop being theorems about a coding. `X_inj` and `X_disjoint` hold by construction;
`X_cases` is one application of the schema at `P(u) = (u = c₀ || some f…: u = c₁(f…))`;
`X_induction` is the schema itself. A declaration needs no proof text, no per-arity block, and no
gate that depends on how many recursive fields it has. The emitter writes all four as Lean theorems
over Lean's own `inductive`: `X_c_injective`, `X_c_d_apart`, `X_cases` and `X_principle`.

## 3. Why this is first-order, and what it costs in trust

`X_induction` is a **schema over a formula**, exactly like `Induction(P/1)` in
`std/int/induction.ledger` and `seq_induction` (retired; `data_induction` is the same schema) in the
rule set. Instantiating it at a formula with
ordered holes is what the arity-*k* citation work already delivers
(`docs/plan/datatype-solutions.md` §Solution A). Nothing quantifies over a function or a relation, and
no parameter is a function, so the object logic stays first-order.

The one new trusted item is the statement *a declared inductive sort is its initial algebra*. It is
smaller than what it replaces in two ways. It is one schema, not 270 proved lemmas. And it is checked
outside this kernel as well: the emitter writes Lean's own `inductive`, so Lean's kernel constructs
and checks the recursor — the same two-checker discipline the arithmetic already uses.

No axiom is added. `primitives` stays 5. `source: lean:` stays 0.

## 4. Stages

**N1 — the declaration.** `data X(p…) = c₀ | c₁(fields…)` in ast, parser and printer; constructor terms
`X_c₀`, `X_c₁(…)`; a round-trip test over `Tree`, `List`, `Nat` and a ternary shape. A recursive field
that is not the declared sort is refused at the declaration.

**N2 — the kernel.** Constructor equalities decide structurally (`X_c₁(a, b) = X_c₁(a′, b′)` gives
`a = a′ && b = b′` by construction, not by a lemma); a constructor application is never equal to a
different constructor; and the induction schema is admitted with its soundness argument written in
`docs/shape.md`. `ledger rules` records the count; no axiom.

**N3 — the emission.** Lean's `inductive X` with its constructors, the four laws as one-step proofs
(`X_c_injective` from `injEq`, `X_c_d_apart` from `cases h`, `X_cases` from `cases u`, `X_principle`
from the recursor), each guard proven load-bearing by deleting it and watching Lean fail. The audit
prints `backend: check`.

**N4 — deletion.** `data_script.ledger`, `data_script_unary.ledger`, `data_script_nullary.ledger`,
`Ok`/`Label`/`Domain`/`Kids`/`Shift`/`Unshift`/`Arity`/`Level`/`X_rank`, `Ok_slot_arity`, and the
base-four lemmas added to `std/int/binary.ledger` for the encoding all go. So does the
`# @@`-blocked script and its sectioning in `data.rs`.

**N5 — the library.** `std/data/{tree,list,nat}.ledger` are a `data` line, their `use` lines, and one
law each that a proof reads — the case split at `Tree(A)`, at `List(A)` and at `Nat`, each read off
the sort's principle. `tests/data/*` and `tests/refusals/*` follow; every pin is reconciled with the
binary.

**N6 — the refusals.** Non-self recursion (a field applied to other arguments), mutual and indexed
declarations are refused at the declaration with messages. Arity is unrestricted: the width guard
existed only because the address arithmetic carried two children, and there is no address arithmetic.

**N7 — the record.** `docs/plan/datatype.md`, `datatype-proof.md` and `datatype-solutions.md` become
records of the withdrawn encoding and of what replaced it, with the measurements that justified the
withdrawal. `docs/shape.md` documents the declaration, the schema and the one new trusted item.

## 5. Acceptance

- `data Tree(A) = leaf | node(Tree(A), A, Tree(A))`, `data List(A) = nil | cons(A, List(A))`,
  `data Nat = zero | succ(Nat)` and a three-field shape each check and certify from a one-line
  declaration plus `use` lines, with no hand-written definition or proof and no per-shape branch. The
  `List` line is literal: `nil` and `cons` are keywords to every other production, the constructor
  position is the one place they are names, and `crates/cli/tests/data.rs` and
  `crates/certify/tests/data.rs` pin its check (`1 checked, 0 refused`) and its Lean module.
- `rg 'lemma |prove:\s*$' crates/kernel/src/data*.rs` finds nothing; the three scripts are gone.
- `ledger check std/main.ledger` 0 refused, `report` 0 attributed, `audit` `backend: check` and no
  `unbacked` line, `primitives` 5, no `axiom`, no `source: lean:`.
- The release gate is green, including `the_release_gate_certifies_std_main` and one test per declared
  datatype.
- Every count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equals the binary's output.

## 6. What is kept from the withdrawn plan

`docs/plan/datatype-solutions.md`'s arity-*k* instantiation stays: the induction schema is instantiated
at a formula with several holes, and that capability is already landed and tested. The interface and
the bridge (`std/data/principle.ledger`, the emitted graphs) are superseded by the schema and are
deleted with the encoding — they existed to state the six laws once over an encoding that no longer
exists.

## 7. Risk

- **The sort's initiality.** If the schema cannot be justified without an axiom, stop: that is a
  decision for the user, not a workaround.
- **Emission.** Lean's `inductive` must accept every admitted shape. A shape Lean refuses is a shape
  the language must refuse, with its message — not a shape the emitter special-cases.
- **Migration.** The library's `std/data` files and their fixtures change together; the tree is never
  left red, so the deletion and the re-pointing land in one green commit.
