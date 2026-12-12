# Closing the datatype proof: three complete solutions

The blocker, measured three times over: the six datatype laws cannot be stated once, because a lemma's
parameters are only a value or a predicate (`crates/ast/src/decl.rs:316-319`) and a constructor is a
function term, and because a citation can only instantiate a predicate of arity 0 or 1
(`crates/kernel/src/subst.rs:862-912`, the refusal at `:909`). So `_cases`, `_induction`, `_mem` and
`_disjoint` stay per shape, and the per-shape text in `data_script*.ledger` cannot be replaced by
citations.

Three ways out. Each is complete on its own; the first is the one the goal as written needs.

## Solution A — instantiation at arity k, with ordered holes

**The change.** A citation to a `P/n` parameter passes the formula *and* names its holes:
`Data_cases(C1 = some l in Code: some x in Z: some r in Code: t = Tree_node(l, x, r), t = t, l = l, x = x, r = r)`.
The assignments after the formula are the holes, in the order the parameter applies them.

**The kernel.** `predicate_hole` (`subst.rs:862`) becomes `predicate_holes(written, arity, body, bound, defined, holes)`:

- `free = free_vars(body)`, `variables = free \ defined` — a defined name is a term, not a variable
  (already true since `566ec0e7`).
- `holes` must have exactly `arity` entries, be distinct, and each be in `variables`; every other
  member of `variables` must be in `bound`, which is today's `fixed` set.
- arity 0 and arity 1 keep their current behaviour exactly, including the "the single variable it has"
  convenience when no assignment is written, so every existing citation and message is unchanged.
- The substitution itself already generalises: `replace_atom` with a capture-avoiding `fresh` rename
  per hole, which is what arity 1 does today.

**Why it adds no trust.** It is instantiation of a schematic parameter — the same operation arity 1
performs, repeated — so every instance is a first-order formula, the kernel still checks every step,
`Rule::ALL` stays 65, `primitives` stays 5, and no axiom appears. The one thing that changes is how
many holes a citation may name.

**Acceptance.** `P/2`, `P/3`, `P/4` instantiated at a constructor's graph certify; the four refusal
cases are pinned with messages (wrong count, repeated hole, a hole that is not free, an unbound free
variable left over); arity 0/1 tests and messages unchanged; `std/main.ledger` counts unchanged.

**Then the interface, which this unblocks.** With `C0/1` and `C1/4` passable, the six laws are stated
once over `Code`, the constructor graphs and `Rank`:

```
lemma Data_cases(Code, C0/1, C1/4, t):
  given 1: t in Code
  given 2: all t in Code: C0(t) || (some l in Code: some x in Z: some r in Code: C1(l, x, r, t))
  prove: C0(t) || (some l in Code: some x in Z: some r in Code: C1(l, x, r, t))
```

and the bridge the generator emits per declaration is `def Node_graph(l, x, r, t) = t = Tree_node(l, x, r)`
plus the two givens, which are the *same text for every shape* once the encoding is one — so they move
into the interface too. Per declaration the emission is then: the definitions, the graph definitions,
and six citations.

**Cost.** Kernel and tests ~200 lines plus the parser/printer for the extended citation; then the
interface file and the bridge generator. This is the smallest of the three and the only one that
reaches "no lemma text in `data*.rs`" without a prover.

**Risk.** The refusal surface grows by four cases; each is a test. Nothing about the statements
changes, so the hazard the design always had — a weak *statement* — is untouched and still guarded by
the byte-identity tests.

## Solution B — a proof generator, no language change

**The change.** The generator composes the per-shape proofs instead of splicing them. The ~70
declarations that name a constructor and the bridge are emitted from four step schemas, each a function
from the declaration to steps:

1. **membership** — `c in X` by the code set's comprehension (`comprehend_in` with the tag, the arity
   and the fields read off the declaration);
2. **record read** — `nth(record, i) = value` for each field the constructor writes, by the label
   `Label(t, q, lv, g, y)` and its `nth` indices;
3. **kid decomposition** — for each recursive field at slot `s`, the union intro/elim at
   `4q + s`, with the empty set for the slots the constructor does not fill
   (`Shift({u in Seq Int: false}, 5)`);
4. **tag and arity** — the `Arity` row for the constructor and the level `4*lv` it writes.

The six law *bodies* stay in one checked `std/` file per shape only where the statement is per shape;
with schema 3 in place the four constructor-naming laws are also composable, so this route can reach
the same end state as A without touching the kernel.

**Why it is safe.** The generator stays untrusted for proofs — a wrongly composed derivation is a
refusal, never an acceptance — and authoritative for statements, which are still diffed against
`tests/data/{tree,list,nat}.ledger`.

**Acceptance.** `rg 'lemma |prove:|given ' crates/kernel/src/data*.rs` is empty; two declarations
differing only in their names and payload set emit text differing only there; a fourth datatype
certifies with no edit; the six statements stay byte-identical.

**Cost.** The largest of the three: each schema is a small prover over a step language, and every
declaration it composes has to reproduce a proof the script already proves by hand. Expect it to be
several times the work of A.

## Solution C — narrow: one encoding and arity 3, laws stay per shape

**The change.** Two pieces, both already measured:

1. **Finish D1.** Re-encode `List` and `Nat` into the four-field heap (`Shift`/`Unshift` taking a slot,
   `Kids = {4q+1..3}`, root at address 1 at level 1), delete `data_script_unary.ledger` (2,874 lines)
   and `data_script_nullary.ledger` (2,459), and drop the `Variant` dispatch. This re-proves 5,564
   fixture lines against the binary shape's arity-free 165 declarations.
2. **Admit arity 3.** The tenth conjunct becomes `q = 4p+1 || q = 4p+2 || q = 4p+3`, the width guard
   goes, and the 70 constructor-naming declarations are re-proved over the slot family `s in {4,5,6}`
   (528 steps). `data Tern(A) = z | t(Tern(A), A, Tern(A), Tern(A))` then certifies from a one-line
   declaration.

**What it does not deliver.** The six law bodies stay per shape, as text, because the language cannot
state them once. That is recorded, with the three measurements, rather than papered over.

**Acceptance.** `rg 'Variant::' crates/kernel/src/data.rs` is empty; `Tern` certifies and the width
guard is gone; `std/data/{tree,list,nat}.ledger` 0 refused with counts reconciled; the six statements
byte-identical; the goal's "no lemma text in `data*.rs`" recorded as refused by the language, with
`subst.rs:909` and `decl.rs:316` named.

## Which to take

- **The goal as written** needs **A** (then the interface, then the arity-3 half of C). A is the
  smallest change that makes the six laws statable, and it is a capability, not trust.
- **If the kernel is not to be touched**, **B** reaches the same end state at several times the cost.
- **If the goal is to be narrowed**, **C** is complete in itself and delivers the encoding and arity-3
  criteria; only "no lemma text" is left open, with its obstruction measured.

Ordering that keeps every landing green: A's kernel change and its tests (nothing in `std/` moves),
then the interface for one law re-pointing `Nat`, then the rest of the interface, then C's two pieces
in either order, then the deletion of the scripts.
