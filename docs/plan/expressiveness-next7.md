# What is left of first-order expressiveness, after match, carriers and mutual measures

The rule list is **38** and stays there (36 core rules plus `comprehend_in`/`comprehend_out`, the base
of the definition form). The last plan closed the `match` term, plural carriers and mutual recursion
with a measure. Probing the tip binary for this plan found that the remaining refusals of the
language are the **indexed inductive family** in every shape, and the boundary that is first-order
itself:

- `data Vec(A, n : Int) = vnil | vcons(A, Vec(A, n))` is a parse error (`a declaration was
  expected`): a `data` declaration takes sort parameters only, no value index;
- `data Pair(A, B) = stop | step(Pair(B, A), A, B)` (the pinned `tests/refusals/data_indexed_family.ledger`)
  is refused because `step`'s recursive field writes the parameters in another order — the message
  says the parameter varies, which is an index, not a parameter;
- a `Set` field of the recursive sort stays refused (a set has no induction to descend through), the
  same reason a non-container nested field is refused.

Two things are **not** gaps and need no work: a predicate parameter of any arity (`lemma t(P/2, x, y)`
checks) and several predicate parameters (`lemma t(P/1, Q/1, x)` checks).

## 1. A value-indexed `data` family

Add a `data` declaration indexed by a **term** (an `Int` expression or a declared sort value): the
index is written at the sort — the syntax the probes show missing, e.g.

```
data Vec(A, n : Int) = vnil | vcons(A, Vec(A, n))
```

with each constructor allowed to **constrain** the index (the index equations of the declaration:
`vnil` at `n = 0`, `vcons` at `n = m + 1` or `n - 1` — choose the surface that reads naturally and
record it). A declaration whose constructors write the same index at the same parameters is the
present family; one that varies it is the indexed family the refusal above names. Requirements:

- The sort at its index is a sort: `Vec(A, 3)` is a sort, `vcons(x, xs) : Vec(A, k + 1)` when
  `xs : Vec(A, k)`, an index that does not match a constructor's constraint is a refused term.
- `data_inj`/`data_disjoint` at the index-constrained constructors, and `data_induction(P/…, i)` is
  the **fibre** induction: the motive may mention the index, and the hypothesis at each constructor
  carries that constructor's index constraint (e.g. for `vnil` the index is `0`; for `vcons` the
  index is the tail's plus one). The emitted Lean is an indexed `inductive Vec (A : Type) : Int →
  Type` and its recursor, and it builds under the pin.
- `match` on an indexed value refines the index: in the `vnil` arm `n = 0`, in the `vcons` arm
  `n = k + 1` for the tail's index `k`; a `match` whose arm needs a refinement the constructor does
  not give is refused with a pinned message. Nested `match`, `match` in a statement and a definition
  recursing structurally through a `match` keep working as they do today.
- A structural definition over an indexed sort (`Length` on `Vec`, a `Head` at the positive index)
  checks and its emitted Lean builds.
- Refusals pinned, each with its exact message: an index-constraint that does not determine the
  constructor's result index, a recursive field whose index is not the constructor's constrained
  index, an index sort that is not `Int` or a declared sort (a sort index — an indexed family over
  types — stays out), and a `data` whose index is not written at the sort as the surface requires.

## 2. Index elimination: `match`, induction and `the` at the fibre

The indexed sort's own elimination has three uses that follow from item 1 and must each be stated
and checked on a fixture:

- the **induction principle over the fibre** (`all v : Vec(A, n): P(v)` by `data_induction` with the
  constructor index constraints in the step hypotheses), with the emitted recursor taking the index
  (Lean's `Vec.rec` has the index motive);
- **`match` refinement** in a definition and in a proof statement (the equality of the index with
  the constructor's index is available in the arm), including a `match` on two indexed values whose
  indices are the same variable in both (the dependent pair case);
- a description `the(v, R(...))` at the fibre, and `fold` where the container is an indexed sort
  whose index the step does not need, or a pinned refusal where a fold's step would need the index.

## 3. What stays refused and is the boundary

A `Set` field of the recursive sort (no induction through a set), a nested field through a
non-container application (the K3 refusal), an indexed family over **sorts** (a type index, not a
term index), coinduction, a construction whose index equality is a proposition rather than a term
equation, and the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`,
a function sort, quantification over a function or a relation, a decision procedure beyond the five
primitives. Their fixtures stay (including `tests/refusals/data_indexed_family.ledger`, which the
indexed family converts or keeps as the record says) and none becomes writable.

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, pinned refusals); `ledger rules` stays **38**;
`primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0 unbacked; every count equal
to the binary or labelled historical.

## Order and acceptance

**O1** the value-indexed `data` declaration with its laws and emission → **O2** the fibre
elimination (induction, `match` refinement, description) → **O3** the boundary and refusals →
**O4** the record.

Each item: a fixture that states the form (a `Vec`/`Fin`-shaped family, a definition over it, a lemma
by fibre induction), a pinned refusal for what stays refused, the emitted Lean builds under the pin
(the release gate runs), no statement weakened, no per-name or per-file branch (an index is a term
sort position, recognised structurally), and the effect measured. If an item resists, land the
smaller sound form (the index over `Int` only before a declared sort index; constructor constraints
only at the index itself before a computed index; fibre induction before `match` refinement) and
record the exact statement, the obstruction and the measurement in this file.
