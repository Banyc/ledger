# What is left of first-order expressiveness, after computed field indices and mutual indexing

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a field's sort at a computed index expression
(`Vec(A, Nat_succ(k))`), a recursive container field of an indexed family (`node(Seq(Tree(A, k)))`),
and mutual indexed families (`Even(A, n : Nat)` / `Odd(A, n : Nat)`). Probing the tip binary for
this plan found what the two generalisations still leave out, each measured:

- **a container field at a computed index** — with `Nat` and `Tree` over it,
  `node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)` refuses with `node's field writes Seq
  Tree(A, Nat_succ(k)) and k is neither a local index variable of the constructor nor a declaration
  parameter, so Tree's term component 0 is out of scope`: the container field's index may be a bare
  local variable (`Tree(A, k)` now checks) but not an expression over one;
- **a peer field under a container in a mutual indexed block** — `data Even(A, n : Nat) = ezero at
  n = Nat_zero | esucc(Seq(Odd(A, k))) at n = Nat_succ(k)` with `Odd` over `Even(A, k)` refuses
  (`Odd: osucc's field writes Even(A, k) and Even is refused, so Odd is not one sort either`,
  because `esucc`'s container-wrapped peer does not bind `k`).

Checking and emitting today: a declared container over an indexed occurrence (`Bag(Tree(A, k))`),
nested containers (`Seq(Seq(Tree(A, k)))`), and a mutual indexed block over `Int` (`EvenI`/`OddI`
at `n = k + 1`).

## 1. A container field at a computed index

Let a recursive container field carry the family at an index expression over local variables:
`node(Seq(Tree(A, Nat_succ(k))), A) at n = Nat_succ(k)` and the `Int` form `Seq(TreeI(A, k + 1))`
— the container field binds the instance at the computed index (every element is a
`Tree(A, Nat_succ(k))`), so the constraint determines the result index, the elimination descends the
container with the index motive at the computed index, the emitted Lean is the nested indexed
`inductive Tree (A : Type) : Nat → Type` with the container helper at the computed index, and it
builds. A structural definition folding the children at the computed index checks. Refusals pinned:
an unbound variable in the container's index expression, an expression of the wrong index sort, and
a container field whose index expression is not a term at the index sort.

Fixture `tests/data/container_computed.ledger` (`Nat`, `Tree`, its laws, fibre induction, a folding
definition, and the `Int` counterpart), pinned in the CLI and certify tests with a Lean build.

## 2. A peer field under a container in a mutual indexed block

Let a mutual indexed block's constructor carry the sibling sort under a container at a local index
variable: `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Seq(Odd(A, k))) at n = Nat_succ(k)`
and `data Odd(A, n : Nat) = osucc(Seq(Even(A, k))) at n = Nat_succ(k)` — the container-wrapped peer
field binds `k`, each constructor's constraint determines its own result index, the joint induction
carries both index motives with the container hypothesis at the peer field, and the emitted Lean is
the mutual indexed `inductive Even (A : Type) : Nat → Type` / `Odd (A : Type) : Nat → Type` with the
container helpers over each sibling and the joint recursor, building under the pin; a structural
mutual definition folding the peer container checks. Refusals pinned: a container-wrapped peer field
at an index the constraint leaves unresolved, and a container-wrapped peer at the wrong index sort.

Fixture `tests/data/mutual_indexed_container.ledger`, pinned in the CLI and certify tests with a
Lean build.

## 3. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field, a
propositional index equality between sorts, coinduction, a decision beyond the five primitives, and
the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a function
sort, quantification over a function or a relation. Their fixtures stay and none becomes writable.

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**T1** a container field at a computed index → **T2** a peer field under a container in a mutual
indexed block → **T3** the boundary → **T4** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(an index expression is a term at the index sort; a container field and a mutual block are recognised
structurally), and the effect measured. If an item resists, land the smaller sound form (one
constructor application over a local variable before arithmetic/composition; the peer container at
one `Seq` step before nested containers) and record the exact statement, the obstruction and the
measurement in this file.
