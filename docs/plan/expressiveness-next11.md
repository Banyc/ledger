# What is left of first-order expressiveness, after value parameters and telescopes

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a value parameter on a `data` sort (`data Box(x :
Int) = box`), and a constructor field's sort at a local index variable (the telescope
`tcons(x : Vec(A, k), Tele(A, k)) at n = Nat_succ(k)`). Probing the tip binary for this plan found
the three remaining refusals of the `data` declaration, each measured:

- **a field's sort at a computed index expression** — with `Vec` over `Nat`,
  `tcons(x : Vec(A, Nat_succ(k)), Tele(A, k)) at n = Nat_succ(k)` refuses with `tcons's field writes
  x : Vec(A, Nat_succ(k)) and its term `Nat_succ(k)` is no local index variable or declaration
  parameter of Vec's component 0` (the recorded R2 reduction: a telescope field takes only a bare
  local variable, not an expression over it);
- **a recursive container field of an indexed family** — `data Tree(A, n : Nat) = leaf at n =
  Nat_zero | node(Seq(Tree(A, k)), A) at n = Nat_succ(k)` refuses with `node's constraint `n =
  Nat_succ(k)` mentions k, which no field's index binds, so it does not determine the constructor's
  result index`: a container field `Seq (Tree(A, k))` does not bind the index variable `k`, so an
  indexed rose tree cannot state its children's index;
- **mutual indexed families** — `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Odd(A, k)) at
  n = Nat_succ(k)` and `data Odd(A, n : Nat) = osucc(Even(A, k)) at n = Nat_succ(k)` refuse with the
  same message (`osucc's constraint `n = Nat_succ(k)` mentions k, which no field's index binds`):
  the mutual block's peer field does not bind the index variable.

Two neighbours check and are **not** gaps: a constructor constraint at a computed index
(`at n = Nat_succ(Nat_succ(k))`) and a `decreasing Size(t)` measure over an indexed family
(`Size(v : Vec(A, n))`).

## 1. A field's sort at an index expression

Let a constructor field's sort apply a family at an **index expression** over local variables (the
constructor's index variables, the declaration's parameters, value parameters): the telescope
`tcons(x : Vec(A, Nat_succ(k)), Tele(A, k)) at n = Nat_succ(k)` and the `Int` form `Vec(A, k + 1)`
and a composition `Vec(A, Nat_succ(Nat_succ(k)))`. The expression is sorted at the family's index
sort, every variable in it is a bound local (unbound/wrong-sort refused with pinned messages), the
dependent field instantiates at that index in each clause (a `Vec(A, Nat_succ(k))` field at the
clause `n = Nat_succ(k)`), `data_inj`/`data_disjoint`/fibre `data_induction` quantify it at the
computed index, and the emitted Lean writes the field at the computed index
(`tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)`) and builds under
the pin. Refusals pinned: an expression naming an unbound variable, one of the wrong sort, and a
field sort whose index expression is not a term at the index sort.

## 2. A container field of an indexed family

A recursive field under a declared container (`Seq`, or a declared container) at an index term:
`data Tree(A, n : Nat) = leaf at n = Nat_zero | node(Seq(Tree(A, k)), A) at n = Nat_succ(k)` — the
container field's index `k` is bound by the field (every element of the container is a `Tree(A, k)`),
so the constraint `n = Nat_succ(k)` determines the result index; the elimination descends the
container (K3's nested-container induction) with the index motive (the O2 fibre induction), the
emitted Lean is the nested `inductive Tree (A : Type) : Nat → Type` with its recursor and builds
under the pin. A structural definition over the tree (e.g. a node count folding the children)
checks. Refusals pinned: a container field at an index the constraint does not bind, and a container
field whose element family is at the wrong index sort.

## 3. Mutual indexed families

A mutual block of indexed families (`data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Odd(A,
k)) at n = Nat_succ(k)` / `data Odd(A, n : Nat) = osucc(Even(A, k)) at n = Nat_succ(k)`): a peer
field `Odd(A, k)` binds the index variable `k`, each constructor's constraint determines its own
result index, the joint induction principle carries both sorts' index motives, and the emitted Lean
is the mutual indexed `inductive Even (A : Type) : Nat → Type / Odd (A : Type) : Nat → Type` with
the joint recursor, building under the pin; a structural mutual definition over the pair checks.
Refusals pinned: a peer field at an index the constraint leaves unresolved, and a mutual block mixing
indexed and unindexed families at an index without a constraint.

## 4. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field, a
propositional index equality between sorts, coinduction, a decision beyond the five primitives, and
the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a function
sort, quantification over a function or a relation. Their fixtures stay and none becomes writable.

## 5. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**S1** computed field index expressions → **S2** a container field of an indexed family → **S3**
mutual indexed families → **S4** the boundary → **S5** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(an index expression is a term at the index sort; a container field is recognised structurally), and
the effect measured. If an item resists, land the smaller sound form (one constructor application
over a local variable before a general expression; `Seq` before a declared container; the mutual
block's index at `Nat_succ(k)` only) and record the exact statement, the obstruction and the
measurement in this file.
