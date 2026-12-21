# What is left of first-order expressiveness, after multi-index and indexed relations

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a tuple of value indices (with the equality family
`Id(A, x, y) = refl at x = y`), a relation at an indexed sort (`All(n, v)`), and an index sort
applied to the family's parameters (`Vec(A, n : Bag A)`). Probing the tip binary for this plan found
two refusals that are the remaining shape limits of the `data` declaration:

- **a value parameter is refused as a family whose index every constructor must determine** —
  `data Box(x : Int) = box` refuses with `box writes no at x = … constraint, so its result index is
  undetermined`: a `data` parameter is either a sort (`A`) or an index every constructor constrains,
  so a sort over an **arbitrary value** — `Box(k)` at any `k`, with its constructors available at
  every value — is unwritable. (Every constructor must either write the same index or constrain it
  from its fields; a parameter that no constructor constrains is rejected.)
- **a field's sort cannot take an index term** — with `data Vec(A, n : Nat) = vnil at n = Nat_zero |
  vcons(A, Vec(A, k)) at n = Nat_succ(k)`, the telescope `data Tele(A, n : Nat) = tnil at n =
  Nat_zero | tcons(x : Vec(A, k), Tele(A, k)) at n = Nat_succ(k)` refuses with `tcons's field writes
  x : Vec(A, k) and Vec takes 1 parameter(s), which this field supplies 2`: a field's sort applies
  its family only at sort arguments, never at an index term, so a constructor cannot hold a
  dependent value `Vec(A, k)` at its own recursive index `k`.

`Set (Vec(A, 0))` checks (a set of a family at a fixed index is a sort).

## 1. A value parameter on a `data` sort

Add a **value parameter** to a `data` declaration: a term at `Int` or a declared sort (`data Box(x :
Int) = box`, `data Tag(A, x : Int) = tag`), written at the sort (`Box(3)`, `Box(k)`,
`Tag(A, k)`) and not constrained by any constructor — every constructor is available at every value
of the parameter, so `box : Box(k)` for any `k`, and `Box(3)` and `Box(4)` are different sorts (no
`data_disjoint` between parameters; the parameter is a binder of the sort, not an index the
recursor generalizes). Requirements:

- the sort at any value term of the parameter sort is a sort; a constructor term has sort
  `Box(x)` for the parameter value the context fixes, and a constructor is not refused for "writing
  no constraint";
- `data_inj` on a constructor's fields, `data_induction` at a fixed parameter (its motive over the
  values of the sort at that parameter; the emitted Lean recursor is parametric in the value binder),
  and the emitted Lean is Lean's parameterised `inductive Box (x : Int) : Type | box : Box x` (or
  the equivalent that builds under the pin);
- a parameter value determines the sort: a term at `Box(3)` does not check at `Box(4)` (a pinned
  refusal), and a definition over `Box(x)` recursing on `box` checks;
- a declaration mixing parameters and indices (`data Vec2(A, x : Int, n : Nat) = … at n = …`)
  works: the parameter is fixed, the index is constrained by each constructor.

Fixture: `tests/data/value_parameter.ledger` (`Box`, `Tag`, a parameter-plus-index family, their
laws and a definition), pinned in the CLI and certify tests with a Lean build.

## 2. A field's sort at an index term (the telescope)

Let a constructor field's sort apply a family at an index **term** built from the constructor's
earlier index variables: with `Vec` over `Nat`, `data Tele(A, n : Nat) = tnil at n = Nat_zero |
tcons(x : Vec(A, k), Tele(A, k)) at n = Nat_succ(k)` — the field `x` has sort `Vec(A, k)` at the
recursive index variable `k`, and `Tele(A, Nat_succ(k))`'s constructor carries a `Vec` at `k`.
Requirements:

- a sort argument in a field's sort may be a local variable (the declaration's sort parameter, a
  constructor's earlier index variable, or a value parameter from item 1), with the variable bound
  by the constructor's index tuple or parameter list; an unbound or wrongly sorted argument is
  refused with a pinned message;
- the recursive field still descends the constrained index (`Tele(A, k)` at `n = Nat_succ(k)`), the
  field's dependent sort instantiates in each clause (a field of the constructor at `n =
  Nat_succ(k)` is a value of sort `Vec(A, k)`), `data_inj`/`data_disjoint` and fibre
  `data_induction` quantify the dependent field, and the emitted Lean is a constructor with an
  implicit index argument (`tcons : {k : Nat} → Vec A k → Tele A (succ k)`) that builds under the pin;
- a definition recursing on the telescope checks.

Fixture: `tests/data/telescope.ledger`, pinned in the CLI and certify tests with a Lean build.

## 3. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field,
coinduction, a propositional index equality between sorts, a decision beyond the five primitives,
and the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a
function sort, quantification over a function or a relation. Their fixtures stay and none becomes
writable.

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**R1** the value parameter → **R2** the telescope field sort → **R3** the boundary → **R4** the
record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a parameter is a value binder recognised structurally), and the effect measured. If an item
resists, land the smaller sound form (the value parameter on a parameterless sort before mixing it
with an index; the telescope field at one index variable before a computed argument) and record the
exact statement, the obstruction and the measurement in this file.
