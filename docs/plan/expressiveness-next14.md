# What is left of first-order expressiveness, after the fresh index variable and `let`

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a constructor's fresh index variable (the `Fin`
form) and the local abbreviation `let`. Probing the tip binary for this plan found two remaining
surface gaps around sorts, each measured:

- **a field's sort at a numeral index of a declared sort** — `data Nat = zero | succ(Nat)` with
  `data Vec(A, n : Nat) = vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)` and
  `data Box(A) = box(v : Vec(A, 3))` refuses with `box's field writes v : Vec(A, 3) and its term 3
  has sort Int, and Vec's term component 0 is Nat`, while `v : Vec(A, 3)` in a **lemma statement**
  checks and the `Int`-indexed `VecI(A, 3)` in a field checks: a numeral in a field sort's index
  position is read as an `Int` literal and does not meet a declared-sort index, though the same
  writing in a statement does;
- **no sort alias** — `sort V0(A) = Vec(A, Nat_zero)` is a parse error (`a declaration was
  expected`), and `def V0(A) = Vec(A, Nat_zero)` is a term definition, so `v : V0(A)` refuses: a
  long indexed sort such as `Vec(A, Nat_succ(Nat_succ(Nat_zero)))` cannot be named and reused as a
  sort.

Already working at the tip (so not gaps): `Push0(a, v : Vec(A, Nat_zero)) : Vec(A,
Nat_succ(Nat_zero))`, `Set (Set (Vec(A, Nat_zero)))` in a statement, `Fin` and its fresh index
variable, `let`, and `data` with a field at a computed `Int` index (`VecI(A, k + 1)`).

## 1. A numeral at a declared-sort index in every position

Let a numeral in an index position elaborate at the index sort consistently — in a field sort, a
declaration constraint, a lemma statement and a constructor application alike: `Vec(A, 3)` reads
`3` as the declared sort's value (`Nat_succ(Nat_succ(Nat_succ(Nat_zero)))`), the same way the lemma
statement already does and the way `VecI(A, 3)` reads `3` at `Int`. The numeral must still be
type-checked at the index sort (a numeral at a sort with no literal form is refused with a pinned
message: the index sort is not `Int` and has no numeral), and the emitted Lean writes the declared
sort's constructor chain (or a numeral the pin accepts at that sort). Fixture
`tests/data/index_numeral.ledger` (`Box(A) = box(v : Vec(A, 3))`, a field at a numeral index, a
statement and a constructor application at the same numeral), pinned in the CLI and certify tests
with a Lean build. Refusals pinned: a numeral at a declared sort with no numeral form, and a
numeral whose value cannot be read at the index sort.

## 2. A sort alias

Add `sort Name(params) = Sort`, a declaration that names a sort for reuse: `sort V0(A) = Vec(A,
Nat_zero)`, `sort Pair3(A) = Vec(A, 3)`, an alias with parameters at the declaration's sort
parameters (`sort V0(A) = …` used as `V0(A)` or at an instantiation). The alias is transparent: it
expands to its right-hand sort in every position (a field sort, a statement binder, a parameter of a
`data` declaration, a `relation` column, an index), the kernel normalizes it to the expanded sort,
and the emitted Lean is a Lean `abbrev V0 (A : Type) : Type := Vec A Nat.zero` (or an inlined
expansion) that builds under the pin. An alias applied at the wrong parameter count or to a sort
that is not a sort is refused with pinned messages; a cyclic alias (`sort S = S`) is refused.

Fixture `tests/data/sort_alias.ledger` (`V0`, `Pair3`, a `data` field at `V0`, a lemma statement and
a definition at the alias), pinned in the CLI and certify tests with a Lean build. Refusals pinned:
a cyclic alias, an alias applied at the wrong parameter count, and an alias whose right-hand side is
not a sort.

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

**V1** the numeral at a declared-sort index → **V2** the sort alias → **V3** the boundary → **V4**
the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a numeral is a literal at the index sort; an alias a declaration naming a sort, recognised
structurally), and the effect measured. If an item resists, land the smaller sound form (the numeral
in a field sort before constraints; the alias without parameters before one with parameters) and
record the exact statement, the obstruction and the measurement in this file.
