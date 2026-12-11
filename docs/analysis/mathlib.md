# Analysis: expressive power, Lean 4 Mathlib and ledger

The comparison is between proof systems, not surface grammars: the same statements up to
translation, and the same derivability. Proof length is not a constraint — a ledger proof may nest
to any depth. The two systems are not equivalent, and depth cannot close the gap.

## Depth is bounded by the rule list

A derivation is a finite tree whose nodes are the closed rule list (`ast::Rule::ALL`) over formulas
the grammar generates. More nodes enumerate the closure of the same rules; they add no formula
former and no inference. A theorem whose statement the grammar cannot form is not a candidate, and a
theorem whose proof needs a rule the kernel lacks has no derivation at any depth. Depth replaces a
derived lemma, which is what `std/order/mod.ledger` and `std/int/induction.ledger` do.

## Ceiling 1: what can be stated

Ledger's sorts are the closure of `Int`, `Rat`, `Real`, `Complex` under `Set(-)`, with `?n` for a
parameter's unsolved sort (`kernel/src/sort.rs`). Lean's terms include `Π`, `Σ`, `Quot`, `Prop` and
`Type u`, and its theorems quantify over types. These are statements, not conveniences:

| statement | Mathlib | ledger |
| --- | --- | --- |
| `funext : (∀ x, f x = g x) → f = g` | a theorem | no formula: no function sort, no function equality |
| `∀ P : Prop, P ∨ ¬P` | `Classical.em` | no formula: no sort of propositions and no formula quantifier |
| `∀ α : Type u, α → α` | `id` | no formula: no sort of types and no type quantifier |
| `Quot.sound` | a theorem | no formula: no quotient sort |
| `∀ n : ℕ, n + 0 = n` | `Nat.add_zero` | no `ℕ`: the number sorts are `Int`, `Rat`, `Real`, `Complex` |
| `Finset.sum` over `∀ α [Fintype α]` | a definition schema | no typeclass, no type quantifier |

No map from Mathlib's statements into ledger's formulas is total. Coding does not restore the
language. A function on `Int` can be represented by its graph, a set of Kuratowski pairs, because
`{x in a: x = p || x = q}` forms a pair. That preserves the instances: a relation, its domain,
functionality and composition are writable. It does not preserve the statement:

- application is `(x, y) in R`, a formula and not a term, so it cannot appear in an arithmetic
  expression or enter `arith` or `rat_arith`;
- a polymorphic theorem becomes one transcription per coded domain, and the schematic statement is
  lost;
- `power_set` reaches `Set (Set T)` for a number sort `T`, but there is no sort of functions, so
  higher-order quantification is confined to sets of numbers.

## Ceiling 2: what can be derived on the shared language

`all x in Z: all y in Z: x + y = y + x` is a Mathlib theorem (`Int.add_comm`), a ledger formula,
and now a ledger theorem: `ring` decides it, and commutativity, associativity and distributivity are
`ring`'s, by normalization.

- the steps that originate an arithmetic equality are `eq_refl`, the `arith`, `rat_arith` and `ring`
  rules, and the `nlinarith` primitive; `eq_subst` only rewrites with an equality it is handed, and
  `hypothesis` only cites a premise;
- `eq_refl` concludes `t = t` for one term, and term equality is structural (`ast::Term`), so
  `x + y` and `y + x` are two terms;
- `ring` normalizes a polynomial term, so a monomial is an unknown and the two sides of a ring
  identity are one polynomial (`kernel/src/ring.rs`);
- `arith` and `rat_arith` keep their one-variable rule, and `kernel/src/linear.rs` refuses a
  constraint that names a second variable and a product of two non-constant terms.

The same normalization covers `x * y = y * x`; `Induction` does not reach it, because its step is
itself a two-variable arithmetic fact. What `ring` cannot do is integrality across two variables, a
quotient, and anything a product does not normalize to. The trusted base is still narrower than the
formulas it can be asked about:

| primitive | reads | refuses |
| --- | --- | --- |
| `arith` | one `Int`, linear, one variable | a second variable, a product of two variables |
| `rat_arith` | one `Rat`, or two `Rat` coordinates of a `Complex`, equations | products of variables; `<` is not a formula over `Complex` |
| `ring` | polynomials over one `Int`, each monomial an unknown | integrality across two variables, a quotient, a term a product does not normalize to |
| `nlinarith` | a factor of a product equal to zero at one `Int`, `Rat`, `Real` or `Complex`, and a product whose sign its factors fix at one of the three ordered sorts | a case split, a quotient, a nonlinear fact outside those two shapes |
| `well_ordering` | `Set Int` | `Set Rat`, `Set Real`, `Set (Set Int)` |

`Real` is an ordered arithmetic sort for stating, with no completeness axiom and no division: a
supremum, a limit and the intermediate value theorem have no derivation, and `ring` reads no `Real`,
so a ring identity stated over one is not decided. `Complex` has no algebraic closure. There is no
quotient, no choice over sets, and no ring normalization outside `ring`. `ring` moves the boundary
of what is derivable; it does not remove the ceiling. So `T_ledger` is a proper subset of
`T_mathlib` on the formulas both can write, before counting the statements only Lean can write.

## The direction that is an embedding

Every ledger rule has a Lean counterpart, and so does every primitive:

| ledger | Lean |
| --- | --- |
| the natural-deduction rules, with a block's assumption as context | the corresponding introduction and elimination lemmas |
| `arith` | `omega` over `Int` |
| `rat_arith` | `linarith` over `Rat`; twice, per coordinate, over `Complex` |
| `ring` | `ring` for an identity, `nlinarith` for a polynomial constraint |
| `nlinarith` | `mul_pos` and its sibling sign lemmas, one per pair of factors, for a sign; `mul_eq_zero` for the zero product |
| `well_ordering` | `Nat.find` |
| `classical` | `Classical.byContradiction` |
| `set_ext` | `Set.ext` |
| `comprehend_in`, `comprehend_out` | `Set.mem_setOf_eq` |
| `symbol`, `predicate`, `imported` | variables and axioms of the same signature |

A ledger proof therefore yields a Lean proof of the same statement: `ledger ⊢ φ` implies
`Lean ⊢ φ*`. The converse fails at Ceiling 1, so this is a strict embedding and not an
equivalence. It is the direction in which a ledger proof loses nothing, and the reason the two
systems can be compared at all.

## What follows for the tree

- Mathlib as a corpus is not translatable. `docs/plan/alpoge.md` stages P4–P6 are the repayment, and
  P5 is the wall.
- A fixed end theorem is reachable by stating what ledger can state, importing the rest, and
  composing propositionally, the shape `tests/machinery/std/trusted/chain.ledger` has. That is
  attribution, not equivalence, and the audit line is the measure.
- The number worth counting is the fraction of declarations whose statement is a ledger formula and
  whose proof stays inside the 65 rules and 5 primitives. `ledger gen --lean` counts naming skips; a
  statement classifier would count this one.

Same expressiveness: no. Same end theorem with the rest attributed: yes, and that is the claim the
tree makes.
