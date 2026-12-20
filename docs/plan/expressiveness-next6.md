# What is left of first-order expressiveness, after spelling, fold, mutual and measure

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out` the base
of the definition form. The last plan closed the keyword/definition spelling split, the fold over a
container field, mutual `data` and structural mutual definitions, and the measure over a declared
sort (`Max` arms and a size in a tuple). What remains is the short list of measured refusals the
probes of this plan found, plus the one item the last plan recorded as blocked.

## 1. A `match` term

A definition's clause may be a `match` on its parameter (`def f(x : B) = match x with | B_z => C_c0 |
B_s(m) => C_c1(m)` checks). A `match` **inside a term** is refused — nested in another clause
(`match y with …` inside the `B_s(m)` arm) and in a statement (`(match x with | B_z => C_c0 |
B_s(m) => C_c1(m)) = …`) both fail with `a declaration was expected`. So the only term-level
eliminator for a declared sort is `fold`, which needs a container shape (a nullary base and one
payload-plus-recursive step); a two-constructor sort like `Even`/`Odd`, a result at another sort, or
a case split in an argument has no term form.

Add a **`match` term** on a declared sort: `match t with | C_c₁(x…) => e₁ | …`, every constructor
named, the result sort `S` fixed by the arms and `t`'s sort by the scrutinee, the recursive field
bound in the arm (so a nested `match` works), and kernel-checked: every arm's `eᵢ` has sort `S`,
the match's equations are definitional the way a `fold`'s are, and a definition's recursion through
a `match` on its own argument is structural. Emitted as Lean's own `match` / `rec`, building under
the pin. A fixture `tests/refusals/…` for an incomplete arm set, a wrong arm sort and a non-data
scrutinee; an accepted fixture `tests/data/match_term.ledger`.

## 2. A second carrier (two abstract sorts in one development)

`carrier A` binds one abstract sort, the parameter of a declared sort. A second binding is refused
in both measured forms:

- with no declared sort naming it: `carrier B` — `B is not a parameter of a declared sort, so
  `carrier B` names no binding`;
- after `data Pair2(A, B)` (a two-parameter declaration is accepted and its parameters are in scope
  for lemmas): `carrier B` — `B is already a name, so it cannot be declared as a carrier`.

So a first-order development over **two** abstract sorts (a relation between two carriers, an
isomorphism, a product of two carriers, `Filter` with two element sorts) must instantiate both at
concrete sorts. Make carriers plural: `carrier A` and `carrier B` both bind when the names are
free, and a declaration's parameter names (`data Pair2(A, B)`) may be bound as carriers; a citation
instantiates each independently (K1's `Instantiation` already maps a parameter to a sort — extend it
to several parameters). Fixture: one lemma over `carrier A` and `carrier B` with a two-carrier
relation, cited at two concrete pairs; the refusal for a carrier whose name is a collision stays
pinned with its new message.

## 3. Mutual recursion with a measure

M3 gave mutual `data` and structural mutual definitions, and recorded the blocked case: two
definitions that call each other under `decreasing k` are refused
(`tests/refusals/function_mutual_measure.ledger`: `A`'s mutual call `B(m, k - 1)` and `B`'s `A(m,
k - 1)` both decrease the same measure `k`). The refusal says the measure prover checks one
definition's own calls and no mutual termination prover exists. Add the mutual-measure check: in a
mutual block, each peer call must decrease the block's stated measure (the same `decreasing`
argument shape as a single definition, lexicographic tuples included); emit Lean's `mutual … end`
with the `termination_by`/`decreasing_by` Lean accepts; convert the refusal fixture to an accepted
fixture, and keep the pinned refusal for a mutual block whose measure does not decrease.

## 4. What stays refused, and is the boundary

A term-family parameter (`f/1`), lambdas, `funext`, a function sort, quantification over a function
or a relation as an object, coinduction, an indexed family, a decision procedure beyond the five
primitives. Their fixtures stay (`tests/refusals/boundary_*.ledger`, the inline lambda/function-sort
test) and none changes.

## 5. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (deletions, additions,
statement changes, fixtures); `ledger rules` stays **38**; `primitives` 5; no axiom; `source:
lean:`/`from: lean:` none; audit 0 unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**N1** the `match` term → **N2** two carriers → **N3** mutual recursion with a measure → **N4** the
boundary and **N5** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a sort or signature shape is fine), and the effect measured. If an item resists, land the smaller
sound form (the `match` term on one scrutinee sort; two carriers via a declared two-parameter sort
instead of free `carrier` names; the measure check for one shared `Z` position before tuples) and
record the exact statement, the obstruction and the measurement in this file.
