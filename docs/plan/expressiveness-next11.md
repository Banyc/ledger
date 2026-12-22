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

## S1 measured

**Landed, complete.** A constructor field's sort applies an indexed family at a term over the
constructor's local variables, sorted at the family's component sort: a local index variable, a
constructor application at a declared index sort, arithmetic at `Int`, and compositions. The parser
and `normalize_declaration` already carried the field's term arguments in `SortName::Indexed`;
`Data::validate_dependent_fields` now sorts each term structurally over the local index variables,
declaration value parameters and declared index constructors instead of accepting only a bare
variable or a nullary constructor constant. The kernel's constructor application matches dependent
fields after the recursive and implicit index fields have bound the local index variables, so a
computed pattern resolves against the actual index (`Tele_tcons(v, Tele_tnil)` fixes `k = Nat_zero`
and expects `v : Vec(A, Nat_succ(Nat_zero))`; `TeleI_ticons(v, TeleI_tinil)` fixes `k = 0` and
expects `v : VecI(A, 1)`). `data_inj`, `data_disjoint`, fibre `data_induction` and structural
definitions instantiate and quantify the dependent field at its computed index, and emission already
writes the term at that index.

**Surface.** `data Tele(A, n : Nat) = tnil at n = Nat_zero | tcons(x : Vec(A, Nat_succ(k)),
Tele(A, k)) at n = Nat_succ(k)`, `data VecI(A, n : Int) = vinil at n = 0 | vconsI(A, VecI(A, k))
at n = k + 1` with `data TeleI(A, n : Int) = tinil at n = 0 | ticons(x : VecI(A, k + 1),
TeleI(A, k)) at n = k + 1`, and the composition `x : Vec(A, Nat_succ(Nat_succ(k)))` in `Tele2`.
The emitted Lean for `tcons` is
`| tcons : {k : Nat} → (x : Vec A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)`; the `Int`
form is `| ticons : {k : ℤ} → (x : VecI A (k + 1)) → TeleI A k → TeleI A (k + 1)` and the
composition is `| t2cons : {k : Nat} → (x : Vec A (Nat.succ (Nat.succ k))) → Tele2 A k → Tele2 A
(Nat.succ (Nat.succ k))`.

**Fixtures and refusals.** `tests/data/telescope_computed.ledger` states `Tele`, `TeleI` and `Tele2`
with injectivity, apartness, structural `Count`/`CountI`/`Count2` definitions, fibre induction
`Tele_count`/`TeleI_count`/`Tele2_count`, and concrete `Tele_one`/`TeleI_one`; it checks `22 checked,
0 refused`, pinned in `crates/cli/tests/data.rs::a_computed_telescope_checks_with_its_index_expressions_and_laws`
and in `crates/certify/tests/data.rs::a_computed_telescope_emits_its_index_expression_inductive_and_laws`
and `the_computed_telescope_family_builds_in_lean`. `tests/data/telescope.ledger` is unchanged (`9
checked, 0 refused`). **Conversion:** `tests/refusals/data_telescope_computed.ledger` was the reduced
boundary fixture for a well-sorted computed field; it is now repurposed to a malformed computed
expression, the wrong-arity application `Vec(A, Nat_succ(k, k))`, pinned as `data_telescope_computed`
with `c's field writes x : Vec(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term at Nat,
Vec's term component 0`. New fixtures pin the computed-expression forms of the other two refusals:
`tests/refusals/data_telescope_computed_unbound.ledger` (`data_telescope_computed_unbound`: `c's
field writes x : Vec(A, Nat_succ(j)) and j is neither a local index variable of the constructor nor
a declaration parameter, so Vec's term component 0 is out of scope`) and
`tests/refusals/data_telescope_computed_sort.ledger` (`data_telescope_computed_sort`: `c's field
writes x : VecI(A, Nat_succ(k) + 1) and its term Nat_succ(k) has sort Nat, and VecI's term
component 0 is Int`). The existing `data_telescope_unbound` and `data_telescope_sort` messages are
unchanged, all pinned in `crates/cli/tests/refusals.rs`.

**Measured at `4ad8f48f`.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348
declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, and `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Fixtures are added only under `tests/`; no rule or primitive was
added. **Reduced:** none; the `Nat` constructor-application form, the `Int` arithmetic form and the
composition all landed and build under the pin.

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
