# What is left of first-order expressiveness, after multi-index and indexed relations

> Historical tally: the counts in this file are those at the end of next10 (1348 declarations, 1136
> proved, 38 rules), superseded by `docs/plan/expressiveness-next11.md` §Final tally (1348
> declarations, 1136 proved, 38 rules).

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

## R1 measured

**Landed.** A value parameter is a leading `data` header item `x : Sort` at `Int` or a declared sort
that no constructor constrains; `Data::classify_parameters` splits the parsed header structurally
before normalization, keeping leading unconstrained items as `Data::value_params` and treating every
header item from the first constrained one on as an index, so `data Vec2(A, x : Int, n : Nat) = vnil
at n = Nat_zero | vcons(A, Vec2(A, x, k)) at n = Nat_succ(k)` has parameter `x` and index `n`, while
`data Bad(A, n : Int, m : Int) = c at n = 0` keeps the existing `data_multi_index_undetermined`
refusal and `data_index_undetermined` is unchanged. The sort terms are carried in `Sort::Indexed` /
`SortName::Indexed` as value-parameter terms followed by index terms; a constructor of a
value-parameter family introduces fresh term metavariables for its unconstrained value parameters,
and `Sorts` unifies them with the expected or recursive-field term (a value parameter of a
constructor's recursive field is required to be the declaration's own parameter). `Box(3)` and
`Box(4)` are distinct sorts, and a value at one does not check where the other is required.

**Laws.** A constructor is available at every value of the parameter (`Box_box : Box(k)` for any
`k`), `data_inj` reads a constructor's fields at the same value, `data_induction` works at a fixed
parameter (for `Box(x)`/`Tag(A, x)` by the existing non-indexed given; for `Vec2(A, x, n)` by fibre
induction over the trailing index `n` with `x` fixed), `match` on `Box(x)` has the one `box` arm,
and a definition over `Box(x)` or recursing over `Vec2(A, x, n)` checks.

**Emission.** Lean accepts a term parameter directly, so the emission is Lean's parameterised
inductive: `inductive Box (x : ℤ) where | box : Box x` (whose `Box.box` is `{x : ℤ} → Box x` and
`Box.rec` is `{x : ℤ} → {motive : Box x → Sort u} → motive Box.box → (t : Box x) → motive t`),
`inductive Tag (A : Type) (x : ℤ) where | tag : Tag A x`, and `inductive Vec2 (A : Type) (x : ℤ) :
Nat → Type where | vnil : Vec2 A x Nat.zero | vcons : {k : Nat} → A → Vec2 A x k → Vec2 A x
(Nat.succ k)`. The laws are parametric in the value binder (`Box_cases {x : ℤ}`, `Box_principle {x
: ℤ} {P : Box x → Prop}`, with `Tag` and `Vec2` likewise and `Vec2_principle` at the index fibre
with `x` fixed). The emitted `Vec2` fixture builds under the pin; no fallback to the post-hoc
indexable form was needed.

**Fixtures and refusals.** `tests/data/value_parameter.ledger` declares `Box` with `Box_read`,
`Box_read_box`, `Box_ind`, `Tag` with `Tag_read`, `Tag_read_tag`, `Tag_ind`, `Nat`, and `Vec2` with
`Vec2_vcons_inj`, `Vec2_apart`, `Code`, `Code_vcons`, `Vec2_code`; it checks `15 checked, 0
refused`, pinned in `crates/cli/tests/data.rs::a_value_parameter_family_checks_with_its_laws_and_structural_definition`
and in `crates/certify/tests/data.rs::a_value_parameter_emits_its_parameterised_inductive_and_laws`
and `the_value_parameter_family_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`:
`data_value_parameter_sort` (`definition Use argument 1 has sort Box[3], and its signature says
Box[4]`) and `data_value_parameter_index_undetermined` (`c writes no constraint for component m, so
its result index component m is undetermined`); the existing `data_index_undetermined` and
`data_multi_index_undetermined` messages are unchanged.

**Measured at `220c6ea9`.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348
declarations / 0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38,
`ledger primitives` is 5, and `check --audit` reports 0 unbacked; no `axiom`, no
`source: lean:`/`from: lean:`. Witnesses are added only under `tests/`; no rule or primitive was
added. **Reduced:** none for the value parameter and its mix with an index; the optional
`Hom(A, B, x : Bag A)` declared-sort value-parameter fixture is not added (the sort template and
emission path accept `Bag A`, but the fixture states `Box`, `Tag` and `Vec2`).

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

## R2 measured

**Landed, reduced to a local index variable.** A constructor field's sort applies another indexed
family at a local index variable of the constructor: `data Tele(A, n : Nat) = tnil at n = Nat_zero |
tcons(x : Vec(A, k), Tele(A, k)) at n = Nat_succ(k)`. The parser already reads `Vec(A, k)` as field
arguments; `normalize_declaration` turns any field whose head is a parameterised `data` family into
`SortName::Indexed` at the sort-parameter names and the trailing term variables (`Vec(A, k)` becomes
`Indexed("Vec", [A], [Var(k)])`), so the same node is the recursive field and a dependent field of
another family. `Data::validate_dependent_fields` checks every term component of such a field
against the target family's component sort: a local variable may be a declaration value parameter or
a variable bound by the constructor's recursive index tuple (sorted at that index component's sort),
and a nullary constructor constant of the target index sort is accepted; an unbound name or a
variable at another sort is refused. Constructor application in `sort_of_unshadowed` binds an
unbound local variable of a dependent field's index from the argument's actual index term (so
`Tele_tcons(v, Tele_tnil)` fixes `k = Nat_zero`), and falls back to sort unification when the field's
index is already instantiated. The recursive field, fibre induction, `data_inj`/`data_disjoint` and
structural definitions all instantiate the dependent field at the clause's index (`x : Vec(A, k)` at
`n = Nat_succ(k)`).

**Emission.** `inductive Tele (A : Type) : Nat → Type where | tnil : Tele A Nat.zero | tcons : {k :
Nat} → (x : Vec A k) → Tele A k → Tele A (Nat.succ k)`; the recursor principle is `Tele_principle`
with `h_tcons : ∀ {k : Nat} (x0 : Vec A k) (x1 : Tele A k), P k x1 → P (Nat.succ k) (Tele.tcons x0
x1 : Tele A (Nat.succ k))` and proof `Tele.rec h_tnil (fun {k} x0 x1 ih1 => h_tcons x0 x1 ih1) u`.
`Count` recurses on `Tele`'s tail and `Tele_count` is the fibre principle at
`P := fun «fibre.index» t => Count t = «fibre.index»`.

**Fixtures and refusals.** `tests/data/telescope.ledger` declares `Nat`, `Vec`, `Tele` with
`Tele_tcons_inj`, `Tele_apart`, `Count`, `Count_tcons`, `Tele_count` and `Tele_one`; it checks `9
checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::a_telescope_checks_with_its_dependent_field_and_structural_definition`
and in `crates/certify/tests/data.rs::a_telescope_emits_its_dependent_field_inductive_and_laws` and
`the_telescope_family_builds_in_lean` (the fixture builds under the pin). Refusals pinned in
`crates/cli/tests/refusals.rs`: `data_telescope_unbound` (`c's field writes x : Vec(A, j) and j is
neither a local index variable of the constructor nor a declaration parameter, so Vec's term
component 0 is out of scope`), `data_telescope_sort` (`c's field writes x : VecI(A, k) and its term k
has sort Nat, and VecI's term component 0 is Int`), and the reduced boundary `data_telescope_computed`
(`c's field writes x : Vec(A, Nat_succ(k)) and its term `Nat_succ(k)` is no local index variable or
declaration parameter of Vec's component 0`). **Reduced:** a field's index terms are local variables
(or nullary constructor constants), not computed index expressions built from them; the obstruction
is that a computed pattern needs variable binding out of a constructor-application term and
fibre-renaming of subterms rather than the one-variable renaming the clause path uses. **Measured at
`ac4e3610`.** No `std/` declaration changed: `ledger check std/main.ledger` is 1348 declarations /
0 refused, `ledger report` is 1136 proved / 0 attributed, `ledger rules` is 38, `ledger primitives`
is 5, and `check --audit` reports 0 unbacked; no `axiom`, no `source: lean:`/`from: lean:`. A
dependent field at a value parameter (`data Wrap(A, x : Int) = wrap(v : VecI(A, x))`) also checks and
certifies in a probe, with the declaration value parameter in the local map.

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

## Final tally

Measured at the R4 tree (the docs-only change on `ac4e3610`): `ledger check std/main.ledger` checks
**1348 declarations, 0 refused**; `ledger report std/main.ledger` ends `tree: 1136 proved, 0
attributed`; `ledger rules` lists **38**; `ledger primitives` lists **5**; `ledger check --audit
std/main.ledger` exits 0 with **0 `unbacked`** lines. No `std/` file changed at R1–R4, so every
stage measured 1348 declarations and 1136 proved (R1 at `220c6ea9`, R2 at `ac4e3610`). `std/`
declares no `axiom` and carries no `source: lean:` or `from: lean:` clause.

### R1 — a value parameter on a `data` sort: landed

The surface is as written: `data Box(x : Int) = box`, `data Tag(A, x : Int) = tag`, and the mix
`data Vec2(A, x : Int, n : Nat) = vnil at n = Nat_zero | vcons(A, Vec2(A, x, k)) at n =
Nat_succ(k)`. `Box(3)` and `Box(4)` are distinct sorts; `tests/refusals/data_value_parameter_sort.ledger`
refuses with `definition Use argument 1 has sort Box[3], and its signature says Box[4]`. A leading
value parameter followed by an index some constructor omits is pinned as
`data_value_parameter_index_undetermined` with `c writes no constraint for component m, so its
result index component m is undetermined`. `data_inj` reads `Vec2_vcons`'s fields,
`data_induction` works at a fixed parameter (`Box_ind`, `Tag_ind`, and the fixed-`x` fibre
induction `Vec2_code`), and the definitions `Box_read`, `Tag_read` and `Code` check.

The emitted Lean from `ledger certify --emit-lean` is Lean's parameterised inductive, quoted
exactly:

```lean
inductive Box (x : ℤ) where
  | box : Box x

theorem Box_cases {x : ℤ} (u : Box x) : u = Box.box := by
  cases u with
    | box => exact rfl

theorem Box_principle {x : ℤ} {P : Box x → Prop} (h_box : P (Box.box)) : ∀ u, P u := by
  exact Box.rec h_box

inductive Tag (A : Type) (x : ℤ) where
  | tag : Tag A x

theorem Tag_cases {A : Type} {x : ℤ} (u : Tag A x) : u = Tag.tag := by
  cases u with
    | tag => exact rfl

theorem Tag_principle {A : Type} {x : ℤ} {P : Tag A x → Prop} (h_tag : P (Tag.tag)) : ∀ u, P u := by
  exact Tag.rec h_tag

inductive Vec2 (A : Type) (x : ℤ) : Nat → Type where
  | vnil : Vec2 A x Nat.zero
  | vcons : {k : Nat} → A → Vec2 A x k → Vec2 A x (Nat.succ k)
```

`Vec2_principle` is parametric in `{x : ℤ}` and runs over the index fibre `P : («idx0» : Nat) → Vec2
A x «idx0» → Prop`; `Box.rec` and `Tag.rec` take the value binder `{x : ℤ}`. The fixture
`tests/data/value_parameter.ledger` checks `15 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::a_value_parameter_family_checks_with_its_laws_and_structural_definition`
and in `crates/certify/tests/data.rs::a_value_parameter_emits_its_parameterised_inductive_and_laws`
with `the_value_parameter_family_builds_in_lean`. **Reduced:** none for the value parameter and its
mix with an index. **Recorded non-addition:** the optional `Hom(A, B, x : Bag A)` fixture is not
added; a probe of `data Bag(A) = bempty | badd(A, Bag(A))` with `data Hom(A, B, x : Bag A) = hom`
checks `2 checked, 0 refused`, so the rule accepts it without a committed fixture. No `std/`
declaration moved and no rule or primitive was added.

### R2 — a field's sort at an index term: landed, reduced to a local index variable

The surface is as written: `data Tele(A, n : Nat) = tnil at n = Nat_zero | tcons(x : Vec(A, k),
Tele(A, k)) at n = Nat_succ(k)`. The dependent field instantiates at each clause's index
(`Tele_tcons(v, Tele_tnil)` fixes `k = Nat_zero`), `data_inj` and `data_disjoint` quantify it, fibre
`data_induction` binds `all k in Nat: all v in Vec(A, k): all t in Tele(A, k): …`, and `Count`
recurses on `Tele`'s tail. The emitted Lean from `ledger certify --emit-lean` is quoted exactly:

```lean
inductive Tele (A : Type) : Nat → Type where
  | tnil : Tele A Nat.zero
  | tcons : {k : Nat} → (x : Vec A k) → Tele A k → Tele A (Nat.succ k)

theorem Tele_principle {A : Type} {P : («idx0» : Nat) → Tele A «idx0» → Prop}
  (h_tnil : P Nat.zero (Tele.tnil : Tele A Nat.zero))
  (h_tcons : ∀ {k : Nat} (x0 : Vec A k) (x1 : Tele A k), P k x1 → P (Nat.succ k) (Tele.tcons x0 x1 : Tele A (Nat.succ k)))
  : ∀ («idx0» : Nat) (u : Tele A «idx0»), P «idx0» u := by
  intro «idx0» u
  exact Tele.rec h_tnil (fun {k} x0 x1 ih1 => h_tcons x0 x1 ih1) u
```

`tests/data/telescope.ledger` checks `9 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs::a_telescope_checks_with_its_dependent_field_and_structural_definition`
and in `crates/certify/tests/data.rs::a_telescope_emits_its_dependent_field_inductive_and_laws` with
`the_telescope_family_builds_in_lean`. Refusals pinned in `crates/cli/tests/refusals.rs`:
`data_telescope_unbound` (`c's field writes x : Vec(A, j) and j is neither a local index variable of
the constructor nor a declaration parameter, so Vec's term component 0 is out of scope`),
`data_telescope_sort` (`c's field writes x : VecI(A, k) and its term k has sort Nat, and VecI's term
component 0 is Int`), and the reduced boundary `data_telescope_computed` (`c's field writes x :
Vec(A, Nat_succ(k)) and its term `Nat_succ(k)` is no local index variable or declaration parameter
of Vec's component 0`). **Reduced:** a field's index terms are local variables (or nullary
constructor constants), not computed index expressions built from them; the obstruction is that a
computed pattern needs variable binding out of a constructor-application term and fibre-renaming of
subterms rather than the one-variable renaming the clause path uses. A field at a declaration value
parameter (`data VecI(A, n : Int) = vinil at n = 0 | vcons(A, VecI(A, k)) at n = k + 1` beside
`data Wrap(A, x : Int) = wrap(v : VecI(A, x))`) checks `2 checked, 0 refused` in a probe; no
committed fixture states it, and the named fixture is `tests/data/telescope.ledger`. No `std/`
declaration moved and no rule or primitive was added.

### R3 — the boundary: kept refused, unchanged

Verified at the tip, each exits 1 with its pinned message: `boundary_term_family` (`f is not a
set`), `boundary_quantified_relation` (`R is a Int, not a statement`),
`boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext` (`funext is not a
lemma`), `data_field_set` (`bad's field writes Set Bad(A) and Set Bad(A) is no container the
elimination descends into: a nested field is the declared sort under `Seq` steps or a declared
one-parameter data container`), `data_field_non_container` (`bad's field writes Pair(Bad(A)) and
Pair(Bad(A)) is Pair applied to the declared sort, and Pair is no declared container the elimination
descends into: a nested field is the declared sort under `Seq` steps or a declared one-parameter
data container`), `data_index_sort` (`Bad's index n is written at Seq Int, and an indexed family's
index is an Int: a sort index (a family indexed by types) stays out of scope`) and
`data_indexed_family` (`step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a
parameter varies between the declaration and its recursive field`), beside
`data_value_parameter_sort`, `data_value_parameter_index_undetermined`,
`data_telescope_unbound`, `data_telescope_sort` and `data_telescope_computed` above. The inline
lambda/function-sort test `crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form`
is present (parser exit 2, `a declaration was expected`). Coinduction, a propositional index
equality between sorts and a decision beyond the five primitives have no surface form and were not
added.

### R4 — the record: landed

This record: R1 and R2 measurements are labelled with their commits (`220c6ea9`, `ac4e3610`); every
touched claim in `docs/shape.md` is checked against the tree (value parameter, telescope field,
refusal rows and counts); every per-file `N checked` claim in `README.md`, `docs/` and
`crates/cli/tests/tree.rs` agrees with the binary's 59 per-file totals (`tree.rs`'s list gained the
five omitted module lines: `std/main.ledger`, `std/logic/mod.ledger`, `std/int/mod.ledger`,
`std/rational/ring.ledger`, `std/set/algebra.ledger`); and `docs/plan/expressiveness-next9.md` is
bannered historical pointing here. No declaration, rule, primitive or statement moved.

### Counts and arithmetic

**1348 + 0 = 1348** declarations and **1136 + 0 = 1136** proved, 0 attributed and 0 unbacked. No
`std/` file changed at R1–R4, so neither total moves. Rules stay **38** and no rule is retired or
added: R1's value parameters reuse sort unification and the existing `data_inj`/`data_induction`,
R2's telescope field reuses the existing `data_inj`/`data_disjoint`/`data_induction` and sort
checking, R3 keeps the boundary refused, and R4 records. Primitives stay **5**, no `axiom` is
added, and there is no `source: lean:`/`from: lean:`.
