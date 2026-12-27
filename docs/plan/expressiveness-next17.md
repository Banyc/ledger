# What is left of first-order expressiveness, after the dependent match and the parameterised set constant

> Historical tally: the counts in this file are those at the end of next17 (1404 declarations,
> 1168 proved, 38 rules), superseded by `docs/plan/expressiveness-next18.md` §Final tally (1404
> declarations, 1168 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed the dependent match (Y1) and the set constant of a
parameterised indexed sort, restoring the carrier-parameterised `Id(A, x : Nat, y : Nat)` (Y2), with
the `Vec`/`Fin`/`Id` library in `std/data/` (at the baseline `7acd5a33`: **61 files, 1388
declarations / 0 refused, 1159 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked**). Probing
the tip binary for this plan found four remaining first-order shapes, each measured:

- **a product sort has no elimination** — `def First(p : A * B) : A = match p with | pair(a, b) =>
  a` refuses `First matches on p, whose sort A * B is no declared inductive sort`, and
  `first(pair(a, b))` refuses `first is not a set`: `pair(a, b)` is a term at `T * U` and
  `pair_in`/`pair_out` state membership in `pair_set(A, B)`, but no pattern or projection reads a
  pair's components back, so a definition cannot destructure a product and
  `pair(a, b) = pair(c, d)` does not yield `a = c` (no injectivity law or projection). Already
  checking: `all p in pair_set(A, B): p = p`, `pair(a, b) = pair(a, b)`, and `data PairBox(A) =
  pb(A * A)`;
- **no nested constructor pattern** — `match n with | zero => 0 | succ(zero) => 1 | succ(succ(k))
  => 2` refuses at the parser (`a declaration was expected`): a match arm binds its fields as plain
  names (or `_`), so a nested case must be a nested `match` term, and a `def`'s arms cannot inspect
  a field's constructors;
- **a declared container with more than one parameter cannot nest a field** — `data Two(A, B) =
  two(A, B)` with `data Tree(A) = leaf | node(Two(Tree(A), A))` refuses `node's field writes
  Two(Tree(A), A) and Two(Tree(A), A) is Two applied to the declared sort, and Two is no declared
  container the elimination descends into: a nested field is the declared sort under `Seq` steps or
  a declared one-parameter data container`: a nested recursive field is the declared sort under
  `Seq` or a one-parameter container only, so a tree whose node holds a pair of subtrees and a
  payload (or any container with a fixed parameter beside the recursive one) is unwritable;
- **no value parameter or index at a declaration's carrier sort** — `data Tagged(A, x : A) =
  tagged` refuses `Tagged's value parameter x is written at A, and a value parameter is an Int or a
  declared data sort applied to the family's own parameters`, and `data Eq(A, x : A, y : A) = refl
  at x = y` refuses `Eq's index x is written at A, and an indexed family's index is an Int: a sort
  index (a family indexed by types) stays out of scope`. A carrier's elements are opaque
  first-order values; the equality family at a carrier (`Eq(A, x, y)`) and a sort tagged by a
  carrier value (`Tagged(A, x)`) are unwritable though `Id(A, x : Nat, y : Nat)` works at `Nat`.

Already working at the baseline (so not gaps): `_` wildcard binders in match arms; a non-dependent
match term on a compound scrutinee in a statement or a parenthesised def body (`(match Nat_succ(n)
with | zero => 0 | succ(k) => 1)` checks); `all p in pair_set(A, B): p = p`; `data PairBox(A) =
pb(A * A)`; and `data VecI(A, n : Int) = vnil at n = 0 | vcons(A, VecI(A, k)) at n = k + 1` with a
structural `LenI`.

## 1. A product sort is eliminated by its pair (`match`, projections)

Let a product sort `T * U` be read by `match` with its one constructor `pair(a, b)`: an arm binds
the pair's two components at `T` and `U`, in a definition's arms, in a match term and in a
statement. Then `def First(p : A * B) : A = match p with | pair(a, b) => a` and `def Second(p : A
* B) : B = match p with | pair(a, b) => b` check, `match p with | pair(a, b) => pair(b, a)` is an
involution, and the projections can be library definitions with the definitional equations
`First(pair(a, b)) = a` and `Second(pair(a, b)) = b`. `Pair_inj` (`pair(a, b) = pair(c, d)` gives
`a = c && b = d`) and `Pair_eta` (`pair(First(p), Second(p)) = p`) check and build. The emitted
Lean is Lean's own product: the pattern `match p with | (a, b) => …` (or `Prod.fst`/`Prod.snd` for
a projection), with no new rule — `rules` stays **38**. An arm naming a constructor other than
`pair`, an arm with the wrong binder count, and a projection applied to a non-product are refused
with pinned messages. Fixture `tests/data/product_elimination.ledger`, pinned in the CLI and
certify tests with a Lean build; the `Pair` laws land in `std/` (`std/set/terms.ledger` or a new
`std/data/pair.ledger`, included from the library) with the counts updated.

## 2. Nested constructor patterns in `match`

Let a match arm's field position take a **pattern**, not only a binder: a name or `_` binds the
field, and a constructor pattern `c(p…)` matches a field of a declared sort by its constructor with
its own sub-patterns, nested arbitrarily (`match n with | zero => 0 | succ(zero) => 1 |
succ(succ(k)) => 2`). A match may list several arms for the same outer constructor; the arm set
must be exhaustive and non-overlapping, with `_` covering the remainder. A dependent match
substitutes the whole nested pattern term for the scrutinee variable in the result sort
(`succ(zero)` refines `n` to `Nat_succ(Nat_zero)`), a structural recursion descends a binder inside
any nesting depth, and a definition's arm equations reduce by instantiating the pattern. The
emitted Lean writes Lean's own nested patterns. Refusals pinned with exact messages: a nested arm
set that leaves a constructor uncovered, overlapping patterns for one constructor, and a
constructor pattern whose field sort is another sort. A pinned `dependent_match_pattern`-style
refusal stays for a pattern that does not determine the result sort. Fixture
`tests/data/nested_pattern.ledger` with a structural definition over `Nat`, a dependent match in a
statement and in a definition whose result sort is refined by a nested pattern, and a lemma proved
by nested-arm case analysis; pinned in the CLI and certify tests with a Lean build.

## 3. A nested field under a declared container with more than one parameter

Generalize a nested recursive field from `Seq` steps and one-parameter containers `C(Tree(A))` to a
declared data container with any number of parameters, where exactly one parameter position carries
the declared sort at the declaration's own parameters and the remaining positions carry the
declaration's own sort parameters or built-in sorts:

```
data Two(A, B) = two(A, B)
data Tree(A) = leaf | node(Two(Tree(A), A))
```

`node`'s field is `Two(Tree(A), A)`: the first `Two` parameter is the declared sort at `A` and the
second is `A` (or another built-in sort). The container's own induction is the field's hypothesis:
each `Two` constructor's recursive position satisfies the motive and the fixed parameters
instantiate it, so `Tree`'s `data_induction` step assumes `all u in Tree(A): P(u) => …` at the
`Two(Tree(A), A)` field. `data_inj` and `data_disjoint` work at `Tree` as at a plain declared sort,
and the emitted Lean nested inductive with `Two` applied to the recursive sort and the payload sort
builds under the pin with Lean's nested recursor. A field whose container has no parameter carrying
the declared sort, a container carrying the declared sort at two parameters, or a parameter
argument that is not a declaration parameter or built-in sort is refused with a pinned message.
Fixture `tests/data/nested_multi_container.ledger` with `Two`, `Tree`, its principle, a definition
and a `data_inj`/`data_disjoint` use; pinned in the CLI and certify tests with a Lean build. The
`Seq` and one-parameter container fixtures stay unchanged.

## 4. A value parameter or index at a declaration's carrier sort

Let a declaration's own sort parameter be a value sort both in a value parameter (`data Tagged(A, x
: A) = tagged`) and as an index sort (`data Eq(A, x : A, y : A) = refl at x = y`). The carrier is
opaque: it has no constructors, no numeral reading and no apartness; an index at the carrier
refines by an equality constraint (`x = y` for `Eq`'s diagonal), a constructor-introduced index
variable at the carrier is typed at the carrier, `data_induction` binds the fresh `k : A` in its
step, and `z_in` reads constructor membership at the parameterised bare sort. The emitted Lean is
Lean's own polymorphic `inductive Tagged (A : Type) (x : A) : Type` and `inductive Eq (A : Type) :
A → A → Type with | refl : {k : A} → Eq A k k`, with the four laws, and it builds under the pin.
The boundary stays: an index written at a literal compound sort (`Seq Int`, `Set Int`) is still
refused with its existing message — only a declaration's own carrier parameter `A` is accepted; a
value parameter or index at a second carrier or compound sort is refused with a pinned message.
Fixture `tests/data/carrier_parameter.ledger` with `Tagged(A, x)` and a reader, `Eq(A, x, y)` with
`Eq_principle`, `Symm`, `Trans`, `Eq_subst`, diagonal membership and a dependent match at the
carrier index; pinned in the CLI and certify tests with a Lean build. `std/data/id.ledger` keeps
`Id(A, x : Nat, y : Nat)` unchanged; `std/data/eq.ledger` (or an addition to `std/data/id.ledger`
beside it) declares the carrier equality `Eq(A, x : A, y : A)` with `Eq_principle`, `Eq_symm`,
`Eq_trans`, `Eq_subst` and is included from `std/data/mod.ledger`, with the counts updated.

## 5. The boundary and the record

Unchanged and still refused with their fixtures: a function sort, lambdas, `funext`, a term-family
parameter (`f/1`), quantification over a function or a relation; a sort/type index written at a
compound sort; coinduction; a `Set` field of a recursive sort; a propositional index equality
between sorts; a general termination prover; a decision beyond the five primitives. `ledger rules`
stays **38**, `ledger primitives` **5**, no `axiom`, no `source: lean:`/`from: lean:`, no
name-keyed branch; existing `std/` statements are unchanged and none is weakened.
`docs/plan/expressiveness-next17.md` records each item's landed / reduced / kept outcome with its
exact statement, refusal message and measured effect: the counts before (at `7acd5a33`: 61 files,
1388 declarations, 1159 proved, 38 rules, 5 primitives, 0 unbacked) and after with the arithmetic,
the fixtures and refusals, and the library map in `docs/shape.md`. Every count in `README.md`,
`docs/` and `crates/cli/tests/tree.rs` equals the binary. The full certify profile
(`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`)
is run to completion at the tip and recorded.

## Order and acceptance

**Z1** the product sort's `pair` elimination and projections → **Z2** nested constructor patterns →
**Z3** a nested field under a multi-parameter declared container → **Z4** carrier-sorted value
parameters and indices (the equality family at a carrier) → **Z5** the boundary, record and release
gate. Z2 builds on Z1 for `pair` patterns; Z3 and Z4 are independent.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, the emitted Lean
builds under the pin, existing statements are unchanged, and any law that resists is recorded with
its exact statement and obstruction rather than weakened. `ledger rules` stays **38** and
`primitives` **5** unless a fact becomes a definition, which is recorded with its arithmetic.

## Z1 measured

**Measured at `1e04596e`.**

**Landed.** A product sort `T * U` has the one clause `pair(left, right)` in `Clauses::Product`
(`crates/ast/src/decl.rs`), read by `env::match_clauses`, the match-term checker and
`reduce::match_step` (`crates/kernel/src/{env,datatype}.rs`); a pair match term counts as a match
for the kernel and emits Lean's tuple pattern `| (a, b) => …` (`crates/certify/src/translate.rs`,
`crates/certify/src/emit/mod.rs`). `data_inj` reads a pair equality as its two component
equalities (`crates/kernel/src/rules/data.rs`), emitted as `Prod.mk.inj h1`; the one-constructor
principle `data_induction` reads `all q in pair_set(A, B): P(q)` from
`all a in A: all b in B: P(pair(a, b))` and emits Lean's `Prod.eta` proof
(`crates/certify/src/emit/structure.rs`). No rule was added or retired: `ledger rules` stays **38**,
`ledger primitives` **5**, no `axiom`, no `source: lean:`/`from: lean:`.

**The library and fixture.** `std/data/pairs.ledger` (module `mod pairs;` because `pair` is a term
keyword) declares `First` and `Second` as product matches over `carrier A` and `carrier B`, proves
`Pair_inj` by `data_inj` and `Pair_eta` by `data_induction`, and is reached from
`std/data/mod.ledger`: **6 checked / 0 refused**. `tests/data/product_elimination.ledger` states
`First`, `Second`, `Swap`, the nested-match `FirstInner`, `First_pair`, `Second_pair`, `Pair_inj`,
`Pair_eta`, `Swap_statement` and `Swap_definition`: **12 checked / 0 refused**, pinned in
`crates/cli/tests/data.rs::a_product_sort_is_eliminated_by_its_pair` and
`crates/certify/tests/data.rs::{a_product_sort_emits_lean_prod_elimination,
the_product_elimination_builds_in_lean}`. The emitted module writes `| (a, b) => a`, `exact
Prod.mk.inj h1`, and the eta proof `intro «prod.p» _` / `rw [← Prod.eta «prod.p»]` / `exact h1
«prod.p».1 (Set.mem_univ _) «prod.p».2 (Set.mem_univ _)`; `ledger certify
tests/data/product_elimination.ledger` exits 0 under the pin. **Refusals** pinned in
`crates/cli/tests/refusals.rs` with exact messages: `product_arm_constructor` (`cons is no
constructor of pair, and an arm is written for one`), `product_arm_binders` (`pair carries 2
field(s), and this arm binds 1`) and `product_projection` (`definition First argument 1 has sort
A, and its signature says A * B`).

**Counts.** `std/main.ledger` moves from 61 to **62 files**, **1388 → 1394 declarations**
(**1388 + 6 = 1394**) and **1159 → 1161 proved** (**1159 + 2 = 1161**), 0 refused, 0 attributed,
0 unbacked. Reconciled in `README.md`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` (adding `std/data/pairs.ledger:
6 checked`). **Certify: run** at the Z1 tree for the fixture (`ledger certify
tests/data/product_elimination.ledger`, exit 0); the full certify profile runs at the Z5 tip.

## Z2 measured

**Measured at `0f6be355`.**

**Landed.** A match arm's field position is now an `ast::decl::Pattern` (`Wild`, `Name`, or `Ctor` with
nested patterns), parsed in both arm grammars (`crates/parse/src/formula.rs::match_arms` and
`crates/parse/src/decl.rs::arms`), printed by `Term`/`Function` text, and resolved against the
declared sorts in `kernel::schedule::build_with` (a bare nullary constructor short name becomes a
constructor pattern; every other bare name stays a binder). The flat leaf binder list
(`Arm.binders`/`MatchArm.binders`) is kept beside the field patterns for substitution, renaming and
shadowing. A general pattern check over `Clauses` (`crates/kernel/src/pattern.rs`, declared from `env` so the crate root file stays untouched) validates nested
constructors against their field sorts, refuses overlapping arms, and finds an uncovered pattern
witness; the old flat-arm messages are kept for a nullary constructor written twice and a flat arm
set with a missing constructor. `env::sort_of`, `env::match_step`, `function::{declare_with,
check_arm,matching,collect_match_binders}` and the emitter (`certify/src/translate.rs`,
`certify/src/emit/mod.rs`) read the nested patterns: the dependent match substitutes the whole
nested pattern term (`Nat_succ(Nat_succ(k))`) into the result sort, a recursive call on a binder at
any pattern depth is structural, arm equations reduce by matching the pattern and instantiating its
leaf binders, and emitted Lean writes nested constructor patterns
(`Datatype.Nat.succ (Datatype.Nat.succ k)`). No rule was added or retired: `ledger rules` stays
**38**, `ledger primitives` stays **5**, no `axiom`, no `source: lean:`/`from: lean:`.

**The fixture and refusals.** `tests/data/nested_pattern.ledger` checks a structural `Alt` over
`Nat` with three arms (`zero`, `succ(zero)`, `succ(succ(k))`), a wildcard `Is_zero`, `Pair_first`
and `Pair_merge` over two nested binder positions, the dependent definition `Fin_of_nat_nested`,
and lemmas whose equations and dependent statement reduce by instantiating nested patterns:
**14 checked / 0 refused**. Pinned in `crates/cli/tests/data.rs::nested_constructor_patterns_check`
and `crates/certify/tests/data.rs::{nested_constructor_patterns_emit_lean_nested_patterns,
the_nested_pattern_builds_in_lean}`; the emitted module builds under the pin. Refusals pinned in
`crates/cli/tests/refusals.rs` with exact messages: `nested_pattern_incomplete` (`match on Nat
leaves a case uncovered: succ(succ(_))`), `nested_pattern_overlap` (`match on Nat has overlapping
patterns: succ(k) and succ(zero)`) and `nested_pattern_wrong_sort` (`succ is no constructor of Flag,
and a constructor pattern at Flag is written for one`). The previous refusals, including
`match_duplicate_arm` (`on is written twice, and one constructor of Flag is one arm`) and
`match_incomplete_arms` (`match on Flag writes 1 arm(s), and the declaration has 2 clause(s)`),
still hold.

**Counts.** No `std/` file changed and no fixture in `std/` was added: `std/main.ledger` stays
**62 files**, **1394 checked**, **1161 proved**, 0 refused, 0 attributed, 0 unbacked. **Certify:
run** for the fixture (`the_nested_pattern_builds_in_lean` under the pin); the full certify profile
runs at the Z5 tip.

## Z3 measured

**Measured at `9c3f648f`.**

**Landed.** A nested recursive field may sit under a declared `data` container with any number of
sort parameters, with exactly one parameter position carrying the declared sort at the
declaration's own parameters and every other position carrying a declaration parameter or one of
the five built-in sorts (`crates/ast/src/decl.rs`: `occurrence`, `Recursion::positions`,
`builtin_sort`; `Field::recursion_result` separates a malformed container from a non-container
former). The container's own induction instantiates it at all of the field's arguments, places the
motive at the recursive parameter position, and binds fixed payload fields without a recursive
assumption (`crates/kernel/src/rules/data.rs::entries`,
`crates/certify/src/emit/mod.rs::{entries_text,container_given,auxiliaries}`); the declaration's
type parameters and the container's arguments are emitted at the field
(`crates/certify/src/emit/mod.rs::nested_type`, `container_field_sort_text`,
`instantiated_container_sort`, `crates/certify/src/translate.rs`, `crates/kernel/src/sort.rs` helpers).
A structural definition descends the container's recursive parameter position through a nested
pattern (`node(two(ts, a))`): `crates/kernel/src/function.rs::{recurses,recursive_binders,
occurrence_pattern_binders}`, with pattern clauses instantiated at the field's arguments
(`crates/kernel/src/pattern.rs::clauses_of`) and the constructor application's parameter binding
reading the argument's sort (`crates/kernel/src/env.rs`). No rule was added or retired:
`ledger rules` stays **38**, `ledger primitives` stays **5**, no `axiom`, no
`source: lean:`/`from: lean:`.

**The fixture and refusals.** `tests/data/nested_multi_container.ledger` declares
`data Two(A, B) = two(A, B)` and `data Tree(A) = leaf | node(Two(Tree(A), A))`, proves
`Tree_node_inj` by `data_inj`, `Tree_leaf_apart` by `data_disjoint`, `Tree_leaf_or_node` by
`data_induction` with the container hypothesis at `Two(Tree(A), A)`, and defines the structural
`Count` with `node(two(ts, a))` beside `Count_leaf` and `Count_node`: **8 checked / 0 refused**.
Pinned in `crates/cli/tests/data.rs::a_declaration_under_a_multi_parameter_container_checks_with_its_laws`
and `crates/certify/tests/data.rs::{a_nested_declaration_through_a_multi_parameter_container_emits_the_auxiliary_motive,
the_nested_declaration_through_a_multi_parameter_container_builds_in_lean}`. The emitted module
writes `inductive Two (A : Type) (B : Type)` and `inductive Tree (A : Type)` with
`| node : Two (Tree A) A → Tree A`, `Tree_principle` at
`motive_2 := fun v0 => ∀ S, S ∈ 𝒫 (Set.univ : Set (Two (Tree A) A)) → …` with
`(fun b0 b1 i0 => by intro S hS hclosed; exact hclosed b0 (by simp) b1 (by simp) i0)`, and
`| Datatype.Tree.node (Datatype.Two.two ts a) => ((1 : ℤ) + Count ts)`. `ledger certify
tests/data/nested_multi_container.ledger` exits 0 under the pin; the ignored test
`the_nested_declaration_through_a_multi_parameter_container_builds_in_lean` builds the module
under the pin. The `Seq` and one-parameter container fixtures (`nested_rose`, `nested_bag`,
`nested_size`, `indexed_container`, `container_computed`, the mutual container fixtures) are
unchanged. **Refusals** pinned in `crates/cli/tests/refusals.rs` with exact messages:
`data_container_without_occurrence` (`node's field writes Two(A, Int) and Two has no parameter
carrying the declared sort, and a nested field is one parameter position of a declared container
carrying it at the declaration's own parameters`), `data_container_double_occurrence` (`node's
field writes Two(Tree(A), Tree(A)) and Two has 2 parameter(s) carrying the declared sort, and a
nested field is one parameter position of a declared container carrying it`) and
`data_container_fixed_argument` (`node's field writes Two(Tree(A), Flag) and Flag is no parameter
of the declaration and no built-in sort, so a container's other parameter carries a declaration
parameter or a built-in sort`). The existing `data_field_set` and `data_field_non_container`
refusals keep their messages (the latter for `Pair(Bad(A))`, one argument for a two-parameter
`Pair`).

**Counts.** No `std/` file changed and no fixture in `std/` was added: `std/main.ledger` stays
**62 files**, **1394 checked**, **1161 proved**, 0 refused, 0 attributed, 0 unbacked. **Certify:
run** for the fixture (`the_nested_declaration_through_a_multi_parameter_container_builds_in_lean`
under the pin, plus `ledger certify tests/data/nested_multi_container.ledger` exit 0); the full
certify profile runs at the Z5 tip.

## Z4 measured

**Measured at `4615081d`.**

**Landed.** A declaration's own sort parameter is accepted as the sort of a leading value parameter
and of an index (`Data::carrier_parameter` in `crates/ast/src/decl.rs`). The carrier stays opaque:
no constructors are registered for it, `index_data` still names only declared data sorts,
`data_disjoint` reads no carrier apartness, and `numeral::normalize_numeral_declaration` reads no
carrier numeral. A carrier index constraint accepts variables only; a fresh variable of such a
constraint is introduced at the carrier (`constructor_fresh_vars`), the diagonal constraint `x = y`
materializes its common index as the constructor's index field, and `data_induction` binds the
mechanism's fresh index variable over the carrier. A value parameter or index at a second carrier
or at a literal compound sort is refused; the compound-sort messages of the existing fixtures are
unchanged. The indexed principle emission writes the non-recursive indexed case split for every
non-recursive indexed family, so the fresh-index constructor's principle builds under the pin
(`crates/certify/src/emit/mod.rs`). No rule was added or retired: `ledger rules` stays **38**,
`ledger primitives` stays **5**, no `axiom`, no `source: lean:`/`from: lean:`.

**The fixture.** `tests/data/carrier_parameter.ledger` declares
`data Tagged(A, x : A) = tagged` with `Tagged_read`, `Tagged_read_tagged` and `Tagged_ind`;
`data Eq(A, x : A, y : A) = refl at x = y` with `Eq_principle`, `Symm`, `Eq_symm`, `Trans`,
`Eq_trans`, `Eq_subst`, `Eq_refl_member` and the dependent match `Eq_diag`; and
`data Fresh(A, n : A) = fresh at n = k` with `Fresh_principle`, whose `data_induction` step binds
`all j in A: P(j) && Fresh_fresh in Fresh(A, j)`: **15 checked / 0 refused**. Pinned in
`crates/cli/tests/data.rs::a_carrier_parameter_value_and_index_check_with_their_laws` and
`crates/certify/tests/data.rs::{a_carrier_parameter_value_and_index_emit_their_inductives_and_laws,
the_carrier_parameter_family_builds_in_lean}`. The emitted module writes `inductive Tagged (A :
Type) (x : A) where` / `| tagged : Tagged A x`, `inductive Eq (A : Type) : A → A → Type where` /
`| refl : (x : A) → Eq A x x`, `inductive Fresh (A : Type) : A → Type where` /
`| fresh : {k : A} → Fresh A k`, the four laws of each (`Tagged_*`, `Eq_*`, `Fresh_*`, including
`Eq_principle`, `Eq_refl_injective`, `Eq_cases`), and the definitions `Tagged_read`, `Symm`,
`Trans`, `Eq_diag`. `ledger certify tests/data/carrier_parameter.ledger --emit-lean` exits 0, and
the ignored test `the_carrier_parameter_family_builds_in_lean` builds the module under the pin.

**The library.** `std/data/id.ledger` keeps `Id(A, x : Nat, y : Nat)` unchanged. `std/data/eq.ledger`
declares `Eq(A, x : A, y : A) = refl at x = y` with `Eq_principle`, `Symm`, `Trans`, `Eq_symm`,
`Eq_trans`, `Eq_subst`, `Eq_refl_member`, `Eq_refl_member_set` and `Eq_some`: **10 checked / 0
refused**, reached from `std/data/mod.ledger` by `mod eq;`.

**Refusals.** Pinned in `crates/cli/tests/refusals.rs` with their fixtures under `tests/refusals/`:
`data_value_parameter_carrier` (`Bad's value parameter x is written at B, and a value parameter is
an Int, a declared data sort applied to the family's own parameters, or the declaration's own
carrier parameter`), `data_index_carrier` (`Bad's index n is written at B, and an indexed family's
index is an Int, a declared data sort applied to the family's own parameters, or the declaration's
own carrier parameter: a sort index (a family indexed by types) stays out of scope`),
`data_value_parameter_compound` (`Bad's value parameter x is written at Seq Int, and a value
parameter is an Int or a declared data sort applied to the family's own parameters`),
`data_value_parameter_set` (`Bad's value parameter x is written at Set Int, and a value parameter
is an Int or a declared data sort applied to the family's own parameters`) and `data_index_set`
(`Bad's index n is written at Set Int, and an indexed family's index is an Int: a sort index (a
family indexed by types) stays out of scope`). The existing `data_index_sort` and
`data_index_sort_sequence` messages still hold.

**Counts.** `std/main.ledger` moves from **62 to 63 files**, **1394 → 1404 declarations**
(**1394 + 10 = 1404**) and **1161 → 1168 proved** (**1161 + 7 = 1168**), 0 refused, 0 attributed,
0 unbacked; rules **38**, primitives **5**. Reconciled in `README.md`, `docs/shape.md` (library map,
counts and the carrier-value parameter/index form), `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` (adding
`std/data/eq.ledger: 10 checked`). **Certify: run** for the fixture
(`the_carrier_parameter_family_builds_in_lean`, passed under the pin); the full certify profile
runs at the Z5 tip. No part of Z4 was reduced or kept out.

## Final tally

**Measured at `48ce0c1e` (the Z4 tree plus this record).** `ledger rules` prints
**38** rules — the same 38 before and after: no rule was added or retired in Z1–Z4; `ledger
primitives` prints **5** (`arith`, `rat_arith`, `ring`, `nlinarith`, `well_ordering`). `ledger check
std/main.ledger` checks **1404 declarations, 0 refused** across its **63 files**, `ledger report
std/main.ledger` ends `tree: 1168 proved, 0 attributed`, and `ledger check --audit
std/main.ledger` exits 0 with **0 `unbacked`** lines; no `axiom`, no `source: lean:`/`from: lean:`,
and no `opaque` in `std/`.

Stage measurements: **Z1 at `1e04596e`** measured 62 files, 1394 declarations / 0 refused, 1161
proved / 0 attributed; **Z2 at `0f6be355`** measured the same 62 files, 1394 / 0, 1161 / 0;
**Z3 at `9c3f648f`** measured the same 62 files, 1394 / 0, 1161 / 0; **Z4 at `4615081d`** measured 63
files, 1404 declarations / 0 refused, 1168 proved / 0 attributed. Baseline at **`7acd5a33`**: 61
files, 1388 declarations, 1159 proved, 38 rules, 5 primitives, 0 unbacked. Arithmetic: files
**61 → 62 → 62 → 62 → 63** (Z1 adds `std/data/pairs.ledger`, Z4 adds `std/data/eq.ledger`);
declarations **1388 + 6 = 1394** (Z1), unchanged through Z2–Z3, **1394 + 10 = 1404** (Z4); proved
**1159 + 2 = 1161** (Z1), unchanged through Z2–Z3, **1161 + 7 = 1168** (Z4). Every stage kept
`ledger rules` **38**, `primitives` **5**, 0 refused, 0 attributed and 0 unbacked.

**Z5 — the boundary.** All boundary fixtures still exit 1 with their pinned messages:
`boundary_term_family` (`f is not a set`), `boundary_quantified_relation` (`R is a Int, not a
statement`), `boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext`
(`funext is not a lemma`), `data_field_set`, `data_field_non_container`, `data_index_sort`,
`data_index_sort_sequence`, `data_index_set`, `data_indexed_family`, `data_index_sort_parameters`
and the inline `the_first_order_boundary_has_no_surface_form` test (parser exit 2, `a declaration
was expected`); coinduction and a propositional index equality between sorts have no surface form,
and no decision beyond the five primitives was added. Every Z1–Z4 refusal fixture also still exits 1
with its pinned message. Nothing became writable, no `std/` statement was weakened, and
`docs/shape.md` carries the library map with `std/data/pairs.ledger` (product elimination) and
`std/data/eq.ledger` (carrier equality). Every count in `README.md`, `docs/shape.md`,
`docs/analysis/lean-minimality.md`, `docs/plan/{finite,expressiveness}.md` and
`crates/cli/tests/tree.rs` equals the binary.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at the tree of
`48ce0c1e`: **81 tests run, 81 passed, 603 skipped** (wall 4177 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`, the Z1–Z4 ignored Lean build tests
(`the_product_elimination_builds_in_lean`, `the_nested_pattern_builds_in_lean`,
`the_nested_declaration_through_a_multi_parameter_container_builds_in_lean`,
`the_carrier_parameter_family_builds_in_lean`), and the cross-module tree test. Alongside it at the
tip: `cargo fmt --all` 0, `cargo clippy --workspace --all-targets -- -D warnings` 0,
`cargo nextest run --test-threads 50` 603 passed (198 s), `ledger rules` 38, `ledger primitives` 5,
`ledger check std/main.ledger` 1404 checked / 0 refused across 63 files, `ledger report` 1168
proved / 0 attributed, `ledger check --audit` 0 unbacked, `ax comments .` 0, `ax gate` 0, and
`ledger certify std/main.ledger` exit 0.
