# What is left of first-order expressiveness, after the carrier and the container

> Historical tally: this file records the spelling, fold, mutual and measure plan at `fcc9047d`
> (1348 declarations, 1136 proved, 38 rules), superseded by
> `docs/plan/expressiveness-next6.md` §Final tally; N3 there lands the mutual-measure case M3
> recorded as blocked and removes `tests/refusals/function_mutual_measure.ledger`.

The rule list is **38** and the rule pool is empty (36 core rules, `comprehend_in`/`comprehend_out`
the base). The last plan closed the carrier-rigidity and nested-`data` limits; what it recorded as
blocked is now the shortest list of real first-order gaps. Each item below has a measured site in the
tree.

## 1. One normal form per keyword/definition pair

`length(x)` and `Length(x)` are two normal forms — the keyword is `Term::Length`, the definition is
`Call("Length", …)` — so a law stated in one spelling cannot be cited into the other. The measured
consequence: `Length_nonneg` serves both sorts, yet `length_nonneg_set` (keyword spelling) and
`Length_nonneg_int` (definition spelling) stay as per-spelling copies. `std/data/seq.ledger` writes
`length(` 33 times, `std/set/{cardinality,image}.ledger` and `std/algebra/power.ledger` mix both.
The fix is the one every other keyword already takes: the keyword elaborates to the definition in
*every* position — including the terms a lemma states and the arms of a definition — so both
spellings normalize to the same term, and one statement speaks for both. Expected: the remaining
per-spelling copies (`length_nonneg_set`, `Length_nonneg_int`) deleted, and no citation that mixes the
two spellings refused.

## 2. A term that folds a container field (a `match`/fold term)

K3 and K4 both stopped here: `Size(rose(a, s)) = 1 + Σ_{x ∈ s} Size(x)` is **not writable** because
an arm's body is a term and holds no fold and no `match`. The measure form needs no fold — the
definition does. Two first-order ways to write it, in order of size:

- a **fold term over a declared container** — `fold(s, e, step)` where `s : C(A)` for a declared
  container `C` and `step` is a term former the kernel builds (the existing `Sum` in `std/data/seq`
  is this form for `Seq` and `Z`, by a definition with equations; the general form is the term former
  that a declared container's own recursion gives);
- a **`match` term** on a declared sort, which is the term-level counterpart of a definition's
  equations: `match t with c₁(x) => … | c₂(y, z) => …`.

Either makes a fold-in-a-definition and a nested `Size` stateable; both keep the kernel's existing
`Decl::Function` equation machinery. Take the smaller form that writes
`Size(rose(a, s)) = 1 + Σ_{x ∈ s} Size(x)` and lands green; record which one is in the tree.

## 3. Mutual recursion

Refused today in both directions: between two `data` sorts (`tests/refusals/data_mutual_recursion.ledger`) and
between two definitions. Both are standard first-order, and the mutual-`data` case already has the
refusal pinned. Add mutual `data` recursion (`data Even(A) = … | data Odd(A) = …` one declaration
block or a declaration that names the other), with the joint induction principle (both motives in
one `rec`), and mutual definitions by equations (the equations checked together, the emission Lean's
own `mutual … termination_by`). Unchanged: a non-structural cycle in a definition without a measure
stays refused.

## 4. The measure over a declared sort beyond sums

K4's measure accepted only arms that are nonnegative sums of the recursive sort's own calls and only
a single `Z` position. Two measured residues:

- a **`Max`-valued arm** (`Depth(leaf) = 0`, `Depth(node(l, x, r)) = 1 + Max(Depth(l), Depth(r))`) —
  the refusal says `ring`/`arith` do not read `Max`'s equation; the missing step is the
  nonnegativity and decrease of a definition's call through another definition's equations (here
  `Max`);
- a **tuple measure with a declared-sort position** (`decreasing (Size(t), n)`) — the emission writes
  the tuple as a `Nat` product and needs the nonnegativity theorem inside the pair's relation.

Generalize the decrease checker from "sums of its own calls" to "a `Z` expression over the
definition's equations whose nonnegativity and decrease follow by unfolding the definitions named in
it"; the emission stays `termination_by` of the `Nat` image. Both fixtures above check afterwards; the
two refusals that must stay are a non-measure (not a definition) and a call that does not decrease.

## 5. The record and the boundary

Each item reports landed / reduced / kept-refused with its measured effect (declarations deleted,
fixtures added, statements changed — a statement change only where the spelling unification of item 1
makes the keyword form the definition's own). The first-order boundary is unchanged and stays
refused: a term-family parameter (`f/1`), lambdas, `funext`, a function sort, quantification over a
function or a relation. `ledger rules` stays **38**; `primitives` 5; no axiom; `source: lean:`/
`from: lean:` none; audit 0 unbacked.

## Order and acceptance

**M1** one normal form per keyword/definition pair → **M2** the fold/`match` term → **M3** mutual
recursion (data and definitions) → **M4** the measure beyond sums → **M5** the record.

Every item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch,
and the item's effect measured — declarations removed or added, and each remaining refusal with its
exact statement and obstruction recorded in this file if it cannot land.

If an item is blocked: do not stop and do not pause — take the smaller form that lands green (the
fold term over the narrower case, the mutual block for data only), keep the refusal, and write the
statement it was meant to state, the obstruction, and the measurement into this file as the item's
record.

## M1 measured

**Landed.** Every keyword term whose definition is a term function now elaborates to that
definition's application whenever the definition is in scope: `crates/kernel/src/notations.rs` maps
`Term::Length` to `Call("Length", [x])` in both `term` and `shorthand_term` (as it already did for
`Nth`, `Append`, `Repeat` and the five set formers), `Env::notated` includes `Length`, and the Lean
translator writes the definition's spelling for a residual keyword `length` when `Length` is in
scope. `std/` files that write `length` now import `crate::data::seq::Length`, so keyword and
definition spellings normalize to one term in statements, definition arms, citation arguments and
comprehensions. The other keyword variants have no defining term function (`cond`, `gfold`,
`of_fn`, `filter`, `powers`, `product`, `the`), so their keyword forms stay; `Inter` is defined but
no file writes `&` with it in scope.

**Deletions.** Two declarations, both proved lemmas, both from `std/seq/mod.ledger` (the plan
named `std/data/seq.ledger`): `Length_nonneg_int` (Seq `Int`) and `length_nonneg_set` (Seq
`(Set A)`). Their 18 citations now name `Length_nonneg` in `std/data/seq.ledger`, which is already
stated in the definition spelling `0 < Length(l) || 0 = Length(l)` over `carrier A` and serves
every element sort. `Length_in_Nonneg` keeps its membership statement and cites `Length_nonneg`.

**Statement changes.** No surviving `std/` lemma changed its written statement or strength. The
only statement removals are `Length_nonneg_int` and `length_nonneg_set` (whose law is `Length_nonneg`'s
statement at the same sorts); all other edits are import lines and re-pointed citations.

**Counts (measured at `b5acc451`).** `ledger check std/main.ledger`: **1348** declarations, 0 refused
(was 1350). `ledger report std/main.ledger`: **1136** proved, 0 attributed (was 1138). `ledger rules`: **38**.
`ledger primitives`: **5**. `ledger check --audit std/main.ledger`: 0 unbacked. No `axiom`, no
`source: lean:` or `from: lean:`. Fixture `tests/generic/one_spelling.ledger` (4 declarations,
0 refused) mixes `length(append(xs, ys))` citing `Length_append`, `Length(Append(xs, ys))` citing
`append_length`, and keyword `nth` citing an `Nth` definition law; pinned by
`crates/cli/tests/instantiation.rs`. Emitted Lean keeps the same 60 modules and emits one
`Length_nonneg` theorem (no per-spelling copy); `certify std/main.ledger` and the certify Lean gate
are green.

## M2 measured

**Landed: the fold term `fold(s, e, x, acc, body)` over a declared container.** The smaller form was
chosen over a `match` term: it adds one keyword and one AST node, keeps a definition's equations as
the only eliminator, and writes the blocked statement directly as
`Size(rose(a, s)) = 1 + fold(s, 0, x, acc, Size(x) + acc)`. A container is recognised structurally
by `Data::fold_shape` (`crates/ast/src/decl.rs`): a declared sort with one parameter, a nullary base
constructor, and one step constructor with one payload field at the parameter and one recursive
field of the container at its own parameter; `Seq` is the built-in instance. The parser and qualifier
carry the binder over `x` and `acc`, and the kernel sorts the fold by checking the container, binding
`x` to `Seq`'s element (or a fresh variable for a declared container, pinned by the step) and `acc`
to the identity's sort, and requiring the step at the same sort. A recursive call on the fold's
entry inside the arm of a sort whose field carries the sort under a container is accepted by the
structural check (`function::check_arm` reads `Field::recursion_with`); no measure is added, so M4's
work stays separate. Reduction adds the two `Seq` clauses (`fold(nil)` is `e`, `fold(cons(t, xs))` is
the step at `t` and the fold of `xs`), and every walk, substitution, sort and canonical visitor
carries the node.

**Emission.** A `Seq` fold emits `List.foldr (fun x acc => body) e s`. A declared container emits a
structural helper `{C}_fold e f` beside its `inductive` (`Datatype.Bag_fold`), and in a definition
arm a local recursive `let rec` over the constructor, so Lean's termination checker accepts the
recursive call on an entry of the nested field; otherwise the helper is called. `certify
std/main.ledger` is green and the fixture's emitted module builds under the pin.

**Fixture and refusals.** `tests/data/nested_size.ledger` (8 declarations, 0 refused) states
`Size(rose(a, s)) = 1 + fold(...)` over `Rose`'s `Seq(Rose(A))` field, `Size_rose` and `Size_leaf`
by `eq_refl`, and `NestSize(Nest_nest(a, b)) = 1 + fold(...)` over the declared `Bag(Nest(A))`
field, with `Bag_fold` emitted; pinned by `crates/cli/tests/data.rs`, and for emission and Lean by
`crates/certify/tests/data.rs`. Four refusals are pinned in `tests/refusals/` and
`crates/cli/tests/refusals.rs`: `fold_over_int` and `fold_over_application` (`fold reads Int, and
Int is no declared container ...`), `fold_step_unbound` (`y is not in scope`) and
`fold_step_wrong_sort` (`fold takes an identity at Int and a step at Set<Int> ...`).

**Counts unchanged (measured at `6f6f78ab`).** `ledger check std/main.ledger`: **1348** declarations,
0 refused. `ledger report`: **1136** proved, 0 attributed. `rules`: **38**. `primitives`: **5**. Audit:
0 unbacked. No `axiom`, no `source: lean:`/`from: lean:`. K3/K4 refusals and fixtures are unchanged;
no `std/` file changed.


## M3 measured

**Landed: mutual `data` and mutual structural definitions.** The surface adds no keyword: a file's
`data` declarations whose fields cite one another form the strongly connected components of the
field-reference graph, and each component of more than one sort is one mutual block
(`crates/kernel/src/schedule.rs::mutual_data_groups`). The existing two-declaration fixture
`tests/refusals/data_mutual_recursion.ledger` became the accepted `tests/data/mutual_even_odd.ledger`
(`data Even = zero | succ(Odd)` and `data Odd = one | succ(Even)`); a one-way forward field reference
(`tests/refusals/data_field_forward_sort.ledger`) keeps its refusal. `Datatypes::mutual_group` and
`Datatypes::mutual_field` read the component and treat a field of another member as recursive for
`match` and structural descent. Each sort keeps its constructors, `data_inj`, `data_disjoint` and
per-sort `X_principle` (the other block motives constant at `True`); the emitter writes one Lean
`mutual inductive Even … inductive Odd … end`, the laws per sort, and the joint principle
`Even_Odd_principle {P0} {P1} : (∀ u, P0 u) ∧ (∀ u, P1 u)` built from `Even.rec` and `Odd.rec` at both
motives. `crates/cli/tests/data.rs` pins the fixture's 12 checked / 0 refused; `crates/certify/tests/data.rs`
pins its emission and builds the module under the Lean pin.

**Mutual definitions.** `def` declarations that call one another form the strongly
connected components of the call graph among `Decl::Function` (`mutual_function_groups`); the schedule
no longer refuses a function-only cycle. `declare_function_group` registers the block together, and
`function::check_arm` reads a call to a peer only when its called matched argument is a recursive field
of the caller's matched clause (own sort or another mutual `data` member). The emitter wraps the
block in Lean's `mutual … end`; structural mutual recursion builds without `termination_by`. The
fixture's `CountEven`/`CountOdd` recurse through each other on the mutual fields, and their equation
lemmas check by `eq_refl`. `tests/refusals/function_mutual_non_structural.ledger` stays refused,
pinned at ``BadA's mutual call `BadB(n)` is not on a field of Nat: a mutual call descends BadB's
matched field, and n is not one; succ's recursive field is m``; `tests/refusals/cycle.ledger` keeps
its non-function cycle refusal. A mutual block that states a `decreasing` measure is refused with
``… states a decreasing measure in a mutual block, and a mutual block's recursion descends a
constructor field`` (`tests/refusals/function_mutual_measure.ledger`): the existing measure prover
checks one definition's own calls, and no mutual termination prover was built. The fixture's 12
declarations check; Lean builds the mutual inductions, joint principle, mutual definitions and
equation lemmas.

**Counts unchanged (measured at `52a8a402`).** `ledger check std/main.ledger`: **1348** declarations,
0 refused. `ledger report`: **1136** proved, 0 attributed. `rules`: **38**. `primitives`: **5**. Audit:
0 unbacked. No `axiom`, no `source: lean:`/`from: lean:`. `certify std/main.ledger` and the certify
Lean gate are green. No `std/` file changed.

## M4 measured

**Landed: both residues.** The size checker no longer requires an arm to be a sum of the definition's
own recursive calls. `SizeShape` still recognises structurally a definition of one parameter at a
declared sort into `Z`, but an arm is accepted whenever it is a `Z` expression over literals, the
arm's fields, calls on its own recursive fields, arithmetic, and conditionals left by unfolding the
defining macros named in the arm, and the kernel can prove the arm nonnegative from those equations.
The kernel unfolds the definition at the arm and at each call, names residual sizes as arithmetic
variables, splits each conditional, adds the branch condition and the residual sizes' nonnegativity,
and closes the body and the decrease through `ring`/`arith`; nothing is keyed on a name. So
`Depth(node(l, x, r)) = 1 + Max(Depth(l), Depth(r))` is read after `Max`'s equation unfolds to
`cond(Depth(r) < Depth(l), Depth(l), Depth(r))`, and a recursion measured by `Depth(t)` checks. No
new `std/` declaration is needed: the needed `Max` bounds are the two branches the checker reads
structurally, and the fixture also states and proves the three laws with the existing rules and no
axiom.

**Tuple measure with a declared-sort position.** `decreasing (Size(t), n)` now checks: each position
that is a declared-sort size is unfolded through its definition's equations and its residual sizes'
nonnegativity with the same arithmetic, the positions are compared lexicographically with earlier
equalities assumed for later positions, and `Cut`'s second call uses the `0 < n` guard to put `n - 1`
below `n`. Emission writes the tuple as Lean's `Nat` product with the size's `.toNat`:
`termination_by ((Size t).toNat, (n).toNat)`, and `decreasing_by` adds the size's nonnegativity inside
the tuple obligation (`(simp_wf; dsimp only [Size]; ((try split_ifs) <;> (first | ledger_sizes
Size_nonneg | omega)))`). `<Size>_nonneg` is emitted for conditional arms too (`split_ifs <;> omega`),
and `ledger_sizes` closes either the arithmetic or the `Int.toNat_lt_toNat` rewrite.

**Fixture and refusals.** `tests/data/size_measure.ledger` is extended with `Deep` (measured by
`Depth(t)`), `Cut` (measured by `(Size(t), n)`), the equation lemmas `Deep_leaf`, `Deep_node`,
`Cut_leaf`, and the three `Max` laws `Max_left`, `Max_right`, `Max_nonneg` proved with the existing
rules; its check line is `12 checked, 0 refused`, pinned by the existing CLI measure tests in
`crates/cli/tests/functions.rs` and the emission and Lean-build tests in `crates/certify/tests/data.rs`.
The four K4 refusals stay pinned unchanged (`function_size_not_a_definition`,
`function_size_not_decreasing`, `function_size_wrong_sort`, `function_size_undecided`), and a fifth
pins a missing fact: `tests/refusals/function_size_arm_missing_fact.ledger` has `Sneak(a,b) =
cond(b < a, a, b - 2)`, whose arm `1 + Sneak(Depth(l), Depth(r))` is refused with `… the kernel cannot prove the body
nonnegative from the equations it unfolds and the nonnegativity of its recursive calls`; the refusal
names the missing fact `0 <= 1 + cond(Depth(r) < Depth(l), Depth(l), Depth(r) - 2)`. The import pass
also binds definitions and functions in dependency order, so a file may import a function whose arm
names a `def` macro (as `Depth` names `Max`).

**Counts unchanged (measured at `fcc9047d`).** `ledger check std/main.ledger`: **1348** declarations,
0 refused. `ledger report`: **1136** proved, 0 attributed. `rules`: **38**. `primitives`: **5**. Audit:
0 unbacked. No `axiom`, no `source: lean:`/`from: lean:`. No `std/` file changed; `certify
std/main.ledger` and the certify Lean gate are green.

## Final tally

> Historical: this is the tally at the end of this plan (`fcc9047d`), not the tip. The current record
> is `docs/plan/expressiveness-next6.md` §Final tally, whose N3 supersedes M3's blocked mutual
> measure and removed refusal fixture.

Measured at the tip, `fcc9047d` plus this docs-only record (M5 changes no `std/` file and adds no
rule, primitive or Lean emission path): `ledger check std/main.ledger` is **1348** declarations, 0
refused; `ledger report std/main.ledger` ends `tree: 1136 proved, 0 attributed`; `ledger rules` lists
**38**; `ledger primitives` lists **5**; `ledger check --audit std/main.ledger` has **0** unbacked; no
`axiom`, no `source: lean:` and no `from: lean:`.

### The five items

| item | state | measured effect |
| --- | --- | --- |
| M1 | landed | one normal form per keyword/definition pair: `Term::Length` elaborates to `Call("Length", …)` in `term` and `shorthand_term`, and a residual keyword spelling emits as the definition's spelling. `Length_nonneg_int` and `length_nonneg_set` deleted from `std/seq/mod.ledger`; their 18 citations re-pointed to `Length_nonneg` in `std/data/seq.ledger`. `Length_in_Nonneg` keeps its membership statement and cites `Length_nonneg`; no surviving `std/` statement changed. Fixture `tests/generic/one_spelling.ledger` (4 checked, 0 refused) |
| M2 | landed | the fold term `fold(s, e, x, acc, body)`, the smaller form chosen over a `match` term: a `Seq` fold emits `List.foldr (fun x acc => body) e s`, and a declared container emits the structural helper `Datatype.<C>_fold` beside its inductive and a local recursive `let rec` in a definition arm. Fixture `tests/data/nested_size.ledger` (8 checked, 0 refused); refusals `fold_over_int`, `fold_over_application`, `fold_step_unbound`, `fold_step_wrong_sort` |
| M3 | landed for mutual `data` and structural mutual definitions | mutual `data` SCCs emit one Lean `mutual inductive` block, per-sort laws and the joint principle `Even_Odd_principle`; mutual structural definitions emit Lean's `mutual … end` with no `termination_by`. Converted refusal `tests/refusals/data_mutual_recursion.ledger` to `tests/data/mutual_even_odd.ledger` (12 checked, 0 refused); new pinned refusal `tests/refusals/function_mutual_non_structural.ledger`. Blocked and still refused: a mutual block whose definitions state a `decreasing` measure, such as `def A(n : Nat, k : Int) : Int decreasing k = match n with | zero => 0 | succ(m) => B(m, k - 1)` beside `def B(n : Nat, k : Int) : Int decreasing k = match n with | zero => 0 | succ(m) => A(m, k - 1)`, refused with `A states a decreasing measure in a mutual block, and a mutual block's recursion descends a constructor field` because the measure prover checks one definition's own calls and no mutual termination prover was built (`tests/refusals/function_mutual_measure.ledger`) |
| M4 | landed | accepted arms are `Z` expressions over literals, fields, calls on the recursive fields, arithmetic, and conditionals left by unfolding the macros named in the arm (`Max` in `Depth`), with nonnegativity and decrease proved from the unfolded equations; a tuple measure may carry a declared-sort size position, compared lexicographically. Emission keeps `termination_by` of the `Nat` image — `(Size t).toNat` or `((Size t).toNat, (n).toNat)` — beside `<Size>_nonneg` (`split_ifs <;> omega` for a conditional arm) and `ledger_sizes` in `decreasing_by`. Fixture `tests/data/size_measure.ledger` (12 checked, 0 refused, including `Max_left`, `Max_right`, `Max_nonneg`); four K4 refusals unchanged and `function_size_arm_missing_fact` added |
| M5 | landed | this record: doc-only reconciliation of the counts, the earlier stage labels and the boundary fixtures; no declaration, rule or primitive moved |

The arithmetic: **1350 − 2 = 1348** declarations and **1138 − 2 = 1136** proved, the two removed
being the proved lemmas `Length_nonneg_int` and `length_nonneg_set`; `0` attributed and `0`
unbacked. Rules stay **38**: M1 normalizes a keyword to an existing definition, M2 adds a term with
reductions rather than a rule, M3 admits mutual declarations and definitions under the existing
data rules and structural check, M4 broadens the existing measure checker, and M5 only records; no
item retires a rule, and the previous plan had already emptied the pool of rules a definition can
retire. Primitives stay **5**.

### The first-order boundary

Unchanged and still refused: a term-family parameter (`f/1`), a lambda term, a function sort,
`funext`, and quantification over a function or a relation. The pinned fixtures exist and refuse:
`tests/refusals/boundary_term_family.ledger` (`f is not a set`),
`tests/refusals/boundary_funext.ledger` (`funext is not a lemma`),
`tests/refusals/boundary_quantified_function.ledger` and
`tests/refusals/boundary_quantified_relation.ledger` (`<name> is a Int, not a statement`); the
lambda term and function sort are pinned by `the_first_order_boundary_has_no_surface_form` in
`crates/cli/tests/refusals.rs`, which requires parser rejection `a declaration was expected`.
