# What is left of first-order expressiveness, after 38 rules

> Historical tally: the counts in this file are those at the end of next4 (1350 declarations, 1138
> proved, 38 rules), superseded by `docs/plan/expressiveness-next5.md` §Final tally (1348
> declarations, 1136 proved, 38 rules).

The rule list is **38**, and the pool of rules that a definition can retire is now empty. Of the 38,
36 are the logical core and the declarations' own elimination forms, and the other two —
`comprehend_in`, `comprehend_out` — are the base a definition is built on, so they cannot become
definitions in turn:

| class | n |
| --- | --- |
| logic: the sixteen inference rules | 16 |
| logic: `classical`, `suppose`, `intro`, `witness` | 4 |
| equality and extensionality: `eq_refl`, `eq_subst`, `set_ext`, `duality` | 4 |
| `z_in` | 1 |
| the four primitive rules: `arith`, `rat_arith`, `ring`, `well_ordering` (`nlinarith` is a primitive with no rule) | 4 |
| the description: `the_intro` | 1 |
| the comprehension: `comprehend_in`, `comprehend_out` | 2 |
| the declaration principles (`data_*`, `relation_induction`, `well_founded_induction`, `quotient_lift`) | 6 |

So the next plan is not about shrinking the rule list. It is about the limitations the last three
plans measured and had to route around; each of them is a place where the language cannot state
something a first-order development states routinely. The items below are ordered by how much of
`std/` they currently distort.

## 1. A declaration serves one instantiation (the carrier is rigid)

A `carrier A` or a `data X(A)` names **one** abstract sort, and no citation instantiates it at
another. The measurements:

- `Length_append(l = xs, m = ys)` at `Seq (Set Int)` is refused — `its signature says Seq<A>`;
- `Filter(S : Set A, xs : Seq A, ys : Seq A)` cannot serve both `Seq (Set Int)` (in
  `std/seq/mod.ledger`) and `Seq (Set (Set Int))` (in `std/set/cardinality.ledger`), so
  `std/data/filter.ledger` carries a second, higher-sort copy of every helper lemma, and
  `Filtered` is written at cardinality's sort only;
- a relation column written at `Set A` refuses an argument at `Set (Set Int)`.

The `W` universe parameter the set-term definitions carried (`Power_set(A, W)`, `Empty_set(W)`) was
the workaround this limitation forced on J1; those parameters existed for no other reason and are
dropped by the K1 work below. The fix is a
**polymorphic declaration**: the carrier (and any column sort written over it) is instantiated at the
*caller's* sort at each citation, with the kernel recording the instantiation and the emitter writing
one Lean polymorphic theorem (Lean's own universes already do this). Expected effect: the duplicate
`Filter_*`/`Length_*` copies and the `In_power_set_{Z,ZZ,ZZZ,Seq}`-style helpers become unused and
are deleted — a declaration-count reduction measured as part of the item — and the definitions drop
their `W` parameters.

## 2. A relation's column at a sort *family*

The same limitation seen from the relation side: `Set(A)` as a column sort is one sort, not the
family `Set(__)` applied to each instantiation. Item 1 generalizes to columns; this item is the part
that must be checked separately, because a column's sort appears in the relation's clauses and in
every `relation_induction` motive, so instantiation has to be threaded through the induction, not just
through the citation.

## 3. Nested (non-self) recursion in a `data` declaration

`data Rose(A) = rose(A, Seq(Rose(A)))` is refused today: the recursive field must be the declared
sort at the declaration's own parameters. Nested recursion through a declared container is standard
first-order and Lean's `inductive` accepts it directly, so the work is the elimination form: the
`Rose.rec` motive must handle the container (`P` for all of a `Seq (Rose A)` by the container's own
induction), which the generator currently states only for a self-recursive field. Refusals keep:
mutual recursion, indexed families, unsorted or forward fields.

## 4. A measure into a declared sort

`decreasing (m, n)` walks `Z` positions lexicographically, and `decreasing R well-founded by W` takes
a stated relation with a proved minimality lemma. Missing: a measure **into a declared sort** —
`decreasing Size(t)`, where `Size : X → Z` is a definition and the kernel closes
`Size(call_arg) < Size(arm_matched)` by unfolding `Size`'s equations — which is what most structural
recursions in `std/` currently express by matching the sort's constructors. It is the natural
generalization of the tuple measure and needs no termination prover: the decrease is an arithmetic
fact on `Z` positions after unfolding a named definition.

## 5. What is refused by first-order itself, and stays refused

A **term-family parameter** (`f/1 : Int → A`, the `of_fn` blocker from the previous plan) is a
function as an object: the parameter is substituted only where a citation supplies its holes, so it
cannot carry a family, and giving it a function sort would put the language beyond first order. The
same boundary keeps out lambdas, `funext`, quantification over a function or a relation, and a
function sort. These are recorded as the language's boundary, not as pending work.

## Order and acceptance

**K1** polymorphic declarations (item 1) → **K2** polymorphic columns and the relation induction
(item 2) → **K3** nested `data` (item 3) → **K4** the declared-sort measure (item 4) → **K5** the
record (item 5's boundary and the measured effect of each item).

For every item: no `axiom`, no `source: lean:`/`from: lean:`, `primitives` 5, first-order; no
statement weakened; a new fixture for the form and a pinned refusal for what stays refused; the
emission builds in Lean (the release gate, since these items move the emitter and the generator); and
the item's effect measured — declarations removed, helper copies deleted, `ledger rules` unchanged at
38 unless a rule genuinely becomes a definition (a rule does not retire here by weakening anything).
Counts in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equal the binary at the tip of this
revision.

If an item is blocked: record the exact statement it was meant to state and the obstruction in this
file, land the rest of the item's train, and keep the language's behaviour unchanged where it cannot
be made sound.

## K1 measured

Measured at commit `fd2ed416` (the left-hand counts are the tree before it).

**Landed: the kernel instantiates a declaration's carrier at the caller's sort.** A signature whose
sorts name a carrier a declaration binds is a scheme, and a citation supplies the sort the carrier
stands for at that use: the declared sorts are matched against the sorts the arguments are found at
(`function::match_formal`, the reading a definition's formals already took), the parameter is bound to
the sort that match fixes, and the statement is read back there — `scheme.rs` replaces the occurrence
by the sort's set constant, so `x in A` at `A := Set Int` is `x in power_set(Z)` and `Seq(A)` is
`Seq (Set Int)`. The scheme is computed once at registration (`Env::sort_parameters`), so a citation
walks no signature it does not instantiate, and the suite's wall time is unchanged (529 tests, 113 s).
The instantiation covers lemma citations, relation clause facts, relation applications, predicates,
symbols, and a definition's result; a citation whose arguments fix no sort for a parameter is refused
naming it, and an argument whose sort contradicts what an earlier one fixed is refused naming the
parameter, the sort it is declared at and the sort supplied. The new fixtures are
`tests/generic/instantiations.ledger` (`Cons_eq` and the relation `Twin` cited at `Seq (Set Int)` and
at `Seq (Set (Set Int))`, and both in one proof), pinned by `crates/cli/tests/instantiation.rs`, with
three refusals in `tests/refusals/instantiation_{contradicts,undetermined,elimination}.ledger`. The
emitted Lean is one theorem over `{α : Type}` per declaration, so both citations apply the one
theorem; the certify gate builds it.

The fixture writes no carrier *set* (`x in A`), and that is measured: `x in A` instantiates to the
sort's constant, which the emitter writes as the set-builder `{S | S ∈ Set.univ ∧ ∀ x ∈ S, x ∈
Set.univ}` at the caller and as `(Set.univ : Set α)` at the callee. The two denote one set and are
not definitionally equal, so Lean refuses the call — `tests/generic/instantiations_carrier_set.ledger`
checks and `a_carrier_set_in_a_statement_is_the_kernels_alone` pins that `certify` refuses it. One
rendering for a sort's universe is what closes it, and it is a decision's own statement, not this
instantiation's.

**Deleted: `In_power_set_{Z,ZZ,ZZZ,Seq}`** (`std/set/terms.ledger`), four declarations, whose 31
citations were each the step `z_in` itself and now say so. Counts: 1354 → **1350** declarations,
`report` 1146 → **1142** proved, `rules` 38, `primitives` 5, audit 0 unbacked.

**Pinned: the library's `Length_append` at two element sorts.**
`tests/generic/length_two_sorts.ledger` imports `crate::data::seq::{Append,Length,Length_append}` and
cites the installed library's law at `Seq (Set Int)` and at `Seq (Set (Set Int))`, separately and in
one proof (`Length_append_twice`), each statement spelled
`Length(Append(xs, ys)) = Length(xs) + Length(ys)` — the spelling the lemma's own statement uses —
3 checked, 0 refused. Pinned by `crates/cli/tests/instantiation.rs`
(`one_length_law_serves_two_element_sorts` for the check, `one_length_theorem_serves_both_element_sorts`
for the one-emitted-theorem-shape) and by `crates/certify/tests/data.rs`
(`the_two_sort_length_law_builds_in_lean`) for the Lean build.

**Not landed, and why.**

* `std/data/filter.ledger`'s helper copies and the `Filter` description at one sort. The relation's
  columns are a scheme now, and so are its clause facts — `Twin_step`, `Twin_base` cite at two sorts
  in the fixture — but `relation_induction` is not: the elimination states each clause's motive at
  the sorts the declaration writes (`relation.rs::step` and `rules/relation.rs`), so a relation whose
  columns are a scheme is refused there, naming the parameter. Threading the instantiation through
  the elimination is item 2 (K2), and until it lands `Filter` cannot be eliminated at a second sort,
  so the per-sort helper copies stay. The refusal is pinned as
  ``the given for Twin's clause 0 is `all S in power_set(power_set(Z)): nil = nil => nil = nil`, and
  the step says `all S in power_set(power_set(A)): nil = nil => nil = nil``.
  K2 landed this — `## K2 measured` — and the copies it kept are gone; the bullet is K1's state.
* The `W` universe parameter on the five set formers was not the carrier rigidity and no
  instantiation removed it: the notation supplied `Universe(<the whole keyword term>)` because a
  definition could not name the universe of its own sort. That was undone: each former now writes
  its own keyword form as the comprehension witness — `Power_set(A) = {S in Set(power_set(A)): all x
  in S: x in A}`, `Union(A, B) = {x in Set(A | B): x in A || x in B}`, `S_union(S) = {x in
  Set(s_union(S)): some A in S: x in A}`, `Pair_set(A, B) = {p in Set(pair_set(A, B)): some a in A:
  some b in B: p = pair(a, b)}`, `Empty_set = {e in Set({}): false}`. The witnesses are the raw
  keyword terms, never the definition names, and `canonical_witness` reads the substituted calls back
  to them, so no cycle remains. All five definitions drop `W`, the notation supplies no universe, and
  no first-order shape of the universe is refused.
* `Length_nonneg` serves `Seq (Set Int)` and `Seq (Set (Set Int))` already, but its per-sort copies
  (`Length_nonneg_set`, `Length_nonneg_int`, `length_nonneg_set`, `Length_nonneg_sets`,
  `Length_nonneg_set_at`) cannot go with it: `length(x)` and `Length(x)` are two normal forms — the
  keyword is `Term::Length` and the definition is `Call("Length", …)` — and the per-sort copies state
  the law in the keyword's spelling, so a citation of the definition's lemma lands on the other form.
  One spelling for one statement is a notation change (as `nth`/`append`/`repeat` already elaborate to
  their definitions), not an instantiation one, and it moves every file that states a length.

## K2 measured

Measured at commit `ea4b0aba` (the left-hand counts are the tree before it).

**Landed: a relation's elimination runs at the instantiated sort.** `relation_induction` no longer
refuses a scheme. It matches each declared column sort against the element sort the conclusion's
`all` binds (`Facts::instantiation`, one `match_formal` per column in a copy of the sorts) and reads
the clause givens there: `Relations::step` takes the instantiation, binds each clause variable at
`instantiation.name(sort)` and reads each written premise at it, so the motive, the clause's
hypotheses and every recursive premise are the clause at the caller's sorts. The emitted Lean is the
declaration's own `Filter.rec` applied at the caller's `α` — the motive is the conclusion's, which the
caller states — so no second theorem is written and no name is minted. One gap this exposed and closed:
a relation argument whose sort was still open took the *written* column sort with the parameter name
in it (`Seq (Set A)`), not the instantiation; `function::match_formal` now substitutes a formal whose
parameters an earlier argument fixed before unifying it, and `std/set/cardinality.ledger`'s
`nth(Filtered(Sub_enum(xs), B), k) in B` — the case that found it — reads `Set (Set Int)` again.

`std/data/described.ledger`'s `Filter`, `Filter_nil`, `Filter_case`, `Filter_unique`, `Filter_total`,
`Filtered`, `Filter_described` and `Filtered_{nil,keep,drop}` and `std/data/filter.ledger`'s
`Filter_in`, `Filter_out` and `Filter_distinct` are each one declaration now, written over
`carrier A`'s one set: `S : Set (Set A)`, `xs : Seq (Set A)`, `x : Set A`. `A := Int` is
`Seq (Set Int)` and `A := Set Int` is `Seq (Set (Set Int))`, so each serves both. The element is a
*set* one level above the carrier and not the carrier itself, and that is forced: `nth`'s read past
the end needs a default value and the kernel refuses `nth` at a carrier (`a carrier and `Any` are
`axioms`, so `nth` at one has no default`), so the filter's element sort has to be a set sort at every
instantiation. `Filter_distinct`'s statement is not sort-specific: distinctness is the filter's, at
the element sort the citation fixes.

**Deleted: 6 declarations.** `std/data/filter.ledger`'s `Length_nonneg_sets`,
`Distinct_cons_head_set`, `Distinct_cons_tail_set` and `Distinct_cons_set` — the higher-sort copies —
`std/algebra/power.ledger`'s `Length_nonneg_set_at`, a second copy of `length_nonneg_set` at the
same sort, and `std/seq/mod.ledger`'s `Length_nonneg_set`, the same statement a third time in the
`all` form. Their 9 citations now name the one statement: `length_nonneg_set`,
`Distinct_cons_head`, `Distinct_cons_tail` and `Distinct_cons`, of which the first three are now
written over `carrier A` (`Set (Set A)`) with `Length_in_Nonneg`, `Range_cons_zero` and
`Range_cons_succ` beside them, and `Distinct_cons` is written with untyped parameters, so it serves
`Seq Int` and `Seq (Set A)` alike. `std/seq/mod.ledger`, `std/data/described.ledger` and
`std/data/filter.ledger` each declare `carrier A` for the binder terms (`all a in power_set(A)`), which
declares no type. Counts: 1350 → **1347** declarations (`check`'s per-file sum; 6 proved lemmas gone,
3 `carrier A` lines added), `report` 1142 → **1136** proved, `rules` 38, `primitives` 5, audit 0
unbacked, `certify std/main.ledger` green.

The fixtures are `tests/generic/instantiations.ledger`'s `Twin_nil_int`/`Twin_nil_set` (the elimination
of `Twin` at both sorts, one given per clause at each), `tests/generic/filter_two_sorts.ledger` — one
std-installed tree citing `Filtered`, `Filter_in`, `Filter_out`, `Filter_distinct` and the
elimination at `Seq (Set Int)` and at `Seq (Set (Set Int))` — pinned by
`crates/cli/tests/instantiation.rs` and, for the emitted Lean, by
`crates/certify/tests/data.rs::the_two_sort_filter_elimination_builds_in_lean` (exit 0 on the pin),
and `tests/refusals/instantiation_elimination.ledger`, a clause given written at the declaration's
own sorts, refused with both readings named.

**Not landed at K2, then landed with K1's follow-up.** The `W` universe parameter on the five set
formers is gone: each definition draws the comprehension base from its own keyword form's `Set(...)`
witness, and `canonical_witness` reads substituted calls back to that keyword form without naming the
definition. No definition keeps a universe parameter, the notation supplies none, and all five keep
their statements and emitted Lean.
`Length_nonneg`'s per-sort copies stay for K1's noted reason (`length(x)` and `Length(x)` are two
normal forms), except `Length_nonneg_sets`, `Length_nonneg_set_at` and `Length_nonneg_set`, which
went because `length_nonneg_set` states the keyword's spelling once over `carrier A`.

## K3 measured

Measured at commit `ba9eece5`; the declared-container extension below is on top of it at the same
counts.

**Landed: a field of a `data` declaration may carry the declared sort under sequence steps, at any
depth.** `ast::SortName` gained `Applied(Name, Vec<SortName>)` — a declared sort at the sorts it is
written at — which is the node a nested occurrence is: `data Rose(A) = leaf(A) | rose(A,
Seq(Rose(A)))` writes the field's sort as `Seq` of `Rose` at `A`, and `data Deep(A) = deep(A, Seq (Seq
(Deep(A))))` writes two steps. The parser reads a declared sort applied in a sort position and a
field's own application `Tree(A)` folds back into the one shape the declaration, the schedule and the
emitter already read, so nothing else changed shape. The container is recognised structurally — a
`Seq` node — and `Field::recursion` returns the chain of container sorts from the field inward with the
arguments the occurrence is written at; nothing keys on a name.

The step's hypothesis is the container's own induction. A sequence's entries are no set this logic has
a membership for: `x in f1` at `f1 : Seq (Rose A)` is refused (`Seq<Rose> is not Set<?2>`), and `nth`
at a declared sort is refused for want of a default (`nth reads an element of Rose, and Lean has no
Inhabited Rose instance`). The hypothesis is therefore the filtered container being the container —
`filter(f1, x, P(x)) = f1` — and one step out the binder is the inner level's statement,
`filter(f1, u, filter(u, x, P(x)) = u) = f1`. `rules/data.rs::entries` builds it from the chain, so the
formula nests to any depth and no function or relation is quantified over.

The emission is Lean's own nested `inductive`, whose recursor takes one auxiliary motive per container
level: `Rose_principle` is `Rose.rec` at `motive_1 := P` and each auxiliary motive "every entry
satisfies `P`", and the two list givens it demands are proved from the constructor cases
(`List.filter_cons_of_pos` and the given). `emit/mod.rs::auxiliaries` orders them outermost first and
once per sort, which is the order Lean generates for `Seq` of `Seq` and for two constructors sharing a
container. `Deep_principle` at two steps emits two motives. One prelude change was needed for the
citation side: `Ledger.filter` took `[DecidablePred p]`, so a statement written at a concrete predicate
and the same statement at the theorem's motive variable did not unify — two `Decidable` instances are
not definitionally equal. `filter` now takes the classical decidability inside its body and no
argument, which also let `filter_iff` and `distinct_filter` drop their instance binder.

**Counts unchanged: 1347 declarations, `report` 1136 proved, `rules` 38, `primitives` 5, audit 0
unbacked, `certify std/main.ledger` green.** The fixture is `tests/data/nested_rose.ledger` — the two
declarations, `Rose_leaf_or_rose` by the principle, `Rose_leaf_injective` by `data_inj`,
`Rose_leaf_rose_apart` by `data_disjoint`, `Deep_deep_exists` by the two-step principle, `def Count`
over the container and `def Crown` over the sort — pinned by
`crates/cli/tests/data.rs::a_declaration_under_a_sequence_step_checks_with_its_laws` (12 checked, 0
refused) and by `crates/certify/tests/data.rs` for the module and for Lean. A given that omits the
container's hypothesis is refused with both readings named
(`the_nested_step_refuses_a_given_without_the_container_s_hypothesis`).

**Landed: a field of a `data` declaration may also carry the declared sort under a declared
container, at any depth.** A container is a declared `data` sort with one parameter applied to the
occurrence (`data Bag(A) = empty | add(A, Bag(A))` in `data Nest(A) = nest(A, Bag(Nest(A)))`), and the
recognition is structural: any declared one-parameter data sort applied to the recursive sort, no name
keyed on. `Field::recursion` reads the same chain for a `Seq` step or a declared container, so mixed
and repeated steps work; a container with no recursive clause (`data Wrap(A) = wrap(A)`) is the same
uniform closure at one clause, not a special case.

The step's hypothesis at a declared container is the container's own induction: every entry of the
field satisfies the motive, stated as the least set its constructors generate under that predicate —
`all S in power_set(C): (closed_C(P, S) => f in S)`, where `closed_C` says every constructor whose
entry fields satisfy `P` and whose recursive container fields lie in `S` is in `S`. That is
first-order here because `Set` is an object sort (no recursive predicate and no new declaration), and
it is exactly the auxiliary motive Lean's nested `inductive` recursor asks for. The kernel's
`data_induction` builds the hypothesis for the outer sort through `rules/data.rs::entries`; the
emitter writes the same formula for the outer theorem and proves each container constructor's minor
premise from its induction step (`emit/mod.rs::container_given`). A declared container with a
nonrecursive field through the recursive sort is accepted the same way, and `Seq` keeps its filtered
container formula.

**Counts unchanged: 1347 declarations, `report` 1136 proved, `rules` 38, `primitives` 5, audit 0
unbacked, `certify std/main.ledger` green.** The new fixtures are `tests/data/nested_bag.ledger` —
`Bag`/`Nest` for the recursive container, `Wrap`/`Stick` for the finite one, with `Nest_nest_exists`
and `Stick_stick_exists` by the outer principle (6 checked, 0 refused), pinned by
`crates/cli/tests/data.rs::a_declaration_under_a_declared_container_checks_with_its_laws` and by
`crates/certify/tests/data.rs` for the emitted auxiliary motive and for the Lean build. The
`Seq`-step fixture `tests/data/nested_rose.ledger` and its pins did not move.

**Refusals, each pinned.** Mutual recursion (`a1`/`b1`), an indexed family (`Pair(B, A)`), an unsorted
field, a forward field, a recursive field at other parameters and a parameter applied to names were
already refused and their messages did not move. Two are new: `data Bad(A) = bad(Set(Bad(A)))` is
refused with `Set Bad(A) is no container the elimination descends into: a nested field is the declared
sort under `Seq` steps or a declared one-parameter data container`, and a declared sort that is not
such a container — `data Pair(A, B) = pair(A, B)` applied in `data Bad(A) = bad(Pair(Bad(A)))` — is
refused with the same reading naming `Pair` as no declared container. `tests/refusals/data_field_set.ledger`
and `tests/refusals/data_field_non_container.ledger` are the fixtures.

**Not landed, and why.**

* **A definition over the sort that folds the container**, the plan's `Size(Rose(A)) : Z` with
  `Size(rose(a, s)) = 1 + Σ_{x ∈ s} Size(x)`. An arm's body is a term and this language's terms hold
  no `match`, so the fold cannot be written inside the arm; writing it as a second definition over
  `Seq (Rose(A))` that cites `Size` makes the two mutually recursive, which the schedule refuses
  (`Size refers to itself through another declaration`). The structural rule accepts a recursive call
  on a field of the matched value, and a nested field is a `Seq (Rose(A))`, not a `Rose(A)`. What the
  language states today is the measurement the fixture carries: `def Count(xs : Seq Rose) : Int`
  descends the container's entries and `def Crown(r : Rose(A)) : A` reads the sort, and the two are
  not one function. Landing `Size` needs either a `match` term or mutual recursion between
  definitions, neither of which K3's declaration form asks for.

## K4 measured

Measured at commit `18557943` (the left-hand counts are the tree before it).

**Landed: a measure that is a definition of the declaration's own sort.** `decreasing Size(t)` names a
definition of the matched sort into `Z`, and the recursion is accepted when the kernel closes
`Size(call_arg) < Size(arm_matched)` from that definition's equations. The shape a measure must have is
structural, not a name: one parameter at a declared sort, result `Z`, one arm per clause of the sort,
and every arm a *size* — a literal at least zero, a call on one of the arm's recursive fields, or a sum
of them (`function::Functions::size_shape`, `function::nonnegative`). The kernel then unfolds
(`env.normalize_term`, which is `Functions::rewrite`'s equations) at the arm's value and at each call,
names each size the equations left as a variable of the arithmetic (`function::Positions`), states the
nonnegativity of every one of them — sound because the arms' shape makes the definition nonnegative
everywhere — and hands `Size(call) < Size(arm)` to the existing `ring`/`arith` path. So `Size`'s
equations are the decrease's premise and nothing is assumed: `Size(l) < 1 + Size(l) + Size(r)` is a
linear fact over the positions `Size(l)` and `Size(r)`, the second of which the arms' shape bounds
below.

**The emission is `termination_by (Size t).toNat`.** `Z` under `<` is not well-founded (an infinite
descent exists), so Lean has no `WellFoundedRelation` for the integers and the measure is the size's
`Nat` side. The step from one to the other is the theorem `<Size>_nonneg` the emitter writes beside the
definition's equations, in the module that declares them — `induction` on the sort with each arm's
nonnegative sum closed by `omega` — and `decreasing_by all_goals (first | omega | (dsimp only [Size];
ledger_sizes Size_nonneg))`, where the prelude's `ledger_sizes` tactic states the nonnegativity of every
size the goal reads and hands the arithmetic to `omega`. The measure crosses modules: the citing file
reads `<module>.Size` and `<module>.Size_nonneg`, and the emitter's cited-set prepass is what makes the
theorem stand beside the right `def`. A declared-sort measure's equations are Lean's own
(`simp only [Name]`), not the integer's four `_eq_` theorems, so the emitter's `measured` and
`equations` lists are split by the matched clause's sort: an integer measure emits the four theorems,
a declared-sort measure emits its own name into the `simp` set.

**The worked example is `std/data/tree.ledger`'s `Leaves`**, a recursion over `Tree` measured by the
`Size` definition above it; `Size`'s nonnegativity and `Leaves`'s two equations are emitted, and
`certify std/main.ledger` builds. The fixture is `tests/data/size_measure.ledger`: `Count` over
`Tree(A)` and `Count_set` over `Tree (Set (Set Int))` — the same `Size` line at two instantiations,
which the carrier work of K1 makes possible — pinned by
`crates/cli/tests/functions.rs::a_measure_into_a_declared_sort_checks_from_a_definitions_equations` and
`..._emits_termination_by_the_definition`, and by `crates/certify/tests/data.rs`'s
`a_declared_sort_measure_emits_its_nonnegativity_beside_its_definition` and
`the_declared_sort_measure_builds_in_lean`.

**Refusals, each pinned.** Four, in `tests/refusals/` and `crates/cli/tests/refusals.rs`:
`function_size_not_a_definition.ledger` — `Bad's measure `Two(t)` names `Two`, and `Two` is a lemma: a
measure into a declared sort is a definition of that sort into `Z`, whose equations the kernel unfolds`;
`function_size_not_decreasing.ledger` — `... does not decrease the measure `Spine(t)`: the kernel
unfolds `Spine` at the call and at the arm, reads the sizes its equations leave as the arithmetic's own
variables, and cannot prove that `Spine(r)` is below `Spine(l) ...`; `function_size_wrong_sort.ledger` —
`Bad's measure `SizeL(t)` reads `t`, at Tree, and `SizeL` is defined on List: a measure into a declared
sort is a definition of the sort it measures`; `function_size_undecided.ledger` — `Bad's call `Bad(u,
l)` reads `Size(u)`, and `Size`'s equations do not decide the form of `u`: it is no field the arm binds
and no term the arm builds, ...`.

**What stays refused, and why.**

* A **tuple measure with a declared-sort position** (`decreasing (Size(t), n)`). The tuple's positions
  are `Z` expressions the kernel compares lexicographically and the emission writes as a
  `Nat`-product; a size at one position would need the nonnegativity theorem inside the pair's
  relation. The declaration is refused naming the position. The single-component form is what the
  item's statement is.
* A **size whose arms are not a nonnegative sum of its own calls** — `Depth`'s `1 + Max(Depth(l),
  Depth(r))` is one, since `Max` is a definition and not a sum. The refusal states the arm and the
  shape. A `Max`-valued depth needs the arithmetic to read `Max`'s equation, which `ring`/`arith` do
  not, so the statement that `Max`'s definition is nonnegative is where this would start, not the
  measure.
* **A size over a field the language cannot fold** — K3's `Size(rose(a, s)) = 1 + Σ_{x ∈ s} Size(x)`
  through a `Seq` field — is unchanged from `## K3 measured`: an arm's body is a term and holds no
  `match` and no fold, so the arm is not writable. The measure form itself needs no fold; the
  definition does.

Counts: 1347 → **1350** declarations (`check`'s per-file sum: `Leaves`, `Leaves_leaf`, `Leaves_node`),
`report` 1136 → **1138** proved, `rules` 38, `primitives` 5, audit 0 unbacked,
`certify std/main.ledger` green.

## Final tally

Measured on the tree at that revision (the K4 commit `18557943` plus this record): `ledger rules` prints
**38** lines, `ledger primitives` **5** (four decisions and `well_ordering`), `ledger check
std/main.ledger` checks **1350** declarations with **0** refused, `ledger report std/main.ledger`
ends `tree: 1138 proved, 0 attributed`, and `ledger check --audit std/main.ledger` has **0**
unbacked. Every count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` was this tally or a
historical tally stated as such at that revision; the next plan's `## M1 measured` moves this
tally to 1348 declarations and 1136 proved by deleting `length_nonneg_set` and
`Length_nonneg_int`.

### The five items

| item | state | measured effect |
| --- | --- | --- |
| K1 | landed the kernel instantiation: a carrier a declaration binds is a scheme, matched from the caller's argument sorts and read back at the caller's sort | `In_power_set_{Z,ZZ,ZZZ,Seq}` deleted from `std/set/terms.ledger` — **4** declarations, their 31 citations now `z_in`; counts 1354 → **1350** declarations and 1146 → **1142** proved. All five set formers now drop `W`: `Power_set(A)`, `Union(A, B)`, `S_union(S)`, `Pair_set(A, B)`, `Empty_set`, each drawing its comprehension base from its own keyword form's `Set(...)` witness; no former keeps a universe parameter and the notation supplies none. Kept refused: the `length`/`Length` normal-form copies (below). Fixture `tests/generic/length_two_sorts.ledger` (3 checked, 0 refused) cites the library's `Length_append` at `Seq (Set Int)` and at `Seq (Set (Set Int))`, pinned by `crates/cli/tests/instantiation.rs` and by `crates/certify/tests/data.rs` for the Lean build |
| K2 | landed `relation_induction` at the instantiated sort, with the relation's clause facts and premises read there | **6** duplicated declarations deleted: `Length_nonneg_sets`, `Distinct_cons_head_set`, `Distinct_cons_tail_set`, `Distinct_cons_set`, `Length_nonneg_set_at`, `Length_nonneg_set`; `std/data/filter.ledger` **691 → 529 lines**; `Filter` and its laws are one copy over `carrier A`; counts 1350 → **1347** declarations, 1142 → **1136** proved |
| K3 | landed a `data` field carrying the declared sort under `Seq` steps at any depth (`Rose(A)`, `Deep(A)`) and under any declared one-parameter data container (`Nest(A)` through `Bag(Nest(A))`, `Stick(A)` through the finite `Wrap(Stick(A))`), with the container's own induction as the hypothesis and Lean's nested `inductive` recursor with one auxiliary motive per container level | counts unchanged at 1347 / 1136; fixtures `tests/data/nested_rose.ledger` (12 checked, 0 refused) and `tests/data/nested_bag.ledger` (6 checked, 0 refused), pinned by `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` for emission and Lean. Refused: mutual recursion, indexed families, unsorted and forward fields, a set of them (`Set(Bad(A))`), a sort that is no declared one-parameter container (`Pair(Bad(A))`), and a definition folding the container (`Size(rose(a, s))`) |
| K4 | landed `decreasing Size(t)` for a `Z`-valued size definition of the matched declared sort, unfolded from its equations; emitted as `termination_by (Size t).toNat` with `<Size>_nonneg` beside the definition's equations and `decreasing_by all_goals (first \| omega \| (dsimp only [Size]; ledger_sizes Size_nonneg))` | `Leaves`, `Leaves_leaf`, `Leaves_node` added to `std/data/tree.ledger` (**3** declarations); counts 1347 → **1350** declarations, 1136 → **1138** proved; fixture `tests/data/size_measure.ledger`. Refused: a tuple measure with a declared-sort position, a non-size arm (e.g. `Depth`'s `Max`), and a size over a `Seq` field that cannot be folded |
| K5 | this record and the first-order boundary fixtures | no rule, declaration, emitter or Lean change |

### The 38 surviving rules

No rule retires by this plan: K1 and K2 instantiate declarations and their citations, K3 extends the
existing `data` declaration and its three rules, K4 extends the existing definition checker, and K5
is the record. Nothing in the plan turns a rule into a definition, so the list stays at **38**:

- logic (16): `hypothesis`, `modus_ponens`, `imply_intro`, `and_intro`, `and_elim_l`, `and_elim_r`,
  `or_intro_l`, `or_intro_r`, `or_elim`, `all_intro`, `all_elim`, `some_intro`, `some_elim`,
  `not_intro`, `not_elim`, `ex_falso`;
- logic (4): `classical`, `suppose`, `intro`, `witness`;
- equality and extensionality (4): `eq_refl`, `eq_subst`, `set_ext`, `duality`;
- `z_in` (1);
- the primitive rules (4): `arith`, `rat_arith`, `ring`, `well_ordering` (`nlinarith` is a primitive
  with no rule);
- the description (1): `the_intro`;
- the comprehension (2): `comprehend_in`, `comprehend_out`;
- the declaration principles (6): `data_inj`, `data_disjoint`, `data_induction`,
  `relation_induction`, `well_founded_induction`, `quotient_lift`.

### Declarations, proofs, and every deletion

The library moves from 1354 declarations and 1146 proved before K1 to **1350 declarations and 1138
proved** at the tip, with 0 attributed and 0 unbacked. Every deletion (**10** declarations, all
proved lemmas) is named: K1 deletes `In_power_set_Z`, `In_power_set_ZZ`, `In_power_set_ZZZ` and
`In_power_set_Seq`; K2 deletes `Length_nonneg_sets`, `Distinct_cons_head_set`,
`Distinct_cons_tail_set`, `Distinct_cons_set`, `Length_nonneg_set_at` and `Length_nonneg_set`. Six
declarations are added: the three `carrier A` lines in `std/seq/mod.ledger`,
`std/data/described.ledger` and `std/data/filter.ledger` (K2), and `Leaves`, `Leaves_leaf`,
`Leaves_node` (K4). The arithmetic: 1354 − 10 + 6 = 1350 declarations; 1146 − 10 + 2 = 1138 proved.

### What stays blocked after K1 and K2

The `W` universe parameter is gone from all five set formers (`Power_set(A)`, `Union(A, B)`,
`S_union(S)`, `Pair_set(A, B)`, `Empty_set`), each drawing its comprehension universe from its own
keyword form's `Set(...)` witness; no definition carries it and the notation supplies none. The
keyword `length(x)` and the definition `Length(x)` remain two normal forms, so the remaining
keyword-spelling copies `length_nonneg_set` (one statement over `carrier A` for set element sorts)
and `Length_nonneg_int`, beside `Length_nonneg` in `std/data/seq.ledger` for the definition spelling,
stay; one spelling for one statement is a notation change, not an instantiation one.

### The first-order boundary

Each form is refused and has a fixture with a pinned message:

| boundary form | fixture and pin | refusal |
| --- | --- | --- |
| term-family parameter (`f/1`) | `tests/refusals/boundary_term_family.ledger`, pinned in `crates/cli/tests/refusals.rs` | `f is not a set` (`f/1` is a predicate parameter, no term function) |
| lambda | `the_first_order_boundary_has_no_surface_form` in `crates/cli/tests/refusals.rs` | exit 2, `a declaration was expected` for `\x -> x` |
| `funext` | `tests/refusals/boundary_funext.ledger`, pinned in `crates/cli/tests/refusals.rs` | `funext is not a lemma` |
| function sort | `the_first_order_boundary_has_no_surface_form` in `crates/cli/tests/refusals.rs` | exit 2, `a declaration was expected` for `f : Int -> Int` |
| quantification over a function or a relation | `tests/refusals/boundary_quantified_function.ledger` and `boundary_quantified_relation.ledger`, pinned in `crates/cli/tests/refusals.rs` | `f is a Int, not a statement`, `R is a Int, not a statement` |
