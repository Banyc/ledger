# What is left of first-order expressiveness, after 38 rules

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
| the primitives: `arith`, `rat_arith`, `ring`, `nlinarith` + `well_ordering` | 4 |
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

The `W` universe parameter the set-term definitions carry (`Power_set(A, W)`, `Empty_set(W)`) is the
workaround this limitation forced on J1; those parameters exist for no other reason. The fix is a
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
Counts in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equal the binary at the tip.

If an item is blocked: record the exact statement it was meant to state and the obstruction in this
file, land the rest of the item's train, and keep the language's behaviour unchanged where it cannot
be made sound.

## K1 measured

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

**Not landed, and why.**

* `std/data/filter.ledger`'s helper copies and the `Filter` description at one sort. The relation's
  columns are a scheme now, and so are its clause facts — `Twin_step`, `Twin_base` cite at two sorts
  in the fixture — but `relation_induction` is not: the elimination states each clause's motive at
  the sorts the declaration writes (`relation.rs::step` and `rules/relation.rs`), so a relation whose
  columns are a scheme is refused there, naming the parameter. Threading the instantiation through
  the elimination is item 2 (K2), and until it lands `Filter` cannot be eliminated at a second sort,
  so the per-sort helper copies stay. The refusal is pinned:
  `Twin is declared over `A`, and its elimination is stated at the sorts the declaration writes`.
* The `W` universe parameter on the five set formers is not the carrier rigidity and no instantiation
  removes it. A comprehension's base is a *term*, and a definition cannot name the universe of its own
  sort: the notation supplies `Universe(<the whole keyword term>)`, whose sort is the sort the form
  gives itself. `def Power_set(A) = {S in Set(A): all x in S: x in A}` is refused at the declaration
  with `?315 occurs in Set<?315>, and no binding makes a sort its own part` — `Set(w)` is at `w`'s own
  sort, so it cannot reach the universe one level up — and `Empty_set`/`Pair_set` have no argument
  whose sort could name their element sort at all. Dropping `W` needs a term that names the universe
  of a sort; nothing in the language does, so all five keep it.
* `Length_nonneg` serves `Seq (Set Int)` and `Seq (Set (Set Int))` already, but its per-sort copies
  (`Length_nonneg_set`, `Length_nonneg_int`, `length_nonneg_set`, `Length_nonneg_sets`,
  `Length_nonneg_set_at`) cannot go with it: `length(x)` and `Length(x)` are two normal forms — the
  keyword is `Term::Length` and the definition is `Call("Length", …)` — and the per-sort copies state
  the law in the keyword's spelling, so a citation of the definition's lemma lands on the other form.
  One spelling for one statement is a notation change (as `nth`/`append`/`repeat` already elaborate to
  their definitions), not an instantiation one, and it moves every file that states a length.
