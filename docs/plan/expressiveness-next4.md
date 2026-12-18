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
