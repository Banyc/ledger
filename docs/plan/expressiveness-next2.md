# The rest of first-order expressiveness, after 48 rules

> Historical tally: the counts in this file are those at the end of next2 (1339 declarations, 1133
> proved, 38 rules), superseded by `docs/plan/expressiveness-next5.md` §M1 measured (1348
> declarations, 1136 proved, 38 rules).

Six rules were retired by definitions (`seq_induction`, `cons_inj`, `product_repeat_succ`,
`product_equal`, `powers_length`, `powers_nth`) and three forms added: a definition by structural
recursion, a definition by a stated measure whose equations are `@[simp]` theorems, and a `relation`
(least fixed point) with its elimination rule.

What is left is one shape, repeated: **the sequence's operations are still keywords, not definitions**,
and so are the set term formers. A keyword has no equations the kernel can rewrite, so every fact
about it has to be a rule. The rule list before H2 carried eighteen such rules for the sequence alone; H2 retired six of them into described terms.

| term former | rules |
| --- | --- |
| `nth` (keyword) | `nth_cons_succ`, `nth_cons_zero`, `nth_append_left`, `nth_append_right` |
| `append` (keyword) | `append_length` |
| `repeat` (keyword) | `repeat_succ`, `repeat_length`, `repeat_nth`, `repeat_nonpos` |
| `gfold` | `gfold_cons`, `gfold_equal` |
| `of_fn` | `of_fn_length`, `of_fn_nth` |
| `filter` | `filter_in`, `filter_out`, `filter_distinct` |
| `cond` | `cond_pos`, `cond_neg` |

and ten for the set term formers: `power_set_in/out`, `union_in/out`, `s_union_in/out`, `pair_in/out`,
`comprehend_out`.

## 1. The sequence's operations become definitions (largest, and mechanical)

`nth`, `append` and `repeat` are lexeme keywords with nine rules between them. The sequence is a
**declared sort** now, so all three are structural recursions — the thing that was impossible before
F1:

```
def Append(xs : Seq, ys : Seq) : Seq = match xs with | nil => ys | cons(x, zs) => cons(x, Append(zs, ys))
def Nth(xs : Seq, k : Int, d : Int) : Int = …          -- structural on xs, k a guard
def Repeat(x : A, k : Int) : Seq = match k with | nonpos => nil | succ(m) => cons(x, Repeat(x, m))   decreasing k
```

Their rules then become the definitions' equations and their corollaries (`append_length` by
induction on the first list, `repeat_nth` by induction on `k`), and the keyword spellings are kept
as notation that **elaborates to the definitions** — `nth(xs, k)` to `Nth(xs, k, default)`,
`append(xs, ys)` to `Append(xs, ys)`, `repeat(x, k)` to `Repeat(x, k)` — which is what keeps
`std/seq` and every `nth(xs, k)` site unchanged while the definitions' equations do the reduction.

Acceptance: `ledger rules` loses the nine; `std/main.ledger` 0 refused; the emitted Lean is a `def`
with the same equations (the left-side assertion in `crates/certify/tests/functions.rs` covers them
automatically, since it derives the definition list from the tree).

## 2. A described term at any sort — which unlocks the formula-parameter rules

`gfold`, `of_fn` and `filter` take **a formula or a term family**, which is why they were keywords:
the language passes values and predicates, never a family. Each is uniquely characterised by a
relation the language can write, and `the(x, P)` at any sort turns that relation into a described
term (its existence-and-uniqueness premise is `the_intro`'s rule, made sort-generic):

```
relation Filter(S : Set (Set (Set Int)), xs, ys : Seq (Set (Set Int))) = …
def Filtered(xs, S) = the(ys, Filter(S, xs, ys))
relation Gfold(A, O, e, xs, v) = …        def Gfold_val(A, O, e, xs) = the(v, Gfold(A, O, e, xs, v))
relation Of_fn(B/2, a, k, xs) = …         def Of_fn_val(B, k) = the(xs, Of_fn(B, 0, k, xs))
```

The described terms are first-order term formers, not quantifiers over functions. The set-indexed
`Filtered` is at cardinality's sort, with `Filter_in`, `Filter_out` and `Filter_distinct` proved in
`std/data/filter.ledger` by data induction; `Gfold_val` carries `gfold_cons` under the
operation-functional premise and the original `some z in A` premise; `Of_fn` carries
`Of_fn_unique`, `of_fn_length`, `of_fn_nth` and `of_fn_nth_eq` over `B/2`. This retires all six
remaining "blocked" rules (`filter_in`, `filter_out`, `filter_distinct`, `of_fn_length`,
`of_fn_nth`, `gfold_cons`); the concrete index-body call sites are re-pointed to structural
sequence definitions (`Affine_seq`, `Class_from`, `Sub_seq`, `Removed_from`, `Map`, `Singleton_seq`,
`Shift_seq`, `Image`).

## 3. Well-founded recursion on a relation, not only on a `Z` expression

`decreasing e` states a single integer measure, and `decreasing (m, n)` a lexicographic tuple of
them. Recursion on a stated relation needs `decreasing R well-founded by W`: `R` is a declared
relation of two columns at one sort, and `W` is a checked closed lemma stating that every non-empty
subset of that sort has an `R`-minimal element — `all A in power_set(S): (some x in S: x in A) =>
some m in S: m in A && all y in S: y in A => !R(y, m)`. The kernel verifies `W`'s statement and
that `W` is proved (not an axiom or import), then checks each recursive call's matched argument
against the arm's value by the relation's clauses and the arm's guard facts. It is first-order: the
lemma quantifies over a set variable, not a function.

Acceptance: one definition by a relation checks and emits Lean's `WellFoundedRelation` instance and
`termination_by`/`decreasing_by` from the cited lemma; a call that does not descend is refused naming
the call, the relation and the tuple.

## 4. Quotients

`std/int/modular.ledger` builds residue classes by hand — `Class(k, n)` as a set of integers, with
`Classes_are_indexed` carrying the indexing. A first-order quotient form — the equivalence classes of
a setoid over a declared sort, with the class map and its canonical representative — would state that
once and let residue arithmetic be a sort. It is the one place `std/` constructs a mathematical object
by comprehension that the language has no form for.

## 5. Defensive rule close: the set term formers

The ten set rules (`power_set_in/out`, `union_in/out`, `s_union_in/out`, `pair_in/out`,
`comprehend_out`) are each the *membership law* of a term former. They are not wrong — a term former's
membership is how one reasons about it — but a "comprehension-defined term" form (a `def` whose
equation is its membership) would make them definitional in the same sense that `Pow`'s equations
became theorems. This is the smallest item and the one most likely to be judged not worth the change:
record that judgement either way.

## Order and acceptance

**H1** sequence operations (item 1) → **H2** sort-generic description and the five formula-parameter
rules (item 2) → **H3** recursion on a relation (item 3) → **H4** quotients (item 4) → **H5** the
record, with item 5 decided.

For the whole: `ledger check std/main.ledger` 0 refused and 0 attributed, `check --audit`
`backend: check` and **0** `unbacked` lines (the criterion that failed twice — `carrier A` is now the
only way a declared sort's parameter is bound, and no `opaque` stands in `std/`), no `axiom`, no
`source: lean:`/`from: lean:`, `primitives` 5, `ledger rules` strictly smaller at each stage with each
retirement named with its replacement, every count in `README.md`, `docs/` and `crates/cli/tests/tree.rs`
equal to the binary, and the release gate green including `the_release_gate_certifies_std_main`.

## What is not in scope, stated once

A function sort, lambdas, `funext`, quantification over a function or a relation as an object; mutual
or nested recursion between two sorts; coinduction; a general termination prover; a decision procedure
beyond the five primitives; `source: lean:`; the `Z` → `Int` rename. Each has been refused on the same
grounds before: it would step outside first-order or add trust.

## Measured: H1 landed, H2 landed in part

**H1 — the sequence's operations are definitions.** `Append(l, m)`, `Nth(l, k, d)` (index-guarded,
with a default) and `Repeat(x, k)` (`decreasing k`) are `Decl::Function`s over the declared `Seq` in
`std/data/seq.ledger`, and the keyword spelling is **notation that elaborates to them**: the kernel
rewrites a keyword application to the definition's `Call` when the definition is in scope via `use`,
with `nth(xs, k)` taking the element sort's default (or a placeholder resolved at emission to
Lean's `default`, with `[Inhabited α]`, when the element sort is open). Every `std/` file that
reaches a keyword has the definition in scope except `std/int/ring.ledger`, which stays on the
fallback to break a Lean module cycle through `std/data/seq.ledger`'s proof dependencies. The
emitted Lean is the definition's application (`data.seq.Nth xs k default`, `Append`, `Repeat`) over
the emitted `def`s, with a `Nth_eq_seq_nth` bridge in `std/data/seq.ledger` for the prelude's
`filter_*`/`of_fn_nth` proofs; `reduce.rs`'s built-in reduction serves only callers without the
definitions in scope. Nine sequence-operation rules retired (`nth_cons_succ`, `nth_cons_zero`,
`nth_append_left`, `nth_append_right`, `append_length`, `repeat_succ`, `repeat_length`, `repeat_nth`,
`repeat_nonpos`), each fact a named theorem in `std/seq/mod.ledger` with its statement unchanged;
across the sequence work `seq_induction`, `cons_inj`, `gfold_equal`, `powers_length` and `powers_nth`
were also retired, fourteen rules in all from the table in `std/data/seq.ledger`. `ledger rules` is
38 at the tip (`63 → 54` at H1, `53` after H2's `gfold_equal`, plus H4's `quotient_lift`, minus H2's six retired, minus J1's eight, minus J2's two), `primitives`
5, `std/main.ledger` 1,339 declarations with 0 refused and 0 attributed, `ledger report` 1,133
proved, audit 0 unbacked.

**H2 — a described term at any sort.** `the(x, P)` is sort-generic: `sort_of`/`read_term` bind the
described variable at a sort unified from the body and the use site, `the_intro` reads
`some x in S: P(x)` with uniqueness at that same `S`, and the emitter writes `Set.univ : Set S` with a
per-sort fallback (a declared data sort is now a legal description site, so the formerly refused
`function_element_choice` fixture became an acceptance fixture).

Three defects had to be fixed before any relation over the sequence could certify, and each is pinned:
- **Lean promotes an inductive's indices to parameters** when every clause binds them, so a relation
  whose clause carries no recursive premise emitted a recursor whose motive takes the proof alone, two
  binders short of `relation_induction`'s conclusion. Fixed by `set_option inductive.autoPromoteIndices
  false in` on the emitted `inductive`; reproduction `tests/data/relation_single_clause.ledger`.
- `relation_induction` passed a **membership proof per column** where `all xs in Seq T` binds typed.
- `the` at the sequence sort wrote `Set List ℤ` with an untyped binder and emitted `dite_eq_left ▸`,
  which cannot match the description's condition — now `Set (List ℤ)`, typed binder, `rw [dif_pos]` +
  `choose_spec`.

With those, `Filter(R/1, xs, ys)` is a relation with `Filter_nil`, `Filter_case`, `Filter_unique` (by
`relation_induction`) and `Filter_total` (by `data_induction`), and `def Filtered(xs, R) = the(ys,
Filter(R, xs, ys))` is its described term with `Filter_described` discharging the description's
premises. `gfold_equal` retired (54 → 53).

**A definition's parameter may be a predicate.** `def Count_of(P/1, xs : Seq Int) : Int = match xs with
| nil => 0 | cons(x, zs) => cond(P(x), 1 + Count_of(P, zs), Count_of(P, zs))` checks, sorts `P(x)` as a
statement inside the arms, and emits `def Count_of (P : ℤ → Prop) (xs : List ℤ)`; the misapplication is
refused naming the arity (`parameter P takes 1 arguments, not 2`).

**Six rules retired — each restated, none weakened.**
- `filter_in`, `filter_out`, `filter_distinct`: the set-indexed description
  `Filter(S : Set (Set (Set Int)), xs, ys)` and `Filtered(xs, S) = the(ys, Filter(S, xs, ys))` are in
  `std/data/described.ledger`; `Filter_in`, `Filter_out` and `Filter_distinct` are theorems in
  `std/data/filter.ledger`, with the distinctness laws at `Seq (Set (Set Int))`.
- `of_fn_length`, `of_fn_nth`: `relation Of_fn(B/2, a, k, xs)` and `Of_fn_val` are in
  `std/data/described.ledger`; `Of_fn_unique` gives uniqueness under functional `B`, and
  `of_fn_length`, `of_fn_nth`, `of_fn_nth_eq` are theorems by `relation_induction`. Concrete call
  sites are re-pointed to structural definitions over the input sequence or count.
- `gfold_cons`: `relation Gfold(A, O, e, xs, v)` and `Gfold_val` are in
  `std/data/described.ledger`; `gfold_cons` states the fold step over `Gfold_val` with the
  operation-functional premise and the original `some z in A` premise.

## Measured: the filter's description at the set `Card_subsets` reads

The set-indexed description is built, and it is at **one element sort**, not at a carrier:
`relation Filter(S : Set (Set (Set Int)), xs : Seq (Set (Set Int)), ys : Seq (Set (Set Int)))` in
`std/data/described.ledger`, with `Filter_nil`, `Filter_case`, `Filter_unique` and `Filter_total`
re-proved at the three-column motive (the induction blocks gained a `power_set(power_set(power_set(Z)))`
binder, as predicted) — 7 declarations became 10, and the described term is
`def Filtered(xs : Seq (Set (Set Int)), S : Set (Set (Set Int))) : Seq (Set (Set Int)) = the(ys, Filter(S, xs, ys))`
with `Filter_described` discharging the description's premises at this sort.

**A carrier is rigid, which the earlier design did not know.** *(K1 in
`expressiveness-next4.md` removes this rigidity: a citation now instantiates the carrier at the
caller's sort, and `## K1 measured` there records what landed.)* A `carrier A` names one abstract sort and
no citation instantiates it at another: `Length_append(l = xs, m = ys)` and `Filter_described` at
`Seq (Set Int)` are both refused with "its signature says Seq<A>", and a relation's column at
`Set(A)` refuses an argument at `Set (Set Int)` ("Filter's column S is written at Set<A>, and this
application supplies Set<Set<Int>>"). So `Filter(S : Set A, …)` cannot serve both `std/seq/mod.ledger`
(`Seq (Set Int)` elements) and `std/set/cardinality.ledger` (`Seq (Set (Set Int))` elements). The
description is written at cardinality's sort — the site the `filter_*` retirement is for — and
`std/data/filter.ledger` carries ten helper lemmas, `Filter_in` and `Filter_out` as theorems over
`Filtered`, each by data induction on the sequence with the head split on `x in S` and the index split
on `Range(1 + length(xs))` (`Range_head`, `Range_succ`, `Filtered_nth_zero`, `Filtered_nth_succ`,
`Filtered_length_keep`, `Length_nonneg_sets`).

`Filter_distinct` is now proved at `Seq (Set (Set Int))` in `std/data/filter.ledger`, using the
distinctness helpers `Distinct_cons_nil`, `Distinct_cons_head_set`, `Distinct_cons_tail_set` and
`Distinct_cons_set`, and the not-an-entry lift through `Filter_out`; all three `filter_*` rules are
retired.

Counts at the tip: `ledger rules` 38 (53, +1 for H4's `quotient_lift`, −6 for H2's described-term
rules — `filter_in`, `filter_out`, `filter_distinct`, `of_fn_length`, `of_fn_nth`, `gfold_cons` —
−8 for J1's set-former rules, −2 for J2's conditional), `primitives` 5, `ledger check std/main.ledger`
1339 declarations with 0 refused and 0 attributed, `ledger report` ends `tree: 1133 proved, 0
attributed`, audit 0 unbacked.

## Measured: H3 landed — recursion on a measure and on a stated relation

**The measure form.** `decreasing (m, n)` states a tuple of `Z`-valued measures compared
lexicographically in the order written: the call is below the arm at the first position `i` where
`d_j = c_j` for every `j < i` and `d_i < c_i`, with `0 <= d_i`. For each arm and call the kernel
substitutes the bindings into each component and walks the positions in order; a position is
accepted when the arm's facts decide `d_i < c_i` and `!(d_i < 0)`, and an unprovable equality ends
the walk. `Ack` in `std/int/ackermann.ledger` is the worked tuple definition: `Ack(j, Ack(m, n - 1))`
and `Ack(j, 1)` descend at the first position and `Ack(m, n - 1)` at the second under `0 < n`; its
Lean `termination_by ((m).toNat, (n).toNat)` is closed by `omega`. The refusal is
`tests/refusals/function_lex_measure_not_decreasing.ledger`'s `Swap(n, j)`, naming the call, `(m, n)`
and each position's obligation.

**The relation form.** `decreasing R well-founded by W` descends the matched argument on the declared
relation `R`, whose well-foundedness is the checked closed lemma `W`:
`all A in power_set(S): (some x in S: x in A) => some m in S: m in A && all y in S: y in A => !R(y, m)`.
This is the first-order minimal-element form: the subset is a set variable, nothing quantifies over
a function, and `W` is checked to be a proved lemma of that exact statement. The kernel walks each
arm's body and, for every recursive call, proves `R(call_arg, arm_matched)` from `R`'s clause
introductions and the arm's guard facts (`ring`/`arith`); a transitive clause's recursive premises
are followed, and a clause with an existential witness the conclusion does not determine is not
guessed. A call that fails is refused as
`Bad's call `Bad(b, m)` does not descend the relation `Empty`: the kernel cannot prove
`Empty(b, m + 1)` from the relation's clauses and the 3 fact(s) the arm assumes, so the tuple
`(b, m + 1)` fails to descend`, pinned by `tests/refusals/function_relation_not_decreasing.ledger`.

**The Lean side.** For a relation definition the emitter writes a private
`WellFoundedRelation` instance pairing `R` with `Ledger.wellFounded_of_minimal (R := R) W`, states
`termination_by (fun x : S => x) matched`, and closes each `decreasing_by` goal by applying `R`'s
clause introduction theorem and `omega`/`ring`/`assumption`; the `@[simp]` equation theorems for an
integer definition are still emitted beside the `def`. The prelude bridge
`Ledger.wellFounded_of_minimal` turns the first-order minimal-element statement into Lean's
`WellFounded`; it is a proved theorem, not an axiom and not a ledger rule.

**Worked definition.** `std/int/well_founded.ledger` declares `relation Desc(a, b)` (`0 < a || 0 = a`
and `a < b`, one clause) and proves `Desc_wf` by `well_ordering` and `Excluded_middle`;
`std/int/countdown.ledger` defines
`def Countdown(k : Int) : Int decreasing Desc well-founded by Desc_wf = match k with | nonpos => 0 |
| succ(m) => 1 + Countdown(m)`. Its call `Countdown(m)` is checked as `Desc(m, k)` from the relation
clause and the `succ` guard, emits the instance and `termination_by (fun x : ℤ => x) k`, and
`Countdown_zero` restates the `nonpos` clause by `eq_refl`. No rule is added: `ledger rules` stays 38.

Counts at this stage: `ledger rules` 38, `primitives` 5, `ledger check std/main.ledger` 1339
declarations with 0 refused, `ledger report` ends `tree: 1133 proved, 0 attributed`, audit 0 unbacked.

## Measured: H4 landed — a quotient of a declared sort

**The surface.** `quotient Q(X = Base, R = Rel, q = map)` names a parameterless declared sort `Base`,
a relation `Rel/2` on it with both columns at `Base`, and the class map. Its three obligations are
written in the declaration as closed formulas with `by <lemma>`, and the kernel checks each formula is
the canonical reflexivity/symmetry/transitivity law, checks the cited lemma's statement is exactly
that law, and refuses a lemma that is an `axiom` or an import: the obligations are proved, not
assumed. The declaration introduces the quotient sort `Q` (a carrier for quantifiers), the class map
`map`, and the generated law fact `Q_q_eq(a, b)`:
`(map(a) = map(b) => Rel(a, b)) && (Rel(a, b) => map(a) = map(b))`.

**The emission.** The emitted Lean is `def Q_setoid : Setoid Base` with `r := fun a b => Rel a b` and
`iseqv` whose three fields are the checked obligation theorems, `abbrev Q : Type := Quot Q_setoid.r`,
`def map := Quot.mk Q_setoid.r`, and the law theorem from `Quot.sound` and `Quotient.exact`. No axiom
is added. The one new rule, `quotient_lift`, states that a term family `F(x)` respecting `Rel` has the
description `the(y, some x in Base: q(a) = q(x) && y = F(x)) = F(a)`; the emitted proof constructs the
lifted function with `Quot.lift`, so the rule is sound by Lean's own elimination, not an assumption.
The rule list is 38.

**The library use.** `std/int/modular.ledger` gains `data ModPoint = mod_point(Int, Int)`,
`relation ModEq`, its checked laws `ModEq_refl/symm/trans`, the quotient `Residue`, and
`Class_q(k, n) = Residue_q(ModPoint_mod_point(n, k))`. `Class_q_eq_iff` states
`Class_q(a,n) = Class_q(b,n) <=> Congruent(a,b,n)`, and `Classes_are_indexed_q` /
`Classes_are_indexed_q_by_range` carry the indexing over the quotient. `Class(k,n)` and
`Classes_are_indexed` are kept unchanged: `std/set/cardinality.ledger`, `std/set/function.ledger` and
`std/algebra/ring_examples.ledger` state them as sets of integers, so changing their sort would change
every one of those statements; the quotient statements are added beside them. A transitivity-failing
fixture, `tests/refusals/quotient_transitivity.ledger`, is refused with
`TripMod's trans obligation cites Near_trans, which is not proved here, so the obligation is assumed
rather than checked`.

Counts: `ledger rules` 38, `primitives` 5, `ledger check std/main.ledger` 1339 declarations with 0
refused, `ledger report` ends `tree: 1133 proved, 0 attributed`, audit 0 unbacked.

## Final tally

This is the tally at the end of this stage. The tree's counts are in
`docs/plan/expressiveness-next3.md` §Final tally, and that section is the one to read.

The binary at the tip: **38 rules** (69 at the start of this line of work, 53 after H1–H3, one added
by H4, six retired by H2's described terms, eight retired by J1's set terms, two retired by J2's
conditional), `primitives` 5, `std/` **1,339 declarations**, 1,133
proved, 0 refused, 0 attributed, audit 0 `unbacked`.

Retired across the sequence work — twenty rules in the table `std/data/seq.ledger` carries, each
with its replacement:

| rule | replaced by |
| --- | --- |
| `seq_induction` | `data_induction`, the declaration's own principle |
| `cons_inj` | `data_inj` |
| `nth_cons_succ`, `nth_cons_zero` | `Nth`'s equation theorems |
| `nth_append_left`, `nth_append_right`, `append_length` | `Append`'s equations and named theorems |
| `repeat_succ`, `repeat_length`, `repeat_nth`, `repeat_nonpos` | `Repeat`'s measure equations and theorems |
| `gfold_equal` | the named theorem `gfold_equal` in `std/algebra/power.ledger` |
| `powers_length`, `powers_nth` | `PowSeq` definition and its named theorems |
| `filter_in`, `filter_out`, `filter_distinct` | set-indexed `Filtered(xs, S)` and `Filter_in`, `Filter_out`, `Filter_distinct` in `std/data/filter.ledger` |
| `of_fn_length`, `of_fn_nth` | `Of_fn(B/2, a, k, xs)`, `Of_fn_val`, `Of_fn_unique`, `of_fn_length`, `of_fn_nth`, `of_fn_nth_eq` in `std/data/described.ledger` |
| `gfold_cons` | `Gfold(A, O, e, xs, v)`, `Gfold_val`, and `gfold_cons` under the operation-functional premise in `std/data/described.ledger` |

Added: `quotient_lift` at H4, the elimination form of a `quotient` declaration — emitted as Lean's
`Quot.lift`, so it is the quotient's recursor and not an assumption.

Kept, statement unchanged, with the blocker measured:

| rule | blocker |
| --- | --- |
| `cond_pos`, `cond_neg` | `cond` is a term former whose two rules are its only defining facts; judged not worth a definition (it would need a decision procedure per sort, which `primitives` 5 forbids). Both retired in `docs/plan/expressiveness-next3.md` §J2 |
| `power_set_in/out`, `union_in/out`, `s_union_in/out`, `pair_in/out`, `comprehend_out` | each is the membership law of a set term former; a "comprehension-defined term" form would make them definitional, judged not worth the change — the membership law is how one reasons about a term former, and `comprehend_out` is the one rule every comprehension reads. The eight retired in `docs/plan/expressiveness-next3.md` §J1; `comprehend_out` stays |

The two judgements in the last rows are written down rather than assumed: turning `cond` or the set
term formers into definitions would need a sort-generic decision procedure or a comprehension-defined
term form, neither of which was in this plan's scope. `docs/plan/expressiveness-next3.md` took the
second judgement up and reversed it, and the first with it.
