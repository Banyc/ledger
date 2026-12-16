# The rest of first-order expressiveness, after 54 rules

Six rules were retired by definitions (`seq_induction`, `cons_inj`, `product_repeat_succ`,
`product_equal`, `powers_length`, `powers_nth`) and three forms added: a definition by structural
recursion, a definition by a stated measure whose equations are `@[simp]` theorems, and a `relation`
(least fixed point) with its elimination rule.

What is left is one shape, repeated: **the sequence's operations are still keywords, not definitions**,
and so are the set term formers. A keyword has no equations the kernel can rewrite, so every fact
about it has to be a rule. The rule list at the tip (54) carries eighteen such rules for the sequence
alone:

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

`gfold`, `of_fn` and `filter` take **a formula or a term family**, which is why they are keywords:
the language passes values and predicates, never a family. But each is uniquely characterised by a
relation the language can already write:

```
relation Filter(R/2, xs : Seq, ys : Seq) = …
-- ys is the unique sequence with Filter(R, xs, ys)
def Filter(xs : Seq, R/2) : Seq = the(ys, Filter(R, xs, ys))
```

A description term `the(x, P)` at an arbitrary sort — with the existing existence-and-uniqueness
premise, exactly `the_intro`'s rule, made sort-generic — turns the relation into a function term.
It is first-order: a term former, not a quantifier over functions. Then `filter_in`/`filter_out`/
`filter_distinct` are the description's own characterizing laws, and `gfold_cons`/`gfold_equal`,
`of_fn_length`/`of_fn_nth` follow the same pattern (with `Gfold`/`Of_fn` as relations).

This is the item that retires the last five "blocked" rules; it also removes the need for `of_fn`
and `filter` to be keywords at all.

## 3. Well-founded recursion on a relation, not only on a `Z` expression

`decreasing e` states a single integer measure. `Gcd`-style Euclid on a pair, a lexicographic
measure, or recursion on a `Subterm` relation needs `decreasing R` where `R` is a relation the
kernel already knows to be well-founded — the `Induction` order of `Nonneg` lifted to a measure
into `Z`, or a declared `relation`. The kernel would check the decrease against `R` instead of
against `arith` on a term.

Acceptance: one definition by a lexicographic measure checks and emits `termination_by` on the pair;
a recursion that does not decrease is refused naming the pair and the relation.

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
54 at the tip (`63 → 54` at H1, `53` after H2's `gfold_equal`, plus H4's `quotient_lift`), `primitives`
5, `std/main.ledger` 1,243 declarations with 0 refused and 0 attributed, `ledger report` 1,057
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

**Six rules kept, and why — each measured, none weakened.**
- `filter_in`, `filter_out`, `filter_distinct`: a `P/1` column cannot carry a *term*, and
  `std/set/cardinality.ledger`'s `Card_subsets` writes `filter(Sub_enum(xs), u, u in B)` with `B` bound
  inside the proof, so the described filter needs a **set-indexed** description. That was built and
  checked in a scratch workspace; `relation_induction` then binds the set as a third column, which
  re-indents every induction block in `Filter_nil`/`Filter_case`, and the three restatements are each an
  induction over `Filter`'s derivation plus two membership inductions. Not landed — budget, not design.
- `of_fn_length`, `of_fn_nth`: the keyword's third argument is a **term with a free index**; a
  definition's parameter is a value or a predicate, and a predicate parameter is substituted only where
  a citation supplies its holes, so it cannot carry a family.
- `gfold_cons`: the described value is unique only if `O` is functional, a premise the statement does
  not carry.

**The next concrete step for the three `filter_*` rules** is the set-indexed description: state
`Filter(S : Set A, xs, ys)` with the set as a column, keep `Filtered(xs, S) = the(ys, Filter(S, xs, ys))`,
and re-prove `Filter_nil`/`Filter_case`/`Filter_unique` at the three-column motive before restating the
three facts — a bounded piece of proof work with the design already checked.

## Measured: the filter's description at the set `Card_subsets` reads

The set-indexed description is built, and it is at **one element sort**, not at a carrier:
`relation Filter(S : Set (Set (Set Int)), xs : Seq (Set (Set Int)), ys : Seq (Set (Set Int)))` in
`std/data/described.ledger`, with `Filter_nil`, `Filter_case`, `Filter_unique` and `Filter_total`
re-proved at the three-column motive (the induction blocks gained a `power_set(power_set(power_set(Z)))`
binder, as predicted) — 7 declarations became 10, and the described term is
`def Filtered(xs : Seq (Set (Set Int)), S : Set (Set (Set Int))) : Seq (Set (Set Int)) = the(ys, Filter(S, xs, ys))`
with `Filter_described` discharging the description's premises at this sort.

**A carrier is rigid, which the earlier design did not know.** A `carrier A` names one abstract sort and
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

`filter_distinct` is **not** restated, and so **no rule is retired**: with the keyword's Lean meaning
unchanged, a call site still writes `filter(xs, y, F)` and the rule still reads it, so a `Filtered`
statement cannot sit in the same proof. The distinctness restatement needs the three distinctness laws
(`Distinct_cons`, `Distinct_cons_head`, `Distinct_cons_tail`) at `Seq (Set (Set Int))` — `std/seq/mod.ledger`'s
are at `Seq (Set Int)` and `Seq Int` — **and** the not-an-entry lift through `Filter_out`. Two of the
three facts are therefore theorems and one is not; the keyword notation `filter(xs, y, F)` is not yet
elaborated to `Filtered(xs, {y in A: F})`, which is the change that makes the rule read a `Filtered`
term and would retire all three at once.

Counts at this filter stage: `ledger rules` 53 (no rule retired by this filter work itself; the
sequence definitions and `gfold_equal` had taken 63 to 53, and `quotient_lift` brings the tip to
54), `primitives` 5, `ledger check std/main.ledger` 1227 declarations with 0 refused,
`ledger report` ends `tree: 1047 proved, 0 attributed`, audit 0 unbacked.

## Measured: H3 landed — a lexicographic measure of a tuple

**The surface is the tuple, not a relation.** `decreasing (m, n)` states a tuple of `Z`-valued
measures that the kernel compares lexicographically in the order written: the call is below the arm
at the first position `i` where `d_j = c_j` for every `j < i` and `d_i < c_i`, with `0 <= d_i`. A
`decreasing R` over a relation would need the kernel to read well-foundedness out of `R`'s clauses —
a termination prover, which `What is not in scope` refuses — and the library's `Induction` is a lemma
about `Nonneg`, not a relation the kernel could check a graph against. A tuple of terms is the
single-expression form extended by one position, decided by the same `ring`/`arith` entailments, and
it is the measure Lean's own `termination_by` takes.

**The check.** For each arm and each recursive call the kernel substitutes the arm's bindings into
each component — as it did for the single measure — and walks the positions in order. A position is
accepted when the arm's facts decide `d_i < c_i` and `!(d_i < 0)`; the equality `d_i = c_i` that a
later position needs is itself a `holds` query, so an unprovable equality ends the walk rather than
being assumed. A query is answered from ring/arith over all the arm's facts, and, when that fails,
over the facts that name a variable of the statement — the interval solver reads one axis at a time,
and a guard fact about the matched parameter is no help to a question about the second component.
A call below at no position is refused naming the call, the tuple and each position's obligation.

**The Lean side.** `termination_by ((m).toNat, (n).toNat)` states the pair, and
`decreasing_by all_goals (first | (simp_wf; omega) | (simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega))`
discharges Lean's lexicographic obligation; the `@[simp]` equation theorems are unchanged, since the
equations are still the two clauses' rewrites.

**Worked definition.** `Ack` in `std/int/ackermann.ledger`: `Ack(j, Ack(m, n - 1))` and `Ack(j, 1)`
are below the arm at the first position and `Ack(m, n - 1)` at the second under `0 < n`. No single
expression over `m` and `n` is decided by the kernel's arithmetic here — the outer call's second
argument is the inner call's value, which no linear fact bounds — and `Ack_zero` restates the
`nonpos` clause by `eq_refl`.

**Refusal.** `tests/refusals/function_lex_measure_not_decreasing.ledger`'s `Swap(n, j)` is below
`(m, n)` at neither position: `Swap's call `Swap(n, j)` does not decrease the measure `(m, n)``,
pinned in `crates/cli/tests/refusals.rs`.

Counts at this measure stage: `ledger rules` 53 (no rule retired by H3 itself; `quotient_lift` brings
the tip to 54), `primitives` 5, `ledger check std/main.ledger` 1229 declarations with 0 refused,
`ledger report` ends `tree: 1048 proved, 0 attributed`, audit 0 unbacked.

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
The rule list is 54.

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

Counts: `ledger rules` 54, `primitives` 5, `ledger check std/main.ledger` 1243 declarations with 0
refused, `ledger report` ends `tree: 1057 proved, 0 attributed`, audit 0 unbacked.

## Final tally

The binary at the tip: **54 rules** (69 at the start of this line of work, 53 after H1–H3 and one added
by H4), `primitives` 5, `std/` **1,243 declarations**, 1,057 proved, 0 refused, 0 attributed, audit 0
`unbacked`.

Retired across the sequence work — fourteen rules in the table `std/data/seq.ledger` carries, each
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

Added: `quotient_lift` (54), the elimination form of a `quotient` declaration — emitted as Lean's
`Quot.lift`, so it is the quotient's recursor and not an assumption.

Kept, statement unchanged, with the blocker measured:

| rule | blocker |
| --- | --- |
| `filter_in`, `filter_out`, `filter_distinct` | a carrier serves one instantiation only, so the described set-indexed `Filtered` cannot serve both `std/seq` and `std/set/cardinality`; the keyword does not yet elaborate to `Filtered`, so a rule and a `Filtered` theorem cannot share a proof; `filter_distinct` needs `Distinct_*` at `Seq (Set (Set Int))` |
| `of_fn_length`, `of_fn_nth` | `of_fn`'s third argument is a term with a free index; a definition's parameter is a value or a predicate `P/1`, and a predicate is substituted only where a citation supplies its holes |
| `gfold_cons` | the described value is unique only if `O` is functional — a premise the statement does not carry |
| `cond_pos`, `cond_neg` | `cond` is a term former whose two rules are its only defining facts; judged not worth a definition (it would need a decision procedure per sort, which `primitives` 5 forbids) |
| `power_set_in/out`, `union_in/out`, `s_union_in/out`, `pair_in/out`, `comprehend_out` | each is the membership law of a set term former; a "comprehension-defined term" form would make them definitional, judged not worth the change — the membership law is how one reasons about a term former, and `comprehend_out` is the one rule every comprehension reads |

The two judgements in the last rows are written down rather than assumed: turning `cond` or the set
term formers into definitions would need a sort-generic decision procedure or a comprehension-defined
term form, neither of which is in this plan's scope.
