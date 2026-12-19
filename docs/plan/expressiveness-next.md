# What is left for first-order expressiveness

> Historical tally: the counts in this file are those at the end of that revision (1339
> declarations, 1133 proved, 38 rules), superseded by `docs/plan/expressiveness-next5.md` §M4
> measured (1348 declarations, 1136 proved, 38 rules).

The datatypes now declare themselves, define themselves and emit themselves. This is the plan for the
rest: the four gaps that still force a fact to be a *rule* instead of a definition, measured rather
than guessed, and the order that closes them.

"Complete first-order" here means one thing: **every claim the kernel's rules carry about a data
structure should be derivable from the declaration and the definitions, not baked in as a rule** — and
every recursion a user reaches for should be either structural or well-founded with a measure it can
state. It does not mean higher-order: no function sort, no lambdas, no quantification over a function.

## 1. The sequence has no definitions — the largest gap

Measured, at `main`:

```
def Sum(xs : Seq) : Int = match xs with | nil => 0 | cons(x, ys) => x + Sum(ys)
→ /tmp/sum.ledger:1:0: a declaration was expected
```

A definition matches on a sort's **clauses**; before E1 the built-in sequence's were not ones `match`
could read, so `Sum`, `Concat`, `Rev`, `Map` over a sequence, `Filter`, `Powers`, `Of_fn` had no
definitions — they existed as *rules*, and the ones that did not exist as rules could not be written
at all.

**E1 landed** the smaller of its two routes: `ast::Clauses` is the clauses a `match` reads, a `data`
line's constructors or the built-in sequence's two, so `def Sum(xs : Seq Int) : Int` checks and
reduces, and `std/data/seq.ledger` carries `Sum`, `Concat`, `Rev` and the relation `Filter` with
`Sum_concat`, `Rev_involutive`, `Sum_rev` and `Filter_length`. At that point induction was still
`seq_induction`: registering the built-in as a declared sort had to rewrite `rules/data.rs` around the
same `Clauses` first, which the sequence item then did. `powers_*` and `of_fn_*` step on a count and
take a term family the language cannot pass, and `filter_*`'s subject is the built-in term former, not
the relation, so none of those three classes was retired by E1.

This was the measured cause of most of the P5 blocked list. Of the 17 blocked `seq_*` rules,
`powers_*`, `of_fn_*` and `filter_*` needed exactly a definition over the sequence. The `PowSeq`
definitions later retired `powers_length` and `powers_nth`; `of_fn_*` and `filter_*` still need
items 3 and 2, which the table in `std/data/seq.ledger` records rule by rule.

**The route taken** is the smaller one: the clauses a `match` reads, not the sort's registration.
Registering the built-in sequence as a declared sort would have to rewrite `data_inj`,
`data_disjoint` and `data_induction` around the same clauses — their terms are `Term::Nil` and
`Term::Cons`, not a constructor name, and a conclusion binds over `Term::Seq`, not a name — to reach
a verdict `seq_induction`, `data_inj` and `data_disjoint` already give at the declared sort. So the
built-in kept its two rules at that point. The sequence item has since taken route (a): the kernel
registers `Seq(A) = nil | cons(A, Seq(A))`, `Datatypes::application` reads `Term::Nil`/`Term::Cons`
as its clauses, `Datatypes::instance` reaches it from `Seq Int`, and the four laws stand once in the
emitted prelude because Lean declares that sort as `List`. `seq_induction` and `cons_inj` are
retired, `rules` is 38 at §Final tally, and `std/data/seq.ledger` no longer declares a second
`Seq` beside it.

## 2. Inductively defined relations — the general form of `data`

`data` gives an inductively generated **sort**. The first-order generalisation is an inductively
defined **predicate**: the least relation closed under a list of clauses (`Reachable`, `Subterm`,
`Closure`, `Even`). It is what a fold needs when the operation is a relation rather than a function —
which is exactly the `gfold_*` and `product_*` classes in the P5 measurement, blocked because
"the operation is a function argument".

```
relation Reachable(R/2, a, b) =
  | here: Reachable(R, a, a)
  | step: R(a, c) && Reachable(R, c, b) => Reachable(R, a, b)
```

First-order, because a defined predicate is a term former for formulas and nothing quantifies over it;
the justification is a monotone operator on the powerset of the sort plus the same initiality item, and
the emitted Lean is an `inductive … : Prop` whose own kernel checks the elimination principle. No axiom.

## 3. Well-founded recursion with a stated measure

Structural recursion descends only on a constructor's field. So `Pow(a, k)` by exponent, `Div` by
repeated subtraction, `Gcd` by remainder and `Valuation` by division were not definable before the
measure form — they were axiomatised in `std/int` as rules and lemmas. That was the second-largest gap
in the same sense as item 1: a fact that should be a definition is a rule.

The extension: allow a definition whose recursive call is on a term **strictly below** the matched value
in an order the language already has (`Induction`'s well-ordering of the integers, or a measure given as
a relation), and refuse everything else. The acceptance test is that `Pow`, `Div` and `Gcd` become
definitions, their equations hold by reduction, and the rules they replace are retired with the count
recorded.

## 4. Set algebra as terms

Measured at `main`: `std/set` had no `def` for intersection, difference, complement or cartesian
product as *terms* — the operations appeared only as membership characterisations inside lemmas
(`rg '^def (Inter|Union|Diff|Compl|Cart)' std/set/*.ledger` found nothing, while `pair_set` and
`power_set` exist as terms).

These are definitions over comprehensions, so they need no new mechanism — only the terms and their
membership laws. E4 landed them in `std/set/algebra.ledger`, and the rewrite they paid for is
statement-level: the intersection a partition's overlap witness is read from, and the product a
mixed-sort relation sits at. What the measurement did *not* confirm is the size of the win — see
§5's E4 table: the tree never carried one of the four as a term, so no proof lost a step and no
lemma was deleted.

## 5. What the four stages retired

This is the stage measurement at the time; §Final tally is the current state.

`ledger rules` before the four items: **68**. E3's `relation_induction` added one (69); the later
sequence item retired `seq_induction` and `cons_inj` (67); G1/G2 retired `product_repeat_succ` and
`product_equal` (65); the `PowSeq` definitions retired `powers_length` and `powers_nth` (63, §Final
tally). The four items themselves retired no rule; `primitives` is 5 before and after, so no item here
adds a decision procedure.

The four items retired no rule is measured, not a convenience: each was expected to move facts from
"given" to "derived", and each one instead found the fact blocked by a *term former* rather than by
the form of the statement. The rules the P5 measurement listed as reachable, one line each, with the
current state of each:

| rule | retired? | what blocks it, or what replaced it |
| --- | --- | --- |
| `seq_induction` | yes | retired: the built-in sequence is a declared sort, so `data_induction` is its principle at every element sort. The three blockers were solved, not routed around — `Datatypes::application` reads a constructor that is a built-in term, `Datatypes::instance` normalises the bound sort so `Seq Int` and `Seq(A)` reach one declaration, and the four laws are the prelude's one copy over Lean's `List` (`Ledger.seq_*`) rather than a second inductive or a second block |
| `cons_inj` | yes | retired: `data_inj` reads the same spine, because the declaration's `cons` is `Term::Cons` |
| `nth_cons_zero` | no | its subject is the built-in `nth` term former, and the declared `Seq`'s reader is `Nth(l, k, d)` — a parametric declaration cannot carry a `Z`-valued reader (`A is not Int`) |
| `nth_cons_succ` | no | the same |
| `nth_append_left` | no | the same |
| `nth_append_right` | no | the same |
| `append_length` | no | the same: `Length_append` is the declared sort's law, and no equation turns `length(append(xs, ys))` into it |
| `cond_pos` | no | `cond` is a term former at every sort, not a definition over one clause list |
| `cond_neg` | no | the same |
| `repeat_succ` | no | `repeat` steps on a **count**, not on a constructor's field; E2's measure form descends on a measure of an integer *parameter*, and `repeat(a, k)` is not a recursion the declaration reads |
| `repeat_length` | no | the same |
| `repeat_nth` | no | the same |
| `repeat_nonpos` | no | the same |
| `product_repeat_succ` | yes | retired: `Pow` is a measure definition and its equation `Pow_eq_succ` replaces the citation `Pow(a, k + 1) = a * Pow(a, k)` (`std/int/valuation.ledger`) |
| `product_equal` | yes | retired: `Pow_eq_zero`/`Pow_eq_succ` replace the citation `Pow(a, k) = 1`; no rule reads a product equality at variables |
| `gfold_cons` | no | `gfold` is a term former used in `std/algebra/power.ledger` (`PowG(A, O, e, g, k) = gfold(A, O, e, repeat(g, k))`, `nth(gfold(…), i)`), and a relation is not a term, so the relation form states the fact and converts nothing |
| `gfold_equal` | no | the same conversion, plus `Gfold_functional` where the rule has `congrArg` |
| `powers_length` | yes | retired: `PowSeq` is a definition by the stated measure `k`, and `PowSeq_length` is proved by `Induction` |
| `powers_nth` | yes | retired: `PowSeq_nth` is proved by `Induction` over the same definition |
| `of_fn_length` | no | `of_fn` takes a term family with a **free index**, which is neither a field nor a relation |
| `of_fn_nth` | no | the same |
| `filter_in` | no | its subject is the built-in `filter(xs, x, P)` term former over a subterm formula, not the relation `Filter(R, xs, ys)`; the term former's replacement needs the `the`-description at an opaque element sort, which `Map`'s refusal records (`Int is not A`) |
| `filter_out` | no | the same |
| `filter_distinct` | no | the same |

Twenty-four of the sixty-nine rules at that measurement are in that table, which is the set the four
items were aimed at. The other forty-five are the logic and set rules, the three datatype rules, the
arithmetic oracles, `relation_induction`, and the set and pair rules — none of them states a fact
about a definition, so no item could retire one. `Inter`, `Diff`, `Compl` and `Prod` add no rule
either: a comprehension's members are `comprehend_in`/`comprehend_out` and a pair set's are
`pair_in`/`pair_out`.

### What each stage measured

Each stage paragraph below is the measurement at that time; §Final tally is the current state.

**E1 — `match` reads the sequence's clauses.** 8 definitions and 8 equation lemmas in
`std/data/seq.ledger` (`Sum`, `Concat`, `Rev`, `Filter` and their equations), 7 laws, `rules` stayed
68 at that point. The measurement: of the 17 blocked `seq_*` rules, the three classes needed a
definition *and* still need E2's or E3's form, because the rule's subject is the built-in term
former and not the definition.

**E2 — the measure form.** Landed: `ast::Clauses::Integer`, the `decreasing` declaration, the refusal
(two fixtures) and the acceptance (`tests/functions/int_pow.ledger`); `rules` stayed 68, `std/`
untouched at 1,137 declarations. The measurement: a Lean `def` with `termination_by` does not reduce
definitionally, so the release gate refused at `std/int/valuation.ledger:306` — `Induction`'s
hypothesis is `… = Pow a k * Pow a 0` in Lean and `… = Pow a k * 1` in the kernel. At that stage
`Pow` therefore stayed `product(repeat(a, k))` and `Div`, `Gcd` stayed lemmas; G1/G2 later landed
all three definitions and retired the two product rules (§Final tally).

**E3 — `relation`.** Landed: the declaration, `Reachable` and `Closure`, three laws, and
`relation_induction` — `rules` 68 → 69. The measurement: `relation_induction` *is* the declaration's
recursor (`Reachable.rec`), so elimination adds no trusted item; and at that stage the four
`gfold_*`/`product_*` rules stayed rules because their subject is a **term former** whose usage count
is the blocker — `gfold` appeared in 82 declarations of `std/algebra/power.ledger` and `product`
across the 35 declarations of `std/int/valuation.ledger` at that measurement — not the form of the
fact, which each rule's row above shows a relation stating; G1/G2 later retired the two product rules
(§Final tally).

**E4 — set algebra.** Landed: `std/set/algebra.ledger`, 13 declarations — `Inter`, `Diff`, `Compl`,
`Prod`, their four membership laws, and five algebra laws — with no rule added. The measurement is
that the rewrite is **statement-level and costs no declarations**:

| file | before | after | what changed |
| --- | --- | --- | --- |
| `std/set/algebra.ledger` | — | 13 | new: the four terms and their nine laws |
| `std/set/relation.ledger` | 46 | 46 | `Is_partition`'s overlap conjunct is `some x in Inter(C, D): x in A`, one bound variable instead of two memberships beside each other |
| `std/set/function.ledger` | 34 | 34 | `Mixed` states the class map at `Prod(Z, power_set(Z))` |
| `std/algebra/hom.ledger` | 9 | 9 | `Embed` and its three statements write `Prod(Z, Rat)` |
| `std/set/cardinality.ledger` | 76 | 76 | unchanged |
| `std/set/subsets.ledger` | 38 | 38 | unchanged |
| `std/set/image.ledger` | 29 | 29 | unchanged |
| `std/algebra/finite.ledger` | 31 | 31 | unchanged |
| the other 40 files | | | unchanged |
| `std/` total | 1,142 | 1,155 | 973 → 982 proved, 0 refused, 0 attributed |

No lemma was deleted: none existed to unfold one of the four combinations, because none of them
appeared as a term in the tree. The reason is measured rather than assumed — the kernel's `&` and
`-` already parse as set terms and have no introduction or elimination rule, so a proof that needed
one wrote `all x in A: x in B` or a comprehension instead, and where the tree spells disjointness it
writes `all x in D: !(x in C)`, which `all_elim` and `not_elim` read in two steps against the three
`Inter(D, C) = {}` would take. So the four terms are the library's spelling from here on, not a
shortening of what was already written: the plan's "smallest item, largest readability win" was the
one claim in this document the tree did not confirm.

## Stages

Each stage below records the state at that stage; §Final tally is the current state.

**E1 — definitions over the sequence.** Landed: `match` reads the built-in's two clauses, and
`std/data/seq.ledger` carries `Sum`, `Concat`, `Rev` and `Filter` (a relation) with `Sum_concat`,
`Concat_assoc`, `Concat_zero`, `Rev_concat`, `Rev_involutive`, `Sum_rev` and `Filter_length`. The
`Sum` line checks and reduces. Nothing was retired at that stage: the per-rule table records
`of_fn_*` and `filter_*` as blocked then, and the later `PowSeq` definitions retired `powers_*`
(§Final tally).

**E2 — well-founded recursion.** The measure form, its refusal, `Pow`/`Div`/`Gcd` as definitions, the
rules they replace retired and counted. At that stage the form and its refusal landed (below); the
three definitions did not land then, and the measurement says why; G1/G2 later landed them (§Final
tally).

**E3 — inductive relations.** Landed: the `relation` form, its least-fixed-point justification,
`Reachable` and `Closure` over a declared sort, and the three laws the form states. The `gfold_*`
and `product_*` classes were expressible as relations and at that stage stayed rules, for the reason
the measurement below records; G1/G2 later retired `product_repeat_succ` and `product_equal` (§Final
tally).

**E4 — set algebra.** Landed: intersection, difference, complement and product as terms with their
four membership laws and five algebra laws in `std/set/algebra.ledger`, three files re-spelled to
use them, and no rule added.

**E5 — the record.** The retired-rule table above, the counts, and the boundary written down: no
function sort, no lambdas, no quantification over functions; mutual and nested recursion refused with
messages.

## Acceptance for the whole

- `ledger check std/main.ledger` 0 refused, 0 attributed; `--audit` `backend: check`, no `unbacked`.
- No `axiom`, no `source: lean:`/`from: lean:`, `primitives` 5; `ledger rules` changes only by
  retirement, each recorded.
- Every definition's equations are definitional (`eq_refl` closes each left side) and the emitted Lean
  agrees equation-for-equation, diffed the way `crates/certify/tests/functions.rs` already does for the
  whole tree.
- The release gate is green with the new definitions emitted, and every count in `README.md`, `docs/`
  and `crates/cli/tests/tree.rs` equals the binary.

## Two stale statements, corrected

`docs/plan/expressiveness.md` §4 wrote `symbol Pow … from: lean:Test.Seq` with "Lean proves its
laws" — the pins are zero and `Pow`, `Min`, `Max` are `def`s today; §4 now states the tree's three
`def`s and the zero. Its "Out of scope" listed mixed-sort ordered pairs, which
`docs/plan/product-sort.md` landed; the item is now recorded as closed, with
`std/set/function.ledger`'s `Mixed` as the use site. Both were the class of defect the last audit
found (a live claim contradicting the tree), and the same read of the file found one more: its §3
said mixed-sort pairs "are not needed", which the landed product sort contradicts; that sentence
now states the product-sort spelling. Its counts (68 rules, 1,137 declarations) were the tree's then:
69 and 1,155 at the time, 67 and 1,155 after the sequence item, and 38 and 1,339 at §Final tally.

## Measured: E1 did not close the three rule classes

This is the stage measurement at that time; §Final tally is the current state.

E1 landed `match` on the sequence (route (b): `ast::Clauses` is the clause list a `match` reads, so
`def Sum(xs : Seq Int) : Int = match xs with …` checks, reduces, and emits `List.nil`/`List.cons`
patterns), with `Sum`, `Concat`, `Rev` and `Filter(R/2, …)` as definitions, eight equation lemmas, and
seven laws (`Sum_concat`, `Concat_assoc`, `Concat_zero`, `Rev_concat`, `Rev_involutive`, `Sum_rev`,
`Filter_length`). `ledger rules` stayed **68** at that stage: none of the seven rules below was
retired then, and each has a measured reason; the `PowSeq` definitions later retired `powers_length`
and `powers_nth` (§Final tally).

| rule | why the definitions do not replace it |
| --- | --- |
| `powers_length`, `powers_nth` | retired later (§Final tally): `PowSeq` is a definition by the stated measure `k` and both laws are proved by `Induction` |
| `of_fn_length`, `of_fn_nth` | `of_fn` takes a term family with a **free index**, not a relation — that is E3's form |
| `filter_in`, `filter_out`, `filter_distinct` | their subject is the built-in `filter(xs, x, P)` **term former** over a subterm formula, not `Filter(R, xs, ys)`; replacing them needs the term former to be a definition, which the `the`-description over an opaque element sort cannot give |

Route (a) — registering the built-in sequence as a declared sort, so `seq_induction` becomes
`data_induction` — was blocked by three measured points, and the sequence item solved each one rather
than routing around it: the registration accepts a constructor that is a built-in term
(`Datatypes::application` reads `Term::Nil` and `Term::Cons`), `data_induction` reaches the declaration
from the binder set through `Datatypes::instance`, so `Seq Int` and `Seq(A)` are one declaration at two
elements, and the four laws are the prelude's one copy over `List` (`List.rec`, `List.cons.injEq`,
`List.noConfusion`, `List`'s cases) rather than a second `seq_principle` over the sort Lean declares.

## Measured: E2's measure form landed, its three definitions did not

This is the stage measurement at that time; §Final tally is the current state.

Landed: `def F(… ) : S decreasing <Z-expression> = match p with …` where `p` is an integer parameter,
whose `match` reads the integer's two clauses — `nonpos` (every `k` at most zero) and `succ(m)`
(every `k` one more than a non-negative `m`). `ast::Clauses::Integer` is that clause list, beside the
declared sort's and the sequence's. The kernel accepts the definition only when, for every recursive
call, it proves `0 ≤ m(call)` and `m(call) < m(args)` from the clause's guard and the `cond`
conditions around the call, by `ring` (a polynomial system) and `arith` (one variable); anything else
is refused with the call and the measure named. Two fixtures pin the refusal
(`function_measure_not_decreasing`, `function_measure_missing`), one pins the acceptance
(`tests/functions/int_pow.ledger`), and the emitted Lean is an `if` with `termination_by` and
`decreasing_by omega`. `std/` is untouched: 1,137 declarations, 970 proved, 68 rules, 5 primitives.

What blocked `Pow`, `Div` and `Gcd` as `std/` definitions is the emission, not the kernel. A Lean `def`
with `termination_by` does not reduce definitionally — measured, `Pow 2 0 = 1` fails by `rfl` and by
`decide` — while the kernel does reduce `Pow(a, 0)` to `1`. Every emitted statement the kernel reduced
therefore differs from the one Lean computes for the same term, and the release gate refused at
`std/int/valuation.ledger:306`: `Induction`'s hypothesis is `… = Pow a k * Pow a 0` in Lean and
`… = Pow a k * 1` in the kernel. Converting `Pow` needs one of two emitter changes, neither of which is
a kernel change: emit the definition as a structural recursion on a `Nat` view (`Pow a k = PowGo a
k.toNat`) so literal exponents reduce in Lean too, or emit the equation lemmas Lean's `simp` reads and
have the translation cite them instead of relying on definitional equality. Two measurements bound the
first: `(k+1).toNat` does not reduce, so a symbolic successor still differs, and `Pow_add_univ_step` is
exactly such a case. So at that stage `Pow` stayed a macro over `product(repeat(a, k))` and `Div`,
`Gcd` stayed lemmas; nothing was retired then, and `rules` stayed 68. The F2 measurement below extends
it to `Div` and `Gcd` at any sort, to the declared-sort route, and to the one line of that emission
this pin refuses; G1/G2 then made all three definitions and retired `product_repeat_succ` and
`product_equal` (§Final tally).

## Measured: E3 landed, and the four blocked rules stayed rules at that stage

This is the stage measurement at that time; §Final tally is the current state.

Landed. `relation Name(R/2, a : List, b : List) =` and one clause per line, each clause an
implication whose right side is the relation applied to its tuple; the clauses are a monotone operator
on the powerset of the tuple sort, so the relation is its least fixed point and the justification is
`data`'s initiality item read one level up (`docs/shape.md` §2.4, "Inductively defined relations").
The kernel's `Relations` refuses a column with no sort, a conclusion that is not the relation applied
to its own tuple, a premise that is more than one statement, a variable no column or clause binder
gives a sort, and a relation parameter whose clauses do not fix its argument sorts. Introduction is
the clause: the least fixed point contains every instance, so a proof cites `<relation>_<clause>`,
which is one theorem per clause in the emission. Elimination is the new rule
`relation_induction` — `rules` 68 → 69 — whose conclusion states the motive at the relation's own
tuple and whose givens are the clauses with each recursive premise replaced by the motive at that
premise's tuple; it is the declaration's recursor and Lean checks the same recursor as its
`inductive`'s `rec`, so it is no axiom. `std/data/relation.ledger` carries `Reachable(R/2, a, b)` and
`Closure(R/2, xs, ys)` — the second closing over a relation on the *element* sort, so its clauses
recurse in a column the relation never names, and its conclusion applies a constructor — with
`Reachable_refl`, `Reachable_trans` and `Length_closure`, the last the law a structural recursion
states through a relation. `std/` was then 1,142 declarations, 973 proved, 69 rules, 5 primitives, 0
refused and 0 attributed.

The four rules the P5 measurement blocked on "the operation is a function argument", one line each:

| rule | is its fact a theorem over a relation? | what blocks retiring it |
| --- | --- | --- |
| `gfold_cons` | yes: `Gfold(A, O, e, xs, v)` with `\| nil: Gfold(A, O, e, nil, e)` and `\| cons: Gfold(A, O, e, xs, v) && O(v, x, w) => Gfold(A, O, e, cons(x, xs), w)` states it, and the fact is that clause's introduction — the `some z in A` the rule chooses from is the relation's one more column | `gfold` is a *term* former: `std/algebra/power.ledger` writes `PowG(A, O, e, g, k) = gfold(A, O, e, repeat(g, k))` and `nth(gfold(…), i)` (82 declarations at that measurement), and a relation is not a term, so re-pointing means converting `PowG` and every law about it to the value-variable form |
| `gfold_equal` | yes, once `Gfold` is single-valued: `Gfold(…, xs, v) && Gfold(…, ys, v) => xs = ys` is not the law, and the law `xs = ys => Gfold(…, xs, v) => Gfold(…, ys, v)` is one substitution, so the content is the relation's | the same term-former conversion, plus `Gfold_functional` (two folds of one sequence are one value) where the rule has `congrArg` — the relation states it and proves it, and `std/` has no relational fold to state it about |
| `product_repeat_succ` | yes: `Product(xs, v)` with `\| cons: Product(xs, v) && w = x * v => Product(cons(x, xs), w)`, then the fact is `Product(repeat(a, k), v) => Product(repeat(a, k + 1), v * a)`, proved by the elimination over `repeat` | at that stage `product` was `Term::Product` and the one citation (`std/int/valuation.ledger`, `Pow(a, k + 1) = a * Pow(a, k)`) was a *term equation* about the macro `Pow`; G1/G2 retired this rule by making `Pow` a measure definition (§Final tally) |
| `product_equal` | yes, the same relation: `xs = ys => Product(xs, v) => Product(ys, v)` is one substitution | at that stage `std/int/valuation.ledger` had `Pow(a, k) = 1` as a term equation; G1/G2 retired this rule with `Pow`'s definition (§Final tally) |

At that stage nothing was retired; each of the four facts was expressible as a relation clause or a
one-step substitution, and what stood between the fact and the rule was the term former, not the
form. G1/G2 later retired the two product rules; the two `gfold_*` rules remain rules (§Final tally).

## Measured: F2 — `Pow`, `Div` and `Gcd` as definitions

This is the stage measurement at that time; §Final tally is the current state.

At that measurement `Pow`, `Div` and `Gcd` were not definitions in `std/int`, and the measurement
below separates what `std/` decides from what Lean's equation compiler decides. `ledger rules` was
**67** before and after, `primitives` 5, `std/` 1,155 declarations and 982 proved, 0 refused, 0
attributed; no rule was retired then.

**One defect the measurement found is fixed.** A definition on the integer emitted
`termination_by (a, k) => (k).toNat`, which Lean v4.35.0 refuses — *"2 parameters bound in
`termination_by`, but the body of `Pow` only binds 0 parameters"*: the binder list is read only for a
definition written as a matcher. `emit::termination_text` writes the measured term alone,
`termination_by (k).toNat`, and `crates/certify/tests/functions.rs` builds the emitted module under the
pin (`the_measured_definition_builds_in_lean`) beside a text check on the line
(`the_measured_definition_writes_a_termination_lean_reads`). No `decreasing` definition stood in
`std/`, which is why the release gate never reached that line.

**The representations, and the two equations each must close.** The kernel closes `Pow(a, 0) = 1` by
the `nonpos` clause and `Pow(a, k + 1) = a * Pow(a, k)` by the `succ` clause at a non-negative `k`;
both were measured in Lean against each representation below, a `rfl` where `rfl` closes and a
`fail_if_success rfl` plus a real proof where it does not:

| representation | `Pow 2 0 = 1` | `Pow a (k + 1) = a * Pow a k`, `0 ≤ k` |
| --- | --- | --- |
| `if k ≤ 0 then 1 else a * Pow a (k - 1)` with `termination_by k.toNat` — the emitter's own form | no `rfl`; `simp [Pow]` | no `rfl` |
| `Pow a k = PowNat a k.toNat`, `PowNat` structural on Lean's `Nat` | `rfl` | no `rfl`: `(k + 1).toNat` is `k.toNat + 1` by `omega`, then `cases k` |
| `def Pow (a : Int) : Nat → Int`, structural on the declared sort | `rfl` | `rfl` |
| `Div` by repeated subtraction on `Nat`, `termination_by a` | `DivGo 7 2 = 3` no `rfl` | — |
| `Gcd` by Euclid on `Nat`, `termination_by b` | `GcdGo 12 18 = 6` no `rfl` | — |

The second row is the whole of the integer route: `Int.toNat` does not commute definitionally with
`+ 1`, so the kernel's `succ` equation is a theorem there and not a definitional equality. The third
row is the control — a declared sort's constructor is what makes `rfl` work, at a symbolic field too —
and it is where the names cannot go:

- `Pow` on a declared `Nat` closes both equations by `rfl`, but its exponent is then a `Nat`, and
  `Pow(` is written 1,422 times in seven `std/` files at `Int` exponents
  (`valuation` 192, `binary` 151, `rsa` 112, `factorization` 109, `subsets` 105, `fermat` 95,
  `cardinality` 1). `Pow_nonpos_at` (`!(0 < k) => Pow(a, k) = 1`) has no `Nat` form at all, so the
  statements do not survive the migration unchanged: the goal's blocker rule keeps the rule.
- `Div` and `Gcd` are blocked one step earlier, at any sort: their recursive call is on `a - b` and
  `a % b`, no constructor's field, so even a `Nat`-indexed definition is a well-founded one — and a
  well-founded `def` is not definitionally reducing at any argument, a literal included (first row).

So at that stage `product_repeat_succ` and `product_equal` stayed rules, `Pow` stayed
`product(repeat(a, k))`, and `Div`/`Gcd` stayed the lemmas and predicates
`std/int/division.ledger` and `std/int/gcd.ledger` carry — `Division` is an existential statement
and `Is_gcd` a predicate, so neither file held a rule to retire. Nothing in `ledger rules` is a
`division` or `gcd` fact. G1/G2 then made all three definitions, moved `Div` and `Gcd` into those two
library files, and retired the two product rules (§Final tally).

## Landed: G1 and G2 — the measure definitions' equations are emitted theorems

`Pow` in `std/int/valuation.ledger` is now `def Pow(a : Int, k : Int) : Int decreasing k`; `Div`
in `std/int/division.ledger` and `Gcd` in `std/int/gcd.ledger` are the same form (decreasing on the
dividend and on the second argument; each call is bounded by the `cond` guards its arm assumes, so
the measure check is unchanged from E2).

A definition that states a measure emits its equations as `@[simp]` theorems beside its `def`:
`<name>_eq_nonpos`, `<name>_eq_succ_pos` (at `0 < k`), `<name>_eq_succ` (at `k' + 1`) and
`<name>_eq_zero`. Lean's equation compiler reads the recursion as a theorem and not a definitional
equality, so the emitter writes the statements in the tree's written form (a measure definition's
equations are not reduced in an emitted statement) and each emitted step re-reads a goal or a cited
fact through those theorems where the kernel reduced it. `Pow 2 3 = 8` is decided in Lean from
them (`Pow_8` in `crates/certify/tests/functions.rs`, which takes the three definitions from the
library files).

The two rules the definition replaced are retired: `product_repeat_succ` and `product_equal`
(`rules` 67 → 65; `primitives` 5; after moving `Div` and `Gcd` into `std/int`, `std/` 1,339
declarations, 1133 proved, 0 refused, 0 attributed).
The two citations in `valuation` — `Pow(a, k + 1) = a * Pow(a, k)` and `Pow(a, k) = 1` — are
`eq_refl` over the definition's equations. No `division` or `gcd` rule existed to retire: `Division`
is a definition and `Is_gcd` a predicate. The kernel's rewrite now reads the hypotheses a block
assumes beside a lemma's premises, and a premise naming a bound variable does not decide a clause
inside that binder; both are what make `Pow` reduce where the tree's proofs read it and nowhere else.

## Final tally

This is the tally at the end of this revision. The tree's counts are in
`docs/plan/expressiveness-next3.md` §Final tally, and that section is the one to read.

The binary at the tip: **38 rules** (from 69 at the start of this revision), `primitives` 5, `std/`
**1,339 declarations**, 1133 proved, 0 refused, 0 attributed. `Pow` lives in
`std/int/valuation.ledger`, `Div` in `std/int/division.ledger` and `Gcd` in `std/int/gcd.ledger`,
each a measure definition whose equations are emitted `@[simp]` theorems.

Six rules retired, each with its replacement:

| rule | replaced by |
| --- | --- |
| `seq_induction` | `data_induction` over the declared `Seq` |
| `cons_inj` | `data_inj` over the declared `Seq` |
| `product_repeat_succ` | `Pow`'s equation `Pow_eq_succ` |
| `product_equal` | `Pow`'s equation `Pow_eq_succ` at equal arguments |
| `powers_length` | `PowSeq_length`, by `Induction` over the definition `PowSeq` |
| `powers_nth` | `PowSeq_nth`, by `Induction` over the same definition |

Five kept, with the statement that a definition or relation cannot carry unchanged:

| rule | statement | blocker |
| --- | --- | --- |
| `gfold_cons` | `some z in A: Is_op(O, gfold(A,O,e,xs), x, z) => Is_op(O, gfold(A,O,e,xs), x, gfold(A,O,e,cons(x,xs))) && gfold(A,O,e,cons(x,xs)) in A` | `PowG` is defined by `gfold` and `power.ledger` uses `gfold` as a term |
| `gfold_equal` | `xs = ys => gfold(A,O,e,xs) = gfold(A,O,e,ys)` | same |
| `of_fn_length` | `0 < k || 0 = k => length(of_fn(k,j,b)) = k` | `of_fn` takes a term family with a free index |
| `of_fn_nth` | `i in Range(k) => nth(of_fn(k,j,b), i) = b[j := i]` | same |
| `filter_in`, `filter_out`, `filter_distinct` | the three generic `filter(xs,y,F)` laws | the formula parameter `F` is neither a value nor a relation, and the membership-only `Filter` would weaken the statement |

The three earlier sections of this file ("Measured: E1…", "Measured: E2…", "Measured: F2…") record why
each stage landed the mechanism without the retirements it planned; the two sections after them record
what G1–G4 then did.
