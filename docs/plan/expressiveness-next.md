# What is left for first-order expressiveness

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
`Sum_concat`, `Rev_involutive`, `Sum_rev` and `Filter_length`. Induction stays `seq_induction`, since
registering the built-in as a declared sort would rewrite the three rules of `rules/data.rs` around
the same `Clauses` to reach a verdict `seq_induction`, `data_inj` and `data_disjoint` already give.
Nothing is retired: `powers_*` and `of_fn_*` step on a count and take a term family the language
cannot pass, and `filter_*`'s subject is the built-in term former, not the relation.

This was the measured cause of most of the P5 blocked list. Of the 17 blocked `seq_*` rules,
`powers_*`, `of_fn_*` and `filter_*` needed exactly a definition over the sequence; the definitions
now exist and the three classes still need items 3 and 2, which the table in `std/data/seq.ledger`
records rule by rule.

**The route taken** is the smaller one: the clauses a `match` reads, not the sort's registration.
Registering the built-in sequence as a declared sort would have to rewrite `data_inj`,
`data_disjoint` and `data_induction` around the same clauses — their terms are `Term::Nil` and
`Term::Cons`, not a constructor name, and a conclusion binds over `Term::Seq`, not a name — to reach
a verdict `seq_induction`, `data_inj` and `data_disjoint` already give at the declared sort. So the
built-in keeps its two rules and its definitions, and the four laws a declaration emits stay the
declared `Seq`'s, which `std/data/seq.ledger` states beside them.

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
repeated subtraction, `Gcd` by remainder and `Valuation` by division are not definable — they are
axiomatised in `std/int` as rules and lemmas today. That is the second-largest gap in the same sense as
item 1: a fact that should be a definition is a rule.

The extension: allow a definition whose recursive call is on a term **strictly below** the matched value
in an order the language already has (`Induction`'s well-ordering of the integers, or a measure given as
a relation), and refuse everything else. The acceptance test is that `Pow`, `Div` and `Gcd` become
definitions, their equations hold by reduction, and the rules they replace are retired with the count
recorded.

## 4. Set algebra as terms

Measured: `std/set` has no `def` for intersection, difference, complement or cartesian product as
*terms* — the operations appear only as membership characterisations inside lemmas
(`rg '^def (Inter|Union|Diff|Compl|Cart)' std/set/*.ledger` finds nothing, while `A ×ˢ B` and
`power_set` do exist as terms). Every statement about two sets is therefore written with
`all x in A: x in B` or an enumeration, which is where the length of `std/set` comes from.

These are definitions over comprehensions, so they need no new mechanism — only the terms and their
membership laws. Smallest item, largest readability win.

## 5. Retire what the four items make derivable

Each of items 1–4 moves rules from "given" to "derived". The last stage counts them: `ledger rules`
before and after, one line per rule retired and what replaced it, and a rule that cannot be retired
says what blocks it. `primitives` stays 5; nothing here adds a decision procedure.

## Stages

**E1 — definitions over the sequence.** Landed: `match` reads the built-in's two clauses, and
`std/data/seq.ledger` carries `Sum`, `Concat`, `Rev` and `Filter` (a relation) with `Sum_concat`,
`Concat_assoc`, `Concat_zero`, `Rev_concat`, `Rev_involutive`, `Sum_rev` and `Filter_length`. The
`Sum` line checks and reduces. Nothing retired — the per-rule table at the definitions names what
blocks each `powers_*`/`of_fn_*`/`filter_*` rule.

**E2 — well-founded recursion.** The measure form, its refusal, `Pow`/`Div`/`Gcd` as definitions, the
rules they replace retired and counted. Landed: the form and its refusal (below); the three
definitions did not land, and the measurement says why.

**E3 — inductive relations.** Landed: the `relation` form, its least-fixed-point justification,
`Reachable` and `Closure` over a declared sort, and the three laws the form states. The
`gfold_*`/`product_*` classes are expressible as relations and stay rules, for the reason the
measurement below records.

**E4 — set algebra.** Intersection, difference, complement, cartesian product as terms with their
membership laws, and `std/set` rewritten to use them.

**E5 — the record.** The retired-rule table, the counts, and the boundary written down: no function
sort, no lambdas, no quantification over functions; mutual and nested recursion refused with messages.

## Acceptance for the whole

- `ledger check std/main.ledger` 0 refused, 0 attributed; `--audit` `backend: check`, no `unbacked`.
- No `axiom`, no `source: lean:`/`from: lean:`, `primitives` 5; `ledger rules` changes only by
  retirement, each recorded.
- Every definition's equations are definitional (`eq_refl` closes each left side) and the emitted Lean
  agrees equation-for-equation, diffed the way `crates/certify/tests/functions.rs` already does for the
  whole tree.
- The release gate is green with the new definitions emitted, and every count in `README.md`, `docs/`
  and `crates/cli/tests/tree.rs` equals the binary.

## Two stale statements to fix on the way

`docs/plan/expressiveness.md` §4 still writes `symbol Pow … from: lean:Test.Seq` with "Lean proves its
laws" — the pins are zero and `Pow`, `Min`, `Max` are `def`s today. Its "Out of scope" still lists
mixed-sort ordered pairs, which `docs/plan/product-sort.md` landed. Both are the same class of defect
the last audit found (a live claim contradicting the tree).

## Measured: E1 did not close the three rule classes

E1 landed `match` on the sequence (route (b): `ast::Clauses` is the clause list a `match` reads, so
`def Sum(xs : Seq Int) : Int = match xs with …` checks, reduces, and emits `List.nil`/`List.cons`
patterns), with `Sum`, `Concat`, `Rev` and `Filter(R/2, …)` as definitions, eight equation lemmas, and
seven laws (`Sum_concat`, `Concat_assoc`, `Concat_zero`, `Rev_concat`, `Rev_involutive`, `Sum_rev`,
`Filter_length`). `ledger rules` stayed **68**: none of the seven rules below was retired or became a
theorem, and each has a measured reason.

| rule | why the definitions do not replace it |
| --- | --- |
| `powers_length`, `powers_nth` | `powers` steps on a **count**, not on a constructor's field — that is E2's measure form |
| `of_fn_length`, `of_fn_nth` | `of_fn` takes a term family with a **free index**, not a relation — that is E3's form |
| `filter_in`, `filter_out`, `filter_distinct` | their subject is the built-in `filter(xs, x, P)` **term former** over a subterm formula, not `Filter(R, xs, ys)`; replacing them needs the term former to be a definition, which the `the`-description over an opaque element sort cannot give |

Route (a) — registering the built-in sequence as a declared sort, so `seq_induction` becomes
`data_induction` — is blocked by three measured points, not by taste: `rules/data.rs` keys constructors by
term name (`Seq_nil`) while the built-in's are `Term::Nil`/`Term::Cons`; `data_induction` reads the bound
sort as a name (`Datatypes::named`) while `all xs in Seq Int` is `Term::Seq(Int)`; and `emit::laws_text`
would write a `Seq_principle` over Lean's `List`, which is `List.rec` already. All three would be
rewritten around the same `Clauses`, which is the follow-up if the count is worth it.

## Measured: E2's measure form landed, its three definitions did not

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
exactly such a case. So `Pow` stays a macro over `product(repeat(a, k))` and `Div`, `Gcd` stay lemmas;
nothing is retired, and `rules` stays 68.

## Measured: E3 landed, and the four blocked rules stay rules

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
states through a relation. `std/` is now 1,142 declarations, 973 proved, 69 rules, 5 primitives, 0
refused and 0 attributed.

The four rules the P5 measurement blocked on "the operation is a function argument", one line each:

| rule | is its fact a theorem over a relation? | what blocks retiring it |
| --- | --- | --- |
| `gfold_cons` | yes: `Gfold(A, O, e, xs, v)` with `\| nil: Gfold(A, O, e, nil, e)` and `\| cons: Gfold(A, O, e, xs, v) && O(v, x, w) => Gfold(A, O, e, cons(x, xs), w)` states it, and the fact is that clause's introduction — the `some z in A` the rule chooses from is the relation's one more column | `gfold` is a *term* former: `std/algebra/power.ledger` writes `PowG(A, O, e, g, k) = gfold(A, O, e, repeat(g, k))` and `nth(gfold(…), i)` in 82 declarations, and a relation is not a term, so re-pointing means converting `PowG` and every law about it to the value-variable form |
| `gfold_equal` | yes, once `Gfold` is single-valued: `Gfold(…, xs, v) && Gfold(…, ys, v) => xs = ys` is not the law, and the law `xs = ys => Gfold(…, xs, v) => Gfold(…, ys, v)` is one substitution, so the content is the relation's | the same term-former conversion, plus `Gfold_functional` (two folds of one sequence are one value) where the rule has `congrArg` — the relation states it and proves it, and `std/` has no relational fold to state it about |
| `product_repeat_succ` | yes: `Product(xs, v)` with `\| cons: Product(xs, v) && w = x * v => Product(cons(x, xs), w)`, then the fact is `Product(repeat(a, k), v) => Product(repeat(a, k + 1), v * a)`, proved by the elimination over `repeat` | `product` is `Term::Product`, and the one citation (`std/int/valuation.ledger:133`, `Pow(a, k + 1) = a * Pow(a, k)`) is a *term equation* about the macro `Pow`; re-pointing means making `Pow` a relation in a 35-declaration file and proving `Product_functional` |
| `product_equal` | yes, the same relation: `xs = ys => Product(xs, v) => Product(ys, v)` is one substitution | the same: `std/int/valuation.ledger:180` is `Pow(a, k) = 1`, a term equation |

Nothing is retired; each of the four facts is expressible as a relation clause or a one-step
substitution, and what stands between the fact and the rule is the term former, not the form.
