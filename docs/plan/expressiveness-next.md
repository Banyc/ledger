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

A definition matches on a **declared** sort; the built-in sequence's constructors are not ones `match`
can read. So `Sum`, `Concat`, `Rev`, `Map` over a sequence, `Filter`, `Powers`, `Of_fn` have no
definitions — they exist as *rules*, and the ones that do not exist as rules cannot be written at all.

This is the measured cause of most of the P5 blocked list. Of the 17 blocked `seq_*` rules,
`powers_*`, `of_fn_*` and `filter_*` need exactly this: "a definition over the sequence". The other
classes need items 2 and 3.

**The fix** is to make the built-in sequence *be* the declared sort: P5 already shows the machinery
works (`data Seq(A) = nil | cons(A, Seq(A))` declares, recurses, and its principle is emitted). Then
`Seq`'s facts stop being rules and become the four laws plus definitions, and `seq_induction` becomes
`data_induction`. The constraint is that `Seq` is used everywhere in `std/`: the migration has to be a
train that keeps the tree at 0 refused, or a second sort beside the built-in that the library is moved
onto before the built-in's rules are retired.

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

**E1 — definitions over the sequence.** Make `match` read the sequence (declare it, or teach `match`
the built-in's constructors), then `Sum`, `Concat`, `Rev`, `Filter` as definitions with their laws,
`Seq`'s facts as the declaration's four laws. Acceptance: the `Sum` line at the head of this plan
checks, and `powers_*`/`of_fn_*`/`filter_*` facts are derived rather than ruled.

**E2 — well-founded recursion.** The measure form, its refusal, `Pow`/`Div`/`Gcd` as definitions, the
rules they replace retired and counted.

**E3 — inductive relations.** The `relation` form, its least-fixed-point justification, `Reachable` and
`Closure` over a declared sort, and the `gfold_*`/`product_*` classes re-derived as relations.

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
