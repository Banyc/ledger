# The rest of first-order expressiveness, after 63 rules

Six rules were retired by definitions (`seq_induction`, `cons_inj`, `product_repeat_succ`,
`product_equal`, `powers_length`, `powers_nth`) and three forms added: a definition by structural
recursion, a definition by a stated measure whose equations are `@[simp]` theorems, and a `relation`
(least fixed point) with its elimination rule.

What is left is one shape, repeated: **the sequence's operations are still keywords, not definitions**,
and so are the set term formers. A keyword has no equations the kernel can rewrite, so every fact
about it has to be a rule. The rule list at the tip (63) carries eighteen such rules for the sequence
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
induction on the first list, `repeat_nth` by induction on `k`), and the keyword forms are either
retired in favour of the definitions or kept as *notation* that elaborates to them — the second is
what keeps `std/seq` and every `nth(xs, k)` site unchanged.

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
