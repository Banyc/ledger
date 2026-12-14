# Proofs over the declared datatypes

`data` now declares a sort with its four laws. Nothing can yet be *computed* with one. This is the
plan for the library of proofs that comes next, and for the one mechanism it needs.

## 1. What can be written today, and what cannot

A `data` declaration gives the sort, its constructors, and the principle
(`X_induction(P/1)`: one given per constructor, the premises being the recursive fields). With those,
a proof may state any property whose recursion *is* the principle:

```
data Tree(A) = leaf | node(Tree(A), A, Tree(A))

lemma Tree_leaf_or_node:
  prove: all u in Tree(A): u = Tree_leaf || some l in Tree(A): some x in A: some r in Tree(A): u = Tree_node(l, x, r)
```

What cannot be written is any fact that mentions a *function of the structure*. `all l in List(A):
Length(l) = n` needs `Length`, and a `def` here is a non-recursive abbreviation, so `Length` has no
definition. That is the whole gap: the language can now say "every tree is a leaf or a node", but not
"every tree has a size".

## 2. The mechanism to add: definitions by structural recursion

Recommendation: **definitions**, not relations.

```
def Length(l : List(A)) : Int =
  match l with
  | nil => 0
  | cons(x, xs) => 1 + Length(xs)
```

- **The kernel** accepts the declaration as a definition whose equations are rewrite rules, on one
  condition: every recursive call is on a *field of the same sort* of the pattern being matched. That is
  structural recursion, and it is what makes the definition total — there is no well-founded measure to
  invent and no termination obligation to prove, because a constructor's field is strictly smaller than
  the value it came from by construction.
- **The justification** is the sort's initiality, the same item the induction schema already rests on:
  a structural recursion is the unique homomorphism out of the initial algebra. So this adds no new
  trusted item, only a new *form* for terms the schema already licenses.
- **The emission** is Lean's own `def` with `match`, so Lean's kernel checks the equations and the
  termination itself. The one thing the ledger kernel must get right is that its rewrite is the same
  function Lean elaborates; equality by reduction is then definitional on both sides.
- **First-order is untouched.** A defined function is a *term former*, not a quantifiable object: no
  parameter is a function, nothing ranges over relations, and every formula stays first-order. The
  distinction matters — `Function` as a *sort* would be second-order; a defined symbol is not.

Recorded alternative, in case definitional equality turns out to be the wrong basis: **inductively
defined relations** (`Length` as the least relation closed under `(nil, 0)` and `(cons(x, xs), 1 + n)`
from `(xs, n)`). That stays inside pure first-order logic with no new term form, at the cost that every
use needs an induction to invert the relation instead of a rewrite. It is the fallback, not the plan.
Taken at P2 for `Map` only, in this definition form: a `def` with no result sort whose arms are
statements. That keeps the rewrite the plan wants; §5 records the measurement.

## 3. The curriculum

Each stage is a real library, in the order that makes the next one cheap.

**P2 — `List(A)`.** `Length`, `Append`, `Reverse`, `Map`, then their laws: `Length_append`,
`Append_assoc`, `Reverse_involutive`, `Length_map`. What it demonstrates: a definition over two
arguments, one over a function argument expressed as a relation (`Map` takes a relation on elements),
and induction with two hypotheses on one constructor.

**P3 — `Nat`.** `Add`, `Mul`, then `Add_comm`, `Add_assoc`, `Mul_comm`, `Mul_distrib`. What it
demonstrates: nested induction (commutativity needs an inner induction inside the step), and the bridge
to `std/int` — `Nat` values are not `Z`, so a lemma that relates `To_int(n)` to `n : Z` is what lets the
existing arithmetic and the new datatype be used together. Without that bridge `Nat` is an island.

**P4 — `Tree(A)`.** `Size`, `Depth`, `Mirror`, `Flatten` (into `List(A)`), then `Mirror_involutive`,
`Length_flatten`, `Size_flatten`. What it demonstrates: two recursive fields in one step, and a
definition whose result is another declared sort.

**P5 — measure `Seq`.** Declare the sequence, re-derive the facts the `seq_*` rules carry (`nth`,
`length`, `append`, `distinct`, the induction itself), and see how much of the built-in the datatype
carries. Measured at `std/data/seq.ledger`; nothing is retired.

The name `Seq` is a keyword (`parse::lexeme`'s `KEYWORDS`), so `data Seq(A)` is refused at the parser
(`a declaration was expected`) and never reaches the kernel. The declaration is
`data Sequence(A) = nil | cons(A, Sequence(A))`: the clause names are the built-in terms and collide
with nothing, since a constructor's term is `Sequence_nil`/`Sequence_cons`.

A *parametric* declared sort cannot carry a `Z`-valued reader. Three refusals, verbatim:
`cond takes two arms at one sort, and they are A and Int` (`def Nth(l, k) : Int`); `A is not Int`
(`x * Product(xs)`); `definition Nth argument 3 has sort Int, and its signature says A` (`Nth(l, k,
0)` where `l : Sequence`). So the reader is `Nth(l, k, d) : A`, total with the element the caller
supplies at an index the sequence does not have, and `Distinct(xs, d)` carries the same default. The
built-in `nth` is a family indexed by the element sort and total only inside `Range(length)`, which
is why two of its rules carry a guard.

`crates/kernel/src/rules/sequence.rs` holds two rules; `ledger rules` prints 68 blocks; twenty-four
of the sixty-eight name a sequence term or the sequence sort.

| rule | what it carries | class |
| --- | --- | --- |
| `seq_induction` | the principle at one `Seq T` | (a) `data_induction` |
| `cons_inj` | `cons(a, xs) = cons(b, ys) => a = b && xs = ys` | (a) `data_inj` |
| `nth_cons_zero` | `0 = k => nth(cons(t, xs), k) = t` | (b) `Nth_zero` |
| `nth_cons_succ` | `k in Range(length(xs)) => nth(cons(t, xs), k + 1) = nth(xs, k)` | (b) `Nth_cons_succ` |
| `nth_append_left` | `k in Range(length(xs)) => nth(append(xs, ys), k) = nth(xs, k)` | (b) `Nth_append_left` |
| `nth_append_right` | `k in Range(length(ys)) => nth(append(xs, ys), length(xs) + k) = nth(ys, k)` | (b) `Nth_append_right` |
| `append_length` | `length(append(xs, ys)) = length(xs) + length(ys)` | (b) `Length_append` |
| `distinct` (a definition, no rule) | no two indices below the count read one entry | (b) `Distinct` |
| `cond_pos`, `cond_neg` | `c => cond(c, a, b) = a` and its failing case | (c) a term former of every sort |
| `repeat_succ` | `0 <= k => repeat(a, k + 1) = cons(a, repeat(a, k))` | (c) a count, not a field |
| `repeat_length` | `0 <= k => length(repeat(a, k)) = k` | (c) a count |
| `repeat_nth` | `i in Range(j) => nth(repeat(a, j), i) = a` | (c) a count |
| `repeat_nonpos` | `!(0 < k) => repeat(a, k) = nil` | (c) a count |
| `product_equal` | `xs = ys => product(xs) = product(ys)` | (c) `A is not Int` |
| `product_repeat_succ` | the product of one more copy | (c) a count and `product`'s sort |
| `gfold_cons`, `gfold_equal` | the fold's step and its congruence | (c) the operation is a function argument |
| `powers_length`, `powers_nth` | the count and index of `powers` | (c) a count, an operation, `repeat` |
| `of_fn_length`, `of_fn_nth` | the count and index of `of_fn` | (c) the entry is a term with a free index |
| `filter_in`, `filter_out`, `filter_distinct` | the three filter laws | (c) the kept set is a subterm formula |

Class totals over those twenty-four rules and `Distinct`: two (a), five rules and one definition
(b), seventeen (c). The built-in carries no fact a definition cannot
restate; what blocks the rest is the *term former* each rule is about — `repeat`, `powers`, `of_fn`
and `filter` take a count or a formula where a structural recursion takes a field, and `gfold` takes
its operation as a function argument, which first-order forbids. `product_equal` is blocked by the
payload sort alone.

## 4. Stages and their acceptance

**P1 — the definition form.** Parser and ast for `def f(x : S) : T = match …`; the kernel's equations and
its structural-recursion check (refusing a call on anything but a field of the matched value, with a
message naming the call and the field); the emitter's `def` with `match`; a refusal fixture for a
non-structural recursion (`def F(l) = F(cons(x, l))`). Acceptance: `Length` on `List(A)` checks, its two
equations hold by `eq_refl`, and Lean builds the same `def`.

**P2–P4, per stage.** Each definition and law emits and certifies; every law's proof is one citation of
`X_induction` per shape with the step discharged from the definition's equations; the audit prints
`backend: check` with no `unbacked` line; `primitives` stays 5 and no axiom appears; `std/main.ledger`
stays 0 refused and 0 attributed; counts reconciled to the binary.

**P5.** The sequence declared, the `seq_*` rules' facts re-derived from it where a parametric
declaration can state them, and every rule classified with the mechanism that would be needed for the
ones it cannot. `std/seq` keeps checking: the declaration sits beside the built-in and no rule is
retired, so `ledger rules` stays 68.

## 5. Risks

- **Totality.** Structural recursion on a constructor field is total by construction; a recursion that
  is not structural (into a term built from the value) must be *refused*, never accepted and trusted.
  The check is syntactic and must be tested with a near miss that a naive implementation would accept.
- **Definitional equality.** If the kernel's rewrite and Lean's `def` disagree on any equation, a
  "definitional" equality becomes a theorem and every proof that relied on reduction breaks. The guard
  is the byte-diff of the definition's equations against Lean's, the same discipline the cases law's
  emission already uses.
- **Function arguments.** `Map` over a relation is fine first-order; `Map` over a *function* is not, and
  the plan must not drift there. A relation-valued parameter (`R/2`) is the shape to use.
  Measured at P2, the value form cannot carry it — a definition that returns a sort takes values, so a
  predicate parameter is refused (`Map is a predicate parameter, and a definition takes values`). The
  form that can is a definition that writes *no* result sort: its arms are statements, its equations
  rewrite a statement, and its Lean is `def … : Prop`. That is §2's recorded fallback taken in the
  language's own definition form rather than as a separate relation: it stays first-order because the
  name is still a term former and not a quantifiable object. `std/data/list.ledger`'s `Map` and
  `Length_map` are that form. A list-*producing* `Map` still waits on a description term at the
  element sort (`Int is not A`), and the two refusal fixtures pin both ends.
- **`Nat` is an island without a bridge** (P3). If the bridge to `Z` proves expensive, that is a
  measurement to report, not a reason to skip it.
