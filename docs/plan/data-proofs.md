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
carries. Measured at `std/data/seq.ledger`, where the nine sequence rules were retired afterwards.

The name `Seq` was the stage's first measurement, and it moved three times: `data Seq(A) = nil |
cons(A, Seq(A))` is refused no longer, since a `data` clause's sort name reads a word
(`parse::decl::declared_sort`), and its cons field is the sort being declared, a clause list being the
one position where that name shadows (`kernel::datatype::shadowed`), so the emitted inductive is
`cons : A → Seq A → Seq A` and the principle carries the hypothesis at that field. The use site came
last, and it needed a spelling rather than a rule: a sort position reads a keyword before any name
(`parse::decl::sort_atom`), so `l : Seq` is no sort name at all and `l : Seq(A)` is the built-in
family, and the surface now writes a sort as the module path that declares it and the sort's own name
— `data::seq::Seq` — which `parse::qualify` resolves against the module tree and the declared sorts and
rewrites to `Seq`. The built-in `Seq` keeps its unqualified spelling. The declaration checks and
certifies at `data.seq.Datatype.Seq`, beside the built-in `List`, and the clause names are the
built-in terms, which collide with nothing since a constructor's term is `Seq_nil`/`Seq_cons`. The
sort the library's definitions match on is `Seq`, and each `data_induction` step over it emits
`data.seq.Datatype.Seq_principle`, so no second declaration stands beside it.

A *parametric* declared sort cannot carry a `Z`-valued reader. Three refusals, verbatim:
`cond takes two arms at one sort, and they are A and Int` (`def Nth(l, k) : Int`); `A is not Int`
(`x * Product(xs)`); `definition Nth argument 3 has sort Int, and its signature says A` (`Nth(l, k,
0)` where `l : data::seq::Seq`). So the reader is `Nth(l, k, d) : A`, total with the element the caller
supplies at an index the sequence does not have, and `Distinct(xs, d)` carries the same default. The
keyword `nth` elaborates to this definition in a file that imports it, taking the element sort's
default as `d`; the built-in fallback is total only inside `Range(length)`, which is why the retired
rules carried a guard.

`crates/kernel/src/rules/` holds no sequence rule; at that measurement `ledger rules` printed 67
blocks, and twenty-two of the sixty-seven named a sequence term or the sequence sort.

| rule | what it carries | class |
| --- | --- | --- |
| `seq_induction` (retired) | the principle at one `Seq T` | (a) `data_induction`, once the built-in was a declared sort |
| `cons_inj` (retired) | `cons(a, xs) = cons(b, ys) => a = b && xs = ys` | (a) `data_inj` |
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
| `product_equal` (retired: `Pow` is a definition) | `xs = ys => product(xs) = product(ys)` | (c) `A is not Int` |
| `product_repeat_succ` (retired: `Pow` is a definition) | the product of one more copy | (c) a count and `product`'s sort |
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
retired at that point; the sequence work later retired fourteen rules — `seq_induction`, `cons_inj`,
the nine sequence-operation rules, `gfold_equal`, `powers_length` and `powers_nth` — and the rule
count is 38 at the current tally (`docs/plan/expressiveness-next3.md` §Final tally).

## 5. What each stage measured

**P1 — the definition form** (`std/data/list.ledger`, `crates/kernel/src/function.rs`). The form is
`def F(x : S, …) : T = match x with | c₀ => … | c₁(f…) => …`: a signature, the parameter the `match`
reads, one arm per clause, and the arms *are* the equations. Because they are rewrites, `Length_nil`
and `Length_cons` are `eq_refl` and no induction is spent on a rewrite. The structural check refuses
seven shapes, one fixture each:

- the call is on a term the arm builds — ``F's call `F(List_cons(x, xs))` is not on a field of List:
  `List_cons` is a term this arm builds`` (`function_non_structural`);
- the call is on the matched value — ``F's call `F(l)` is not on a field of List: the call's argument
  is no field the arm binds`` (`function_call_on_the_matched_value`);
- the call is on a field of another sort — ``F's call `F(x)` is not on a field of List: `x` is cons's
  field of sort A`` (`function_call_on_a_payload`);
- the definition is named and not applied — `G is a definition, so it is applied to its arguments and
  never named alone` (`function_named_alone`);
- an arm count other than the declaration's — `Half matches on Nat and writes 1 arm(s), and the
  declaration has 2 clause(s)` (`function_arm_count`);
- an arm at another sort — `succ's arm is a Nat, and Half's result is Int` (`function_arm_sort`);
- a parameter with no sort — `n has no sort, and a definition's parameter declares the sort it takes`
  (`function_unsorted_parameter`).

**P2 — `List(A)`.** `Map` could not be a function, and two refusals are what decided it: a definition
that writes a result sort takes values only, so the relation parameter is refused (`Map is a predicate
parameter, and a definition takes values`, `function_predicate_parameter`), and an arm has no image term
because the language's one description term is `the(y, …)` at `Int` while a list's element is the
parameter (`Int is not A`, `function_element_choice`). The form that carries it writes *no* result sort
— its arms are statements and its Lean is `def … : Prop` — so `Map(R, List_nil, m)` rewrites to `m =
List_nil` and `Length_map` is one `data_induction` whose step inverts the cons equation. The structural
check reads a statement's calls too (`function_predicate_recursion`). The measurement's cost: a
list-*producing* map waits on a description term at the element sort, so the relation form carries the
length law today and `std/data/list.ledger` spends two `Int` regroupings (`Zero_add`, `Add_regroup`)
because `ring` refuses a formula that names a definition.

**P3 — `Nat`.** `Add_comm` needed `Add_succ_right` as an inner induction because `Add` matches on its
*first* argument: at the step's goal `Add(p, Nat_succ(f))` that argument is open, so no arm rewrites it,
and `Add(p, Nat_succ(f)) = Nat_succ(Add(p, f))` is a theorem of its own — the induction on `p` with `f`
fixed — which then stands alone so the outer principle stays one citation. The bridge is two mixed laws
and not a term: `To_int(n, z)` is a defined predicate (`z = 0` at the zero arm, and `some w in Z:
To_int(k, w) && z = w + 1` at the successor's), and `To_int_add`/`To_int_mul` carry addition and
multiplication across it, their successor steps closing with `ring` at `a = w + 1` and at
`(w + 1) * b = w * b + b`. `Add_comm`, `Add_assoc`, `Mul_distrib` and `Mul_comm` are the four laws the
stage planned and wrote, and `Add_mid` — a regrouping `Mul_distrib` reads — is a fifth. `Mul_comm`
spent two successor laws: `Mul_zero_right` (`Mul(p, Nat_zero) = Nat_zero`, the base, since `Mul` writes
its zero only at the left argument) and `Mul_succ_right` (`Mul(a, Nat_succ(b)) = Add(Mul(a, b), a)`),
whose own step needs `Add_swap_right` — `Add(Add(a, b), Nat_succ(c)) = Add(Add(a, c), Nat_succ(b))` —
because the increment has to cross from one successor argument to the other; `Add_comm` and `Add_assoc`
are what it spends, and `Mul_distrib` is not needed at all.

**P4 — `Tree(A)`.** Four measurements. `Depth` reuses `std/int/valuation.ledger`'s `Max`, a macro at the
`cond` it abbreviates, so the arm stays a term former instead of adding a rule. `Mirror` returns the
declaration's own sort, in its signature and in the node arm's `Tree_node`. `Flatten` consumes a second
declared sort — `List(A)`, with `Append` from `std/data/list.ledger` — and returns one of it, and its
node arm reduces to `List_cons(x, Flatten(b, l))`. The emission fix: an imported declared sort is written
at its declaring module's `Datatype` block (`data.list.Datatype.List`, not `Datatype.List`) in a
definition's pattern, domain and codomain and in a lemma's binders, while a sort the file declares itself
keeps the short form, and `crates/certify/tests/functions.rs` pins the emitted text. `Add_three` and
`Add_zero` stand beside the three laws for the reason P2's last sentence gives.

**P5 — `Seq`.** The record is the table under §3's P5: the two (a) rules the declaration's own
`data_induction` and `data_inj` subsume, the five (b) rules and `Distinct` re-derived by definitions, the
seventeen (c) rules blocked with the reason on each row, and nothing retired at that point; the
sequence work later retired fourteen rules (those two (a) rules, the nine sequence-operation rules,
`gfold_equal`, `powers_length` and `powers_nth`), so `ledger rules` is 38 at the current tally
(`docs/plan/expressiveness-next3.md` §Final tally).
Two surface rules moved, and the second is what the table needed: a `data` clause's sort name reads a
word, and a sort position reads a module path (`data::seq::Seq`), which `parse::qualify` resolves
against the module tree and the declared sorts so the declared `Seq` has a use site. The facts are
stated over `Seq` and each induction step emits `data.seq.Datatype.Seq_principle`; `Sequence`, the
second declaration the earlier reading needed, is gone.

## 6. Risks

- **Totality.** Structural recursion on a constructor field is total by construction; a recursion that
  is not structural (into a term built from the value) must be *refused*, never accepted and trusted.
  The check is syntactic and must be tested with a near miss that a naive implementation would accept.
- **Definitional equality.** If the kernel's rewrite and Lean's `def` disagree on any equation, a
  "definitional" equality becomes a theorem and every proof that relied on reduction breaks. The guard
  is the byte-diff of the definition's equations against Lean's, the same discipline the cases law's
  emission already uses, and it is over *every* definition the tree declares, not one:
  `crates/certify/tests/functions.rs` derives the list from `std/main.ledger` and diffs each emitted
  `def` against `Function::equations`, arm for arm and in order — the header's parameters, the
  parameter the `match` reads, each arm's constructor and binders, and the names the arm's body
  writes. What it cannot compare is the body's *shape*: the emitted body is that right side reduced by
  the same equations, so a nested application is already unfolded (`Flatten`'s node arm reads
  `cons x (Flatten b l)`, not `Append(List_cons(x, List_nil), …)`) and the name set, not the layout, is
  the invariant — a name the body writes that the right side does not, or the reverse for the
  definition's own name and the names in scope, fails the diff.
- **Function arguments.** `Map` over a relation is fine first-order; `Map` over a *function* is not, and
  the plan must not drift there. A relation-valued parameter (`R/2`) is the shape to use, and the shape
  that carries the map is a definition with no result sort (§5's P2). A list-*producing* map still waits
  on a description term at the element sort (`Int is not A`), and two refusal fixtures pin both ends.
- **`Nat` is an island without a bridge** (P3). The bridge cost two mixed laws and no term (§5's P3),
  so the risk was real and the cost was small.

**E1, on the built-in.** `docs/plan/expressiveness-next.md` §1 landed the built-in half: `match`
reads the sequence's own two clauses (`ast::Clauses`), so `std/data/seq.ledger` carries `Sum`,
`Concat`, `Rev` and the relation `Filter` with seven laws, and `ledger rules` was still 68 there. No rule of
the table above moves, and the reason is the one the table already gives for class (c): each blocked
rule is about the term former `repeat`, `powers`, `of_fn` or `filter`, whose recursion a count, a
term with a free index or a subterm formula carries, and a definition's recursion steps on a field.
