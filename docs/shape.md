 # Shape

`ledger` checks a proof script: a numbered list of statements, each naming the rule that produced it
and the rows it read. The rule list is closed and small. Everything a user thinks of as a *tool* —
`subset`, `le`, `induction`, `transitive closure` — is a `.ledger` file proved by those rules.

## 1. Layers

| crate | holds | may see | may not see |
| --- | --- | --- | --- |
| `ast` | the wire language: terms, formulas, declarations, steps | nothing | the parser, the kernel |
| `parse` | the surface grammar (winnow) | `ast` | the kernel |
| `kernel` | sorts, substitution, the rule list, the replay; `rules/` holds one function per rule | `ast` | `parse` |
| `modules` | where a module lives, and what a `use` path names | nothing | everything else |
| `cli` | argument parsing (clap) and printing | all three | — |

The kernel cannot see the parser, so no rule can be checked by looking at source text: a rule reads
statements only. That is the property that keeps `def` from being a proof shortcut.

Each rule is one function in `kernel/rules/`: it is handed the premises and terms already unfolded,
and it returns whether the statement follows, or which part disagrees. A rule takes no context of the
replay and no mutable state, so what it cannot see it cannot depend on — and it can be read, and
doubted, on its own. Three of them — `data_inj`, `data_disjoint`, `data_induction` — read the
declarations a replay has registered (§2.4, `A declared sort's three rules`), which is an immutable
environment and not a fact about the proof being replayed.

There is one AST, not two. A second "core" type would need a second printer and a second
substitution engine, and the two would drift; the validated layer is a *judgement*
(`normalize_shallow` then `well_sorted` then `normalize`), applied to every statement at the moment
it enters the replay: the gate reads the form whose definitions are unfolded and whose sequence
operations are not, and the rule reads the fully reduced one (§2.2). The cost: an ill-sorted node is
representable in memory, so every kernel entry point that takes a formula calls `well_sorted` before
any rule reads it, and none forgets that call — `Checker::statement` is the single place that does.

## 2. Primitives

### 2.1 Sorts

There are four number sorts, one anonymous opaque sort, any number of declared carriers, and two
constructors:

| sort | denotes |
| --- | --- |
| `Int` | an integer, ordered |
| `Rat` | a rational number, ordered |
| `Real` | a real number, ordered |
| `Complex` | a complex number, not ordered |
| `Any` | an opaque value, unordered, outside the tower |
| `G` | an opaque value of the declared carrier `G` |
| `Set T` | a set whose elements have sort `T` |
| `Seq T` | a finite sequence whose elements have sort `T` |
| `T * U` | a pair of one `T` first and one `U` second, the sort a relation over two sorts takes |
| `?n` | an unsolved sort, and only ever the starting sort of a parameter |

The five sorts a built-in word names are one row each in `ast::sort::ROWS`: the spelling this table
uses, the Lean type `certify` emits, the rank on the tower, whether `<` orders the sort, and the set
constant the sort names. A reader of a spelling, a Lean type, a rank, an ordered bit or a constant
reads them there, and `crates/cli/tests/sorts.rs` pins this table to it. `G`, `Set T`, `Seq T`,
`T * U` and `?n` are no row: an element sort or a declaration names their facts, and their set
constants are the forms' own — `power_set(T)`, `Seq T`, `pair_set(A, B)`, and the carrier's name
(`ast::sort::constant`).

`Int`, `Rat` and `Real` are the ordered sorts and `Complex` is not: `<` embeds both its sides
into the wider ordered sort, so `x < y` over `Complex` is no formula at all.

`Any` is not a number and does not sit on `Int < Rat < Real < Complex`: nothing widens into it,
it widens into nothing, and `<` over it is refused with `Any is not a number`. It names a type a
file states but does not decide, and no primitive reads it (§2.5).

A declared carrier `G` is the named opaque sort an `opaque G : Type` declaration introduces: its
name is both the sort a signature may take and the set constant `G` a quantifier or membership
reaches, as `Rat` is both. It is unordered as `Any` is, `<` refuses it with `Group is not a
number`, and no primitive reads it. A `carrier A` line binds a sort parameter rather than declaring
an opaque sort: `A` may be a free name or a parameter of a declared sort (`Seq`'s `A`, or the `A`
and `B` of `data Pair2(A, B)`), several carriers bind in one tree, each adds no trusted item, and
the emitter writes each as its own type parameter (`{α0 : Type} {α1 : Type}`) rather than an axiom. `carrier A`
and `carrier B` bind when both names are free; a carrier whose name is an existing declaration's, or
a carrier declared twice, is refused with `<name> is already a name, so it cannot be declared as a
carrier`.

`data X(p…) = c₀ | c₁(fields…)` declares a sort, its constructors and its principle (§2.4,
`A declared sort's three rules`). Its name is the sort a field, a lemma parameter and a quantifier's
set constant are written at, so `data Tree(A) = leaf | node(Tree(A), A, Tree(A))` writes the sort
`Tree(A)`, the constructor terms `Tree_leaf` and `Tree_node(_, _, _)`, and nothing else: no `def`, no
generated lemma, and no name below the line. The name is read as a word, so a keyword may be the
sort's own; a keyword that a *sort* position already reads as a built-in, `Seq`, is then written at a
use site as the module path that declares it and the name — `data::seq::Seq`, in a parameter's sort
and in a quantifier's set alike — and `parse::qualify` resolves that path against the module tree and
the declared sorts, so the kernel and the emitter read the declaration's own name. A path that names
no module, or a module declaring no sort of that name, is refused there. A field is the declared
sort at the declaration's own parameters, a parameter, a sort the rows of §2.2 already have — `Z`,
`Seq Int`, a set, an `opaque` carrier — or the declared sort under `Seq` steps at any depth
(`Seq(Rose(A))`), written `ast::SortName::Applied`; no kernel `Sort` variant and no arm in
`well_sorted` was added for a field's sort. The declaration binds its
parameters: each is the set constant its elements belong to, as a carrier's name is and as `Nonneg`
is a set, so `all u in Tree(A)` and `all x in A` are statements, `Tree(A)` and `Tree` name the one set
`Tree`, and a lemma's `P` may mention either. The emitter writes Lean's own `inductive X (A : Type)`
and four laws over it, which is the second checker of the one trusted item: *a declared inductive sort
is its initial algebra*.

`sort Name(params) = Sort` names a sort for reuse: the names in `params` are the sort parameters
the alias binds, omitted when the alias takes none (`sort V0(A) = Vec(A, Nat_zero)`, `sort Vec3 =
Vec(A, 3)`). The alias is transparent (`ast::alias::expand`): every sort position expands it at its
arguments before `normalize_indexed`, numeral normalization, the kernel replay and emission, so an
alias and its expansion are one sort in both backends and the emitted Lean writes the inlined
expansion. A cyclic alias, an alias use at the wrong parameter count, and an alias whose
right-hand side names no sort are refused (§2.4, §8).

There is no sort of sorts, and nothing quantifies over the stack. `Set (Set Int)` is a sort; there is
no `Set^n` family. A parameter declares its sort — `lemma Cancel(a : Int, b : Int, c : Int)` writes
what the elaboration resolves — and one that declares none keeps a `?n` the first use pins
(`sort.rs`, union-find), so a `def` stays polymorphic in the sorts it leaves unsaid without a type
language. A *carrier* a declaration binds is instantiated at the use: a signature whose sorts name
one or more carriers (`carrier A`, `carrier B`, or the parameters of `data Pair2(A, B)`) is a
scheme, and a citation supplies the sort each carrier stands for at that use independently — one
declaration reads at each sort its citations supply: `Same` at `(Set Int, Int)` and at the swapped
`(Int, Set Int)`, and `Cons_eq`, `Twin` and `Length_append` at `Seq (Set Int)` and at
`Seq (Set (Set Int))`. The reads are
`function::match_formal`'s, the one a definition's formals already took: each declared sort is
matched against the sort the argument is found at, each parameter is bound to its own sort, and the
statement is read back at it (`scheme.rs` replaces each parameter by its sort's set constant, so
`x in A` at `A := Set Int` is `x in power_set(Z)`). A citation whose arguments fix no sort for one
parameter is refused naming that parameter — `<lemma> is declared over `<A>`, and no argument of this
citation fixes it` — and an argument whose sort contradicts what an earlier one fixed is refused
with the parameter, the sort it is declared at and the sort supplied; each carrier is checked
separately while the other stays fixed. The elimination of a
declared relation whose columns are a scheme runs at the instantiated sort: `relation_induction`
matches the declaration's columns against the element sorts the conclusion's `all`s bind, the
motive, each clause's hypotheses and the clause's own variables are read at the sorts that match,
and the emitted `Filter.rec` is applied at the caller's `α`, so one declaration's
elimination serves both `Seq (Set Int)` and `Seq (Set (Set Int))`. A clause given written at the
declaration's own sorts is refused, naming the given the rule built and the one the step says. A
binding that would make a sort its
own part is refused rather than recorded: `?n` against `Set ?n` or `?n * Int` is a cycle, `find` and
`Display` would not survive it, and `Sorts::unify`'s occurs check refuses the use with `?n occurs in
Set<?n>, and no binding makes a sort its own part` (`sort.rs`). `Z` is the set constant of `Int`
and no sort, so a parameter over integers writes `a : Int` and one over a set of integers writes
`A : Set Int`. `ledger check --audit` prints the sort the elaboration resolved for every lemma
parameter (§7), `?n` for one nothing pinned, one tuple per distinct application of a predicate
parameter, and `?` for one the lemma never applied, so a body edit that retargets a theorem is
visible in the audit and a test can pin it. The print reads the table and mints nothing, so an audit
changes no later line's index.

The five set formers carry no universe parameter (`Power_set(A)`, `Union(A, B)`, `S_union(S)`,
`Pair_set(A, B)` and `Empty_set` each draw the comprehension base from the keyword form they
define). A keyword term and its definition are one term whenever the definition is in scope: in
`crates/kernel/src/notations.rs`, `length(x)` elaborates to `Call("Length", …)` exactly as `nth`,
`append`, `repeat` and the five set formers do, and `shorthand_term` rewrites the same keyword form
during normalization. The keyword form survives only in a file that does not import the definition.
So `Length_nonneg` in `std/data/seq.ledger` — one statement over `carrier A` — is the one
non-negativity law at every element sort, `length(x)` and `Length(x)` are citable into each other,
and the per-spelling copies `length_nonneg_set` and `Length_nonneg_int` are gone. The remaining
keyword formers with no defining term function (`cond`, `gfold`, `of_fn`, `filter`, `powers`,
`product`, `the`) stay as they are.

One fact, one sort per proof. A lemma has one declaration, at the sort its elaboration resolved: `+`
and `*` pin a number to `Int` and `<` to an ordered sort, so `Product_pos(a, b)` and
`Product_pos(a : Int, b : Int)` settle on the same statement about `Z` and `certify` writes
`(a : ℤ)` for both. A citation binds what the callee declares: every value argument's sort is
unified with the sort of the parameter it fills before any of them is written, so an argument whose
elaboration left its element sort open — `{}` at a `Set (Set T)` parameter — is written at the sort
another argument names rather than at a type parameter of its own; a pair that does not unify is
refused with the parameter and both sorts named. A narrower number needs no binding of its own, but
every relation the argument fills, in the step and in every premise it lands in, must be at the
declared sort, since `certify` reads the argument as the coercion to that sort — `Int` at a `Rat`
parameter, `Rat` at a `Complex` — and the cited conclusion and the premises it passes then land
there: `Int` at a `Rat` parameter is `(↑n : ℚ)`, so a step at `Int` is refused, so is a premise at
`Int` that the argument fills, and so is a disjunction whose other side writes it at `Int`. A
comprehension's body is one of those relations wherever the term holding it sits, an atom's operand
or the set a binder ranges over; an atom's own sort is an operand's, so it is read only where the
argument occurs in the operand outside every comprehension it holds, and a membership reads its left
operand alone. A formula that does not name the argument reads
nothing of it, and one that names it only outside a relation is refused, as `certify` refuses that
shape too. A literal argument is counted at every relation and at every atom sort, so one that lands
only inside a comprehension is refused where Lean reads the emitted call: no name says where a
literal sits, and that refusal is the safe direction.
`Product_one` declares
`a : Int, b : Int`, so a `Q` citation of its
`a * b = 1 => (a = 1 && b = 1) || (a = 0 - 1 && b = 0 - 1)` is refused, and that statement is false
over `Q` at `a = 2`, `b = 1/2`. Lean refuses the emitted call the same way, so `check` says it
first. A parameter that declares no sort still binds nothing, and the formula comparison alone
decides the step: `crates/cli/tests/generic.rs` cites the five sign and `Abs` facts, which declare
none, at `Int`, `Rat` and `Real`, and pins what `certify` writes for them: the declaration at `Int`,
and the untyped call Lean refuses. A proof reaches only the sorts its primitives read, which is why
no sign fact is written at `Complex`: `<` refuses it.

A predicate parameter is one function at one sort in the emitted Lean, so a lemma that applies one
at two sorts is a shape `check` resolves and `certify` refuses (`crates/certify/src/translate.rs`);
the audit names both tuples, so the refusal reads back to the two sorts that caused it.

`Seq` is the finite-sequence family: it nests on itself and with `Set` in both orders, and a
sequence is not a number. `<` refuses it and no arithmetic oracle reads it (§2.5). `Seq T` also
names the set constant its own elements belong to, so `all xs in Seq Int: F` ranges over every
finite sequence of integers, `nil` included.

The sort check exists for one soundness reason: an arithmetic oracle decides facts about numbers of
one sort, so it may only be asked about those. `well_sorted` unifies that sort with every term the
oracle will read, which is why `arith` cannot be turned into a set-theoretic fallacy.

### 2.2 Terms

| term | formed from | sort |
| --- | --- | --- |
| `n` | an integer literal | `Int` |
| `p/q` | a rational literal: optional sign, digits, `q >= 1`, reduced | `Rat` |
| `i`, `a i` | the imaginary unit, and a rational literal written before it | `Complex` |
| `x` | a name in scope | as bound |
| `Z` | — | `Set Int` |
| `Rat` | — | `Set Rat` |
| `Real` | — | `Set Real` |
| `Complex` | — | `Set Complex` |
| `Any` | — | `Set Any` |
| `G` | — (a declared carrier's set constant) | `Set G` |
| `{}` | — | `Set ?n` |
| `a + b`, `a * b` | operands of number sorts | the wider of the two |
| `a - b` | number operands, or sets of one element sort | the wider number, or that set sort |
| `a \| b`, `a & b` | sets of one element sort | that sort: `\|` is the definition `Union(a, b)` unfolded, `&` a set term with no introduction and no elimination |
| `power_set(a)` | a set of element sort `T` | `Set (Set T)`, the definition `Power_set(a)` of `std/set/terms.ledger`, drawing its universe from `Set(power_set(a))` |
| `pair(a, b)` | a term of sort `T` and one of sort `U` | `T * U` |
| `pair_set(a, b)` | two sets, of element sorts `T` and `U` | `Set (T * U)`, the definition `Pair_set(a, b)`, drawing its universe from `Set(pair_set(a, b))` |
| `s_union(a)` | a set of sets, of element sort `Set T` | `Set T`, the definition `S_union(a)`, drawing its universe from `Set(s_union(a))`, total: the members of members of `a`, so an empty family has none and a family of one has that one |
| `{x in a: F}` | a set, and a formula well sorted under `x` | the sort of `a` |
| `Seq T` | — (a sequence sort's set constant) | `Set (Seq T)` |
| `nil` | — | `Seq ?n`, refused where no `cons` head writes the `?n` beside it and no line settles it, since a bare `[]` is a `List ?m` Lean reads the element type of off the term around it, and nothing defaults `?m` |
| `cons(t, xs)` | `t : T` and `xs : Seq T` | `Seq T` |
| `[t1, ..., tn]` | terms of one element sort `T` | `Seq T`, sugar for the `cons` spine ending in `nil` |
| `product(xs)` | `xs : Seq Int` | `Int` |
| `length(xs)` | `xs : Seq T` | `Int` |
| `nth(xs, i, d)` | `xs : Seq T`, `i : Int`, and a fallback `d : T` written at the element sort | `T`, total: `nth(nil, i, d)` is `d`, and a `cons` at a negative or symbolic index stays written |
| `append(xs, ys)` | `xs, ys : Seq T` | `Seq T` |
| `repeat(a, k)` | `a : T` and `k : Int` | `Seq T`, total: `nil` at a count at most zero |
| `gfold(A, O, e, xs)` | `A : Set T`, `O : Set (Seq T)`, `e : T` and `xs : Seq T` | `T`, total: `e` at `nil`, and a `cons` keeps the operator |
| `powers(A, O, e, g, k)` | `A : Set (Set Int)`, `O : Set (Seq (Set Int))`, `e, g : Set Int` and `k : Int` | `Seq (Set Int)`, total: `nil` at a count at most zero, and entry `i` is the fold at `i` copies of `g` |
| `of_fn(k, x, t)` | `k : Int`, and a term `t` of any element sort well sorted under the index `x : Int` | `Seq T`, total: `nil` at a count at most zero, and entry `i` below `k` is `t` with `i` written for `x` |
| `filter(xs, y, F)` | `xs : Seq T`, and a formula `F` well sorted under the entry `y : T` | `Seq T`, total: `nil` at `nil`, and otherwise the entries of `xs` `F` accepts, in `xs`'s order |
| `the(x, F, d)` | a formula `F` well sorted under the binder `x : T`, and a fallback `d : T` at any first-order sort `T` | `T`, the one element of `T` `F` holds of where its uniqueness premise holds and `d` otherwise; its whole reading is `the_intro` of §2.4 |
| `cond(c, a, b)` | a formula `c`, and two terms `a`, `b` at one sort: the tower widens a narrower arm, as it does in a sum | that sort, total: its definition is the two equations `c => cond(c, a, b) = a` and `!c => cond(c, a, b) = b`, which reduce the term at a condition a premise decides |
| `fold(s, e, x, acc, t)` | `s : Seq T`, or `s` at a declared container `C(A)` (one parameter, a nullary base constructor, and a step constructor with one payload field at `A` and one recursive field of `C(A)`); `e : R` and `t : R` well sorted under `x : T` and `acc : R` | `R`, total: the base constructor is `e` and the step `c(a, r)` is `t` with `a` for `x` and the fold of `r` for `acc`; a recursive call on `x` in a definition's arm whose matched value has the container as a nested field is structural, and a fold over any other sort is refused |
| `match t with \| c₀(x…) => e₀ \| …` | `t` at a declared sort, at `Seq T`, or at a product `T * U` (one arm `pair(a, b)`), every constructor of that sort named once, each arm binding that constructor's fields, and every `eᵢ` at one result sort `S` — or, when `t` is a variable or a constructor-headed term, at the arm instances `S[cᵢ(x…)/t]` of one result family `S` the patterns determine; a constructor-headed arm whose pattern constructor matches `t`'s head unifies its fields with `t`'s fields, and a differing arm is unreachable and accepts only `absurd` | `S`: the equation `match cᵢ(a…) with … \| cᵢ(x…) => eᵢ \| …` reduces to `eᵢ[a…/x…]`; the scrutinee variable is substituted by the arm pattern in the result sort and in statements and nested matches, and a constructor-headed scrutinee's fields are unified with the matching arm's pattern fields; a recursive call on a nested match's recursive-field binder is structural; a dependent match whose scrutinee is no variable and no constructor-headed term, an unreachable arm that is not `absurd` at a different result sort, or an arm pattern that does not determine the result sort is refused, and a match over any other sort is refused |
| `let P = t in u` | a pattern `P` irrefutable at `t`'s sort — a name, `_`, `pair(a, b)` on a product, or a constructor pattern of a sort with one constructor whose field patterns are irrefutable — a term `t` well sorted in the enclosing scope, and `u` well sorted under each binder of `P` at its field's sort; each binder is fresh (a shadowed name is refused with the binder-shadow message) | `u`'s sort: the abbreviation reduces to `u` with each binder written for the term reading its field out of `t` (a top-level name for `t` itself, a `match` for a constructor field), and a wildcard or nullary constructor pattern to `u`; the binders are out of scope outside `u`, `t` is checked once in the enclosing scope even when `u` never reads it, and a refutable pattern is refused naming another constructor |
| `N`, `N(t, ...)` | a `def` or `let` whose body is a set or an integer | that body's sort |
| `f(a, ...)`, `f` | a `symbol` of that arity, each argument of the sort its position names | the signature's last sort |

The five set term formers are definitions, not keywords: `Power_set(A)`, `Union(A, B)`,
`S_union(S)`, `Pair_set(A, B)` and `Empty_set` in `std/set/terms.ledger`, each a comprehension over
the universe of its element sort drawn from its own keyword form (`Set(power_set(A))`, `Set(A | B)`,
`Set(s_union(S))`, `Set(pair_set(A, B))`, `Set({})`), with no universe parameter. Their membership
is the comprehension's `comprehend_in`/`comprehend_out` and nothing else, and the eight membership facts
`power_set_in`/`power_set_out`, `union_in`/`union_out`, `s_union_in`/`s_union_out` and
`pair_in`/`pair_out` are named theorems in the same file (§2.4).

`length`, `product`, `append`, `nth`, `repeat`, `gfold`, `powers` and `of_fn` reduce, and each
reduction is the defining equation of a primitive rather than an axiom, so no proof may assume it:

| term | reduces to |
| --- | --- |
| `length(nil)` | `0` |
| `length(cons(t, xs))` | `1 + length(xs)` |
| `product(nil)` | `1` |
| `product(cons(t, xs))` | `t * product(xs)` |
| `append(nil, ys)` | `ys` |
| `append(cons(t, xs), ys)` | `cons(t, append(xs, ys))` |
| `nth(nil, i, d)` | `d` |
| `nth(cons(t, xs), 0, d)` | `t` |
| `nth(cons(t, xs), n, d)` | `nth(xs, n - 1, d)`, for a literal `n > 0` |
| `repeat(a, n)` | `nil`, for a literal `n` at most `0` |
| `gfold(A, O, e, nil)` | `e` |
| `powers(A, O, e, g, n)` | `nil`, for a literal `n` at most `0` |
| `length(powers(A, O, e, g, n))` | `n`, for a literal `n` at least `0` |
| `nth(powers(A, O, e, g, n), i, d)` | `gfold(A, O, e, repeat(g, i))`, for literal `n` and `i` at `0 <= i < n` |
| `of_fn(n, x, t)` | `nil`, for a literal `n` at most `0` |
| `length(of_fn(n, x, t))` | `n`, for a literal `n` at least `0` |
| `nth(of_fn(n, x, t), i, d)` | `t` with `i` written for `x`, for literal `n` and `i` at `0 <= i < n` |
| `filter(nil, y, F)` | `nil` |
| `length(filter(nil, y, F))` | `0` |
| `let P = t in u` | `u` with each binder of `P` written for the field-read term of `t` (capture-avoiding), and a wildcard or nullary constructor pattern to `u`; the formula form reduces the same way |

A reduction is one guarded step, and each consumes a `nil`, a `cons`, a literal nonnegative
index, or a literal count at most zero, so the reduction terminates; on a well-sorted term it lands
on a term of the same sort. A conditional reduces at a condition a premise decides: its definition is
the two equations above, so `cond(c, a, b)` is `a` under `c` and `b` under `!c`, and it stays written
at every condition no premise decides. Its condition and two arms
are the parts a reduction reaches. A description reduces nothing either: `the(x, F, d)` is the one
element of its binder's sort `F` holds of, its whole reading is `the_intro` of §2.4, and the premise
that rule carries —
existence together with uniqueness — is what makes the term a description rather than a choice,
while `d` is a term of that same sort the caller supplies. A
step that cites no premise learns nothing about it, and nothing below the term is rewritten. A pair reduces nothing: `pair(a, b)`'s whole reading is the named theorems
`pair_in`, `pair_out` and the rule `z_in`, and a component is read through `pair_out`'s `some`.
`nth` is generic in its sequence's element sort, and every read carries its explicit fallback `d` at
that sort: `nth(nil, i, d)` is `d`, and no sort needs an inhabited or default element. Numbers,
sets, sequences, products, `Any`, carriers, declared sorts with parameters or value parameters, and
indexed or cyclic declared sorts all take a fallback term written at the element sort; `nth`
elaborates to `Nth(xs, k, d)` in a file that imports the definition and the emitter writes the same
three arguments to Lean's `Ledger.seq_nth` otherwise. `the(x, F, d)` similarly carries `d` at the
binder's sort and the emitter writes `d` as the fallback arm of its condition; no `Inhabited`
instance or default binder is emitted.

An operation no row matches is kept as written: `nth(cons(t, xs), k + 1, d)` keeps its list because `k + 1`
is symbolic, and the unconditional successor law is false at `k = -1`, where it forces
`t = nth(xs, -1, d)`; `nth(cons(t, xs), i, d)` keeps it for an index that is not an integer literal.
`well_sorted` reads the unreduced form because of the ill-sorted case: `product(cons(1/3, nil))`
reduces to `1/3 * 1`, a `Rat`, so only its unreduced `Seq Rat` argument refuses it (`product takes a
sequence of Int`). The laws in `std/seq/mod.ledger` are the check of this table; a symbolic index
reaches the element through one of the four named `nth` theorems of §2.4, each of which carries the
premise that makes its equation true and is emitted as the pin's `List` recursion of the same
name.

`repeat` is a sequence built from its count: it is `nil` at every count at most zero, so `nth` and
`length` stay total, and every other count keeps the operator, because a `cons` spine would be a
term as deep as the count. Its successor is the guarded named theorem `repeat_succ` of §2.4 rather than a
reduction, because the step is false at `k = -1`: there `repeat(a, 0)` is `nil`, and the
unconditional equation would make it `cons(a, nil)`. The same guard bounds the length law
`repeat_length` and the read law `repeat_nth`; the fold rule `product_repeat_succ` is retired, and
the guard is the `0 <= k` hypothesis of `Pow_eq_succ`. The law `repeat_nonpos` states the reduction
at a literal count at a symbolic one, which is what makes a non-positive count read `nil`. `repeat`
is `List.replicate k.toNat a`, and the emitted term is that `List` recursion.

`product` folds an integer sequence, so it is a function of its sequence and names no count; the
reducer reduces it at literal `nil` and `cons`. The rule `product_equal` of §2.4 is retired: the two
citations it served now read `Pow`'s measure equation `Pow_eq_succ`, and no rule carries an equality
of two product terms at variable sequences. `gfold_equal` is a separate authority: it reads a
`gfold` at a named carrier, which `product` is not. The law states its equation in the order the
cited equality gives it, so the reverse equation is `Eq_symm` of the step and not the step: the
emitted proof is one `congrArg` at the cited fact.

`Gfold(A, O, e, xs, v)` is the described fold relation: `nil` folds to `e`, and a `cons(x, xs)`
folds to `w` when the tail folds to `v` and `[v, x, w] in O`. The described term
`Gfold_val(A, O, e, xs) = the(v, Gfold(A, O, e, xs, v), {})` reads the unique value, and `gfold_cons`
states the step under the operation-functional premise and the original `some z in A` premise. The
retired keyword `gfold` terms are now used only in `gfold_equal`, which states that the fold reads
its sequence alone; concrete call sites in `std/` use their own structural definitions.

`PowSeq(A, O, e, g, k)` is the power sequence `[g^0, ..., g^(k-1)]`, a definition by the stated
measure `k` in `std/algebra/power.ledger`: `nil` at a non-positive exponent and
`append(PowSeq(A, O, e, g, m), cons(PowG(A, O, e, g, m), nil))` at a successor `m`, so entry `i` is
`PowG(A, O, e, g, i)` in order. Its two laws, `PowSeq_length` and `PowSeq_nth`, are proved there by
`Induction`; they replace the retired `powers_length` and `powers_nth` of §2.4, whose `powers`
former is not what the definition is written over.

`Of_fn(B/2, a, k, xs)` is the index-body relation: `nil` when `k <= 0`, and a `cons` when `k > 0`
and `B(a, x)` holds at the head and the tail is described at `a + 1, k - 1`. Its value is unique under
functional `B` (`Of_fn_unique`), and `Of_fn_val(B, k) = the(xs, Of_fn(B, 0, k, xs), nil)` is the
described term. `of_fn_length` and `of_fn_nth` are the length and entry laws over `B/2`, and
`of_fn_nth_eq` is the equality form under a functional `B`. The concrete index-body sequences in
`std/` — `Class_from`, `Sub_seq`, `Removed_from`, `Affine_seq`, `Singleton_seq`, `Map`, `Shift_seq`
— are structural definitions over their input sequence or count and are the re-pointed call sites.

`cond(c, a, b)` is the entry a formula chooses: `a` where `c` holds and `b` where it fails, both arms
at one sort. The condition is a formula, not a term, so a comparison is the condition a caller writes
and `cond(0 < a, a, b)` is well sorted while a term in that position is not. Its definition is its two
equations, the named theorems `cond_pos` and `cond_neg` in `std/logic/conditional.ledger`: `a` under
the condition and `b` under its negation, and a premise that decides the condition reduces the term to
that arm. A condition that is itself a comparison is the ordinary case, two equal arms state the one
value under both equations, and an `Int` arm beside a `Rat` literal widens as the operands of `+` do.
It is the term a removal is written with: `i < p ? nth(xs, i, d) : nth(xs, i + 1, d)` is `cond(i < p,
nth(xs, i, d), nth(xs, i + 1, d))`. A minimum is one: `Int` has no `≤`, so its condition is the disjunction
the order has — `def Min(a, b) = cond(b < a, b, a)` and `def Max(a, b) = cond(b < a, a, b)` in
`std/int/valuation.ledger` — and the laws a proof reads of them are the two arms `cond_pos` and
`cond_neg` prove.

`-` is one operator with one meaning per sort: subtraction on a number sort, difference on `Set T`.
The elaboration decides which by the sort it unified, so the surface needs no second spelling.

`/` is a literal separator and never an operator: `x / y` is not a term, and a quotient of two
variables is written `(1/2) * x`. A numeral is `Int` and is not a `Rat`, so `0/1 < 1/2` and
`0 < 1/2` are two ways of writing the same rational fact: `<` embeds the `Int` into the `Rat` it is
compared with. `+`, `-`, `*`, `=`, `<` and a conditional's two arms are the places a sort widens:
`1 + 1/2` is a `Rat`, because `Int < Rat < Real < Complex` and a term written in the narrower sort
embeds into the wider one.
Membership and the set operators still unify instead, so a `Rat` never reaches a `Set`. A literal
keeps its own spelling: the widening is in the sort the term has, not in a rewritten term.

`N` is a name the file gives to a set — `def N = {n in Z: 0 < n}` in the library, `let F = ...` inside a
proof — and `m` may name an integer the same way, so `m = l - 1` is written once instead of at every
use. A `def` body is a statement, a set, or an integer; the parser tries the statement first.

A bare name in statement position is the nullary application of a definition, which is how a proof
names a formula: `let G = all n in Nonneg: P(n)` makes `G`, `!G`, and `!!G` statements.

`data X(A) = c₁ | c₂(…) | …` writes no term and no formula of its own, and no `def` and no lemma of
§2.2 and §2.3: it contributes the sort name, one constructor term per clause, and the rule `§2.4`
gives the three rules. A constructor of no field is its bare name (`Tree_leaf`), one of fields is the
name applied (`Tree_node(l, x, r)`), and the two sorts the declaration reads — the declared sort and
its parameters — are the only sorts a field is written at beyond the rows above. So a file holding one
`data` line reports one declaration, and a second `data` in the same file names its own sort and its
own constructors; no name is shared and nothing is refused for shadowing.

A `symbol` is a function the file does not define: `symbol zeta : Complex -> Complex` declares one
of one argument, `symbol c : Complex` one of none, and `zeta(w)` and `c` are terms. The sorts before
the last are the arguments and the last is the result, and every one of them is a number sort,
`Any`, or a declared carrier: `zeta` is over the numbers, `symbol f : Any -> Int` takes an opaque
value and returns an integer. An application sorts **exactly** against the signature: the tower
widens an operator's operands and never a symbol's argument, so `zeta(1)` is refused rather than read
as `zeta(1/1)`, and the refusal names the position the wrong argument sits in. Nothing unfolds a
symbol — it is not a macro but a name whose only content is its signature — and every substitution
and rename reaches its arguments the way it reaches a call's.

### 2.3 Formulas

`false`, `!F`, `F && G`, `F || G`, `F => G`, `all x in a: F`, `some x in a: F`,
`let P = t in F` (a pattern abbreviation of the term `t` over the formula `F`, definitionally the
binder expansion and out of scope outside `F`), and the three
atoms `a = b`, `a < b`, `a in b`. A call `P(t, ...)` is a statement on its own: the name is a
`schema` parameter of the enclosing lemma, a `def` already unfolded, or a `predicate`. It is also
how a symbol's application is written, so one shape is read and the name settles the reading: with a
relation the call is the statement, and a `symbol` makes it a term, so a line that holds `zeta(w)`
alone states nothing.

A `predicate` is a relation the file does not define. `predicate Short : Complex` declares one of
one argument and `predicate Rh` one of none, every sort an argument because an application is a
statement and never a term, so `Rh` alone is a statement. A predicate may name `Any` among its sorts:
`predicate Opaque : Any` is the relation a term of the opaque sort may satisfy. An application sorts
**exactly** against the signature, as a symbol's does, and prints as a statement. Its sorts may name
`Seq T` too, so one application relates two sequences.

An `axiom` is a declaration whose statement the tree takes as true: `axiom Name : <formula>` has no
`proof:` and no `source:`, so the `<formula>` is well-sorted and nothing is replayed. It carries no
premises, and its parameters — none, or the predicate an induction principle is stated over — are
the ones a citation supplies; quantifiers inside the formula bind what it speaks of, and a citation
reads its name exactly as it reads a proved lemma's.

`all x in a: F` is `∀x. x ∈ a ⇒ F`, so a block opened by `intro x in a` receives `x in a` as an
assumption, and `all_elim` asks for the instance's membership as a premise. Without the two, the
quantifier would range over the element sort instead of the set, and `all x in {}: F` would prove
`F`.

### 2.4 Rules

38 rules, and each one either reads statements, replays a nested proof, or eliminates a
declaration.

A primitive is not a rule: the rows below for the three arithmetic oracles and for the order axiom
are not inferences, and each is one thing named once — the same id the enum in §2.5 holds, spelled
here because a line cites it the same way it cites a rule. The one primitive with no row here is
`nlinarith` (§2.5): no rule reads it, so a step writes it in its own name, `by nlinarith(1, 2)`, and
no rule was added with it.

| rule | premises | conclusion |
| --- | --- | --- |
| `hypothesis` | a fact in scope | that fact |
| `modus_ponens` | `P`, `P => Q` | `Q` |
| `imply_intro` | block opening on `P`, ending at `Q` | `P => Q` |
| `and_intro` | `P`, `Q` | `P && Q` |
| `and_elim_l`, `and_elim_r` | `P && Q` | `P`, `Q` |
| `or_intro_l`, `or_intro_r` | `P`, `Q` | `P \|\| Q` |
| `all_intro` | block opening on `x in a`, ending at `F(x)` | `all x in a: F(x)` |
| `all_elim` | `all x in a: F(x)`, `t in a`, instance `t` | `F(t)` |
| `some_intro` | `t in a`, `F(t)`, witness `t` | `some x in a: F(x)` |
| `some_elim` | names `some x in a: F(x)`; block opens on the same fact, ends at `G` | `G`, if `G` omits `x` |
| `or_elim` | names `P || Q`; two blocks open on the same fact, on `P` and on `Q`, both ending at `G` | `G` |
| `not_intro` | block opening on `P`, ending at `false` | `!P` |
| `not_elim` | `P`, `!P` | `false` |
| `ex_falso` | `false` | any statement |
| `eq_refl` | — | `t = t` |
| `set_ext` | `all x in a: x in b`, `all x in b: x in a` | `a = b` |
| `comprehend_in` | `t in a`, `F(t)` | `t in {x in a: F(x)}` |
| ~~`nth_cons_succ`~~ retired: named theorem `nth_cons_succ` in `std/seq/mod.ledger` | `k in Range(length(xs))` | `nth(cons(t, xs), k + 1, d) = nth(xs, k, d)` |
| ~~`nth_cons_zero`~~ retired: named theorem `nth_cons_zero` in `std/seq/mod.ledger` | `0 = k` | `nth(cons(t, xs), k, d) = t` |
| ~~`nth_append_left`~~ retired: named theorem in `std/seq/mod.ledger` | `k in Range(length(xs))` | `nth(append(xs, ys), k, d) = nth(xs, k, d)` |
| ~~`nth_append_right`~~ retired: named theorem in `std/seq/mod.ledger` | `k in Range(length(ys))` | `nth(append(xs, ys), length(xs) + k, d) = nth(ys, k, d)` |
| ~~`append_length`~~ retired: named theorem in `std/seq/mod.ledger` | — | `length(append(xs, ys)) = length(xs) + length(ys)` |
| ~~`repeat_succ`~~ retired: named theorem in `std/seq/mod.ledger` | `0 < k || 0 = k` | `repeat(a, k + 1) = cons(a, repeat(a, k))` |
| ~~`repeat_length`~~ retired: named theorem in `std/seq/mod.ledger` | `0 < k || 0 = k` | `length(repeat(a, k)) = k` |
| ~~`repeat_nth`~~ retired: named theorem in `std/seq/mod.ledger` | `i in Range(j)` | `nth(repeat(a, j), i, d) = a` |
| ~~`repeat_nonpos`~~ retired: named theorem in `std/seq/mod.ledger` | `!(0 < k)` | `repeat(a, k) = nil` |
| ~~`product_repeat_succ`~~ retired | `0 < k || 0 = k` | `product(repeat(a, k + 1)) = a * product(repeat(a, k))` |
| ~~`product_equal`~~ retired | `xs = ys` | `product(xs) = product(ys)` |
| ~~`powers_length`~~ retired | `0 < k || 0 = k` | `length(powers(A, O, e, g, k)) = k` |
| ~~`powers_nth`~~ retired | `i in Range(k)` | `nth(powers(A, O, e, g, k), i, d) = gfold(A, O, e, repeat(g, i))` |
| ~~`gfold_cons`~~ retired: named theorem `gfold_cons` in `std/data/described.ledger` over `Gfold_val` and functional `O` | `some z in A: [Gfold_val(A, O, e, xs), x, z] in O` | `[Gfold_val(A, O, e, xs), x, Gfold_val(A, O, e, cons(x, xs))] in O && Gfold_val(A, O, e, cons(x, xs)) in A` |
| ~~`gfold_equal`~~ retired: named theorem `gfold_equal` in `std/algebra/power.ledger` | `xs = ys` | `gfold(A, O, e, xs) = gfold(A, O, e, ys)` |
| ~~`of_fn_length`~~ retired: named theorem `of_fn_length` in `std/data/described.ledger` | `Of_fn(B, a, k, xs)` and `0 < k || 0 = k` | `length(xs) = k` |
| ~~`of_fn_nth`~~ retired: named theorem `of_fn_nth` in `std/data/described.ledger` | `Of_fn(B, a, k, xs)` and `idx in Range(k)` | `B(a + idx, nth(xs, idx, d))`, with `nth = x` under a functional `B` |
| ~~`filter_in`~~ retired: named theorem `Filter_in` in `std/data/filter.ledger` over `Filtered` | `some j in Range(length(xs)): nth(xs, j, {}) = t && t in S` | `some k in Range(length(Filtered(xs, S))): nth(Filtered(xs, S), k, {}) = t` |
| ~~`filter_out`~~ retired: named theorem `Filter_out` in `std/data/filter.ledger` over `Filtered` | `some k in Range(length(Filtered(xs, S))): nth(Filtered(xs, S), k, {}) = t` | `some j in Range(length(xs)): nth(xs, j, {}) = t && t in S` |
| ~~`filter_distinct`~~ retired: named theorem `Filter_distinct` in `std/data/filter.ledger` over `Filtered` | `Distinct(xs, {})` | `Distinct(Filtered(xs, S), {})` |
| ~~`cond_pos`~~ retired: named theorem `cond_pos` in `std/logic/conditional.ledger` | `c` | `cond(c, a, b) = a` |
| ~~`cond_neg`~~ retired: named theorem `cond_neg` in `std/logic/conditional.ledger` | `!c` | `cond(c, a, b) = b` |
| `the_intro` | `some lv in S: P(lv) && (all lv2 in S: P(lv2) => lv2 = lv)`, at any sort `S`, and a fallback `d` at `S` | `P(the(lv, P, d))` |
| `comprehend_out` | `t in {x in a: F(x)}` | `t in a && F(t)` |
| ~~`power_set_in`~~ retired: named theorem `power_set_in` in `std/set/terms.ledger`, over `Power_set(A) = {S in Set(power_set(A)): all x in S: x in A}` | `all x in X: x in A` | `X in power_set(A)` |
| ~~`power_set_out`~~ retired: named theorem `power_set_out` in `std/set/terms.ledger` | `X in power_set(A)` | `all x in X: x in A` |
| ~~`union_in`~~ retired: named theorem `union_in` in `std/set/terms.ledger`, over `Union(A, B) = {x in Set(A | B): x in A || x in B}` | `t in A \|\| t in B` | `t in (A \| B)` |
| ~~`union_out`~~ retired: named theorem `union_out` in `std/set/terms.ledger` | `t in (A \| B)` | `t in A \|\| t in B` |
| ~~`s_union_in`~~ retired: named theorem `s_union_in` in `std/set/terms.ledger`, over `S_union(S) = {x in Set(s_union(S)): some A in S: x in A}` | `some A in S: t in A` | `t in s_union(S)` |
| ~~`s_union_out`~~ retired: named theorem `s_union_out` in `std/set/terms.ledger` | `t in s_union(S)` | `some A in S: t in A` |
| ~~`pair_in`~~ retired: named theorem `pair_in` in `std/set/terms.ledger`, over `Pair_set(A, B) = {p in Set(pair_set(A, B)): some a in A: some b in B: p = pair(a, b)}` | `a in A`, `b in B` | `pair(a, b) in pair_set(A, B)` |
| ~~`pair_out`~~ retired: named theorem `pair_out` in `std/set/terms.ledger` | `t in pair_set(A, B)` | `some a in A: some b in B: t = pair(a, b)` |
| ~~`empty_elim`~~ retired: named theorem `empty_elim` in `std/set/terms.ledger`, over `Empty_set = {e in Set({}): false}` | `t in {}` | `false` |
| `duality` | `!(all x in a: F(x))` | `some x in a: !F(x)`, and the three other directions |
| `eq_subst` | `a = b`, `F` | `F` with the equal term replaced: every `a` by `b` or `b` by `a`, or one occurrence of it where the rest already agree |
| `classical` | `!!P` | `P` |
| `arith` | constraints on one integer | a constraint the premises entail |
| `rat_arith` | constraints on one rational; over `Complex`, an equation on each coordinate | a constraint the premises entail, and over `Complex` an equality |
| `ring` | constraints on polynomials over one number sort | a constraint the premises entail |
| `z_in` | — | `t in S`, where `S` is the set constant of `t`'s sort: `Z`, `Rat`, `Real`, `Complex`, `Any`, `Seq T`, a declared carrier, `power_set` of one of these, `pair_set` of two, or the indexed sort itself at its declaration's sort parameters and index (`Id(A, k, k)`, `Vec(A, n)`) |
| `well_ordering` | `t in a`, `all v in a: 0 < v || 0 = v` | `some m in a: all n in a: m < n || m = n` |
| `suppose` | — or the `P \|\| Q` fact, in an `or_elim` branch | what the enclosing block assumes |
| `intro` | — | the introduced variable is in the enclosing `all`'s set |
| `witness` | the `some` fact it eliminates | the witness is in that set, and the body holds at it |

`arith` and `rat_arith` are one solver, held once in `kernel/linear.rs` and generic in a checked
scalar; `kernel/arith.rs` and `kernel/rational.rs` instantiate it, so neither is a copy of the other.
One constraint is an equality, a strict cut, or the disjunction of a strict cut with the equality
that closes it — `a < b || a = b` is `a <= b` — and a negation is the other side of the cut it
negates: `!(a < b)` is `b <= a`, `!(a <= b)` is `b < a`, and a doubled negation is the statement it
doubles. `!(a = b)` is `a < b || b < a`, two cuts and no one interval, so it is no constraint and the
step that reads it refuses rather than assuming it.
Only the literals their scalar reads and the verdict they offer over `Complex` tell them apart:
`rat_arith` reads a numeral as the rational it embeds, and `arith` reads no rational literal.
Neither reads `Real` or `Any`: `arith` reads `Int`, `rat_arith` reads `Rat` and `Complex`, so a
constraint whose terms are of sort `Real` is refused with `arith does not read Real: a real is the
ring oracle's to decide`, and one over `Any` with `arith does not read Any: an opaque sort is for
stating, not deciding`, `rat_arith` saying the same of itself in each case. A declared carrier is
refused by the same check, `<rule> does not read Group: an opaque sort is for stating, not deciding`.
`Real` exists so that analysis can be *stated*, and its polynomial identities and linear constraints
are `ring`'s: no other oracle reads it.

`ring` is the third oracle and its own solver, in `kernel/src/ring.rs`, because its form is a
polynomial and not the linear form the other two share. It reads a formula's shape through
`kernel/linear.rs`'s own `formula_shape`, so the negated cut it reads is the one the pair reads.
Its coefficients are that one scalar at the
exact rational, so no copy of rational arithmetic stands beside `kernel/rational.rs`; the
elimination is what is `ring`'s own. A term it reads is a polynomial with rational coefficients,
and a monomial is an unknown, so `b * (q + 1)` and `b * q + b` are one polynomial. The product of
any two premises' nonnegative halves is added as a constraint, and the goal is decided from the
premises by Fourier–Motzkin over exact rationals. The rational reading over-approximates the
integers, so a step it accepts holds in every ordered commutative ring and hence in `Int`, `Rat`
and `Real`; a polynomial identity, needing no order, holds at `Complex` too. A rational system with
a real solution has a rational one, so the answer at `Real` is the answer at `Rat`. `Complex` is
not ordered, so no `<` states there and no inequality reaches the oracle; what is left is the
equalities, whose refutation is the two strict branches of `p = 0`, and a rational system with a
complex solution has a rational one, so both branches refusing leaves `p = 0` on every complex
solution. Integrality is not decided: `0 < c` entails `1 < c || 1 = c` in `Int` and not in `Q`, so
that step is `arith`'s. An overflow refuses.

The last three state a block's assumption, and nothing else: the first line of a block is an ordinary
numbered step, its rule says which assumption it states, and its formula states the assumption in
full. When the assumption comes from a fact, both lines name that fact — `some_elim(5)` above and
`witness(5)` below, `or_elim(29)` above and `suppose(29)` in each branch — and the checker refuses
the pair when they name different facts. When it comes from the step's own formula (`P => Q`,
`!P`, `all x in a: F(x)`), neither line names one.

`well_ordering` is the axiom, and induction is derived from it rather than assumed. It asks for an
element rather than for `!(a = {})`, because an element is what an elimination hands over —
`well_ordering(10, 11) [F]` cites `k in F` directly and the nonemptiness argument disappears.

#### Rules that read a shape

A rule that matches a term's constructor reads a *form*, and `well_sorted` has already fixed what
that form may mean at its sorts. The table is the whole of that reliance; a rule it does not name
matches only the connective or quantifier it spells, whose form is the whole of its inference.

| rule | shape it reads | the sort-level fact it may rely on |
| --- | --- | --- |
| `z_in` | a set constant, a `power_set` chain over one, or a `pair_set` of two | the constant names the whole of its sort's universe, so every term of that sort is in it; a power set of a universe is a universe, and so is the product of two |
| ~~`empty_elim`~~ retired: named theorem `empty_elim` in `std/set/terms.ledger` | the literal `{}`, which is `Empty_set = {e in Set({}): false}` | `{}` is the comprehension over the whole universe whose condition is `false`, so it is empty at every element sort `well_sorted` gave it |
| `comprehend_in`, `comprehend_out` | a `Comprehend` term | the binder is bound at the set's element sort, so an element of the comprehension has that sort and `F(x := t)` is `F` at it |
| `set_ext` | two `all` facts, a binder and a set on each side | the equality's two operands have one sort, and each `all` ranges over that sort's elements |
| ~~`power_set_in`, `power_set_out`~~ retired: named theorems over `Power_set` in `std/set/terms.ledger` | `power_set(A)`, and the `all` over the set that is its member | `A` is `Set T`, so `power_set(A)` is `Set (Set T)` and the member and the `all`'s set are one `Set T` |
| ~~`union_in`, `union_out`~~ retired: named theorems over `Union` in `std/set/terms.ledger` | `A \| B`, and the element the two sides carry | the two operands unified to one element sort, so the element is of that sort in either side |
| ~~`s_union_in`, `s_union_out`~~ retired: named theorems over `S_union` in `std/set/terms.ledger` | `s_union(S)`, and the `some` over the family it names | `S` is `Set (Set T)`, so `s_union(S)` is `Set T` and a member of a member is one `T` |
| ~~`pair_in`, `pair_out`~~ retired: named theorems over `Pair_set` in `std/set/terms.ledger` | `pair(a, b)`, `pair_set(A, B)`, and the `some` over the two sets it names | `A` is `Set S` and `B` is `Set T`, so `pair_set(A, B)` is `Set (S * T)`, and a member of it is a pair of one `S` first and one `T` second in that order |
| `all_elim`, `some_intro` | the instance substitution builds, and its witness | the membership premise unified the witness with the binder's element sort, and the substitution renames a binder that would capture it |
| `eq_subst` | occurrences of the equal term that denote it | a binder that binds a free variable of the replaced term does not read it, so the body below that binder is left as written; the statement with the term substituted and the fact the step reads are compared in the normal form the gate gives every statement, so a rewrite the reducer closes on one side of the step and leaves stuck on the other (`nth(xs, 0, d)` at a variable sequence against `nth(cons(a, ys), 0, d)`) is that rewrite, since one normal form is one formula to every other rule |
| ~~`nth_cons_succ`, `nth_append_left`, `nth_append_right`~~ retired: named theorems in `std/seq/mod.ledger` | the premise as the elaborated `Range(n)`, which is `{k in Z: (0 < k || 0 = k) && k < n}`, the equation's own index term, and the sequence the equation reads on the right | `length(xs)` counts the positions `nth` reads, so `k` below it is one of them; the guard is the whole of the law's hypothesis, and the arithmetic it names — `k + 1`, `k`, `length(xs) + k` — is the whole of the rest. Without it the successor law is false at `k = -1`, where it forces `t = nth(xs, -1, d)`; the right append law at `k = -1`, where `length(xs) + k` still points into the first sequence; and the left append law past the first length |
| ~~`nth_cons_zero`~~ retired: named theorem `nth_cons_zero` in `std/seq/mod.ledger` | the premise as the equality `0 = k` at the equation's own index, and the list the equation reads, which must be a `cons` whose head is the equation's right side | the reducer reads a `cons`'s head at the literal `0` alone, so the equation is that reduction and the guard is the only thing that fixes the index at it; a `nil` or variable list has no head to read, another right side states another equation, and an index the premise fixes elsewhere is the successor law's |
| ~~`repeat_succ`~~ retired: named theorem `repeat_succ` in `std/seq/mod.ledger` | the count `k` the successor equation adds one to, the repeated entry, and the premise `0 < k || 0 = k` | `repeat(a, k)` is `k` copies of `a` at every count the guard admits, so the sequence one copy longer is the entry consed onto it; at `k = -1` the count opens no copy, so the equation is false there and the guard is the whole of its hypothesis |
| ~~`repeat_length`~~ retired: named theorem `repeat_length` in `std/seq/mod.ledger` | the count `k` the length equation counts to, and the same premise | `repeat(a, k)` is `k` copies at a non-negative count, so `length` counts exactly `k`; at `k = -1` the sequence is `nil` and its length is `0`, so the unguarded equation states `0 = -1` |
| ~~`repeat_nth`~~ retired: named theorem `repeat_nth` in `std/seq/mod.ledger` | the count `j` the equation's sequence repeats, the index `i`, and the premise as the elaborated `Range(j)` | the count opens the positions `0` through `j - 1`, and every one of them reads the one repeated entry, so an index below the count reads `a`; past it the sequence has no entry to read |
| ~~`repeat_nonpos`~~ retired: named theorem `repeat_nonpos` in `std/seq/mod.ledger` | the count `k` the equation repeats and the premise `!(0 < k)` | `repeat(a, k)` is `nil` at every count at most zero, which is the reduction's own fact at a literal count; a positive count opens a copy and is not `nil`, so the negation is the whole of the hypothesis |
| ~~`product_repeat_succ`~~ retired | the count `k` and the repeated entry | retired: `Pow` is a measure definition and its equation `Pow_eq_succ` states the successor step under the same guard |
| ~~`product_equal`~~ retired | the two products of the equation and the premise as an equality of the two sequences | retired: the citations now read `Pow`'s measure equation, and no rule reads a product equality at variables |
| ~~`gfold_cons`~~ retired | the described value `Gfold_val`, the carrier, operation and identity, the functional-operation premise, and the original `some z in A` premise | the relation `Gfold` and its `the` description replace the rule; `gfold_cons` is a theorem over `Gfold_val` in `std/data/described.ledger` |
| ~~`gfold_equal`~~ retired | the two folds of the equation, their carrier, operation and identity, and the premise as an equality of the two sequences | retired: named theorem `gfold_equal` in `std/algebra/power.ledger` |
| ~~`of_fn_length`~~ retired: named theorem `of_fn_length` in `std/data/described.ledger` | `Of_fn(B, a, k, xs)` and `0 < k || 0 = k` | `length(xs) = k` |
| ~~`of_fn_nth`~~ retired: named theorem `of_fn_nth` in `std/data/described.ledger` | `Of_fn(B, a, k, xs)` and `idx in Range(k)` | `B(a + idx, nth(xs, idx, d))`, with `nth = x` under a functional `B` |
| ~~`filter_in`, `filter_out`~~ retired | the set-indexed `Filtered(xs, S)` and the two membership premises | the membership laws are theorems by data induction in `std/data/filter.ledger` |
| ~~`filter_distinct`~~ retired | `Distinct(xs, {})` and the distinctness laws at `Seq (Set (Set Int))` | `Filter_distinct` is a theorem by data induction in `std/data/filter.ledger` |
| ~~`cond_pos`~~ retired: named theorem `cond_pos` in `std/logic/conditional.ledger` | the condition the conclusion writes, as the premise states it | the term's first arm is what it is wherever the condition holds; the condition is a formula, so a premise about another one states nothing, and the conclusion's own condition is the whole of what the equation reads |
| ~~`cond_neg`~~ retired: named theorem `cond_neg` in `std/logic/conditional.ledger` | the premise as the negation of the condition the conclusion writes | the second arm is the term wherever the condition fails, and `!c` is that failure; the condition is not a term, so no equation about one is the premise |
| `the_intro` | the description `the(lv, P, d)` the conclusion writes, the binder it binds, the fallback `d` at the binder's sort, and the premise as an elaborated `some` over the description's own sort whose body is `P` conjoint with `all lv2 in S: P(lv2) => lv2 = lv` | the premise carries existence and uniqueness together, so the value the description names is the only one `P` holds of, and the conclusion is `P` at it. Drop uniqueness and `the(lv, lv = 1 \|\| lv = 2, d)` would name one of two values; drop existence and it would name nothing; and a `P` with no free `lv` would describe a value at large. Each is refused, and nothing else states anything about the term |
| `well_ordering` | a set term, an element of it, and a floor | the primitive declares `Set Int`, and the gate refuses a set at any other sort |
| `arith`, `rat_arith`, `ring` | a linear constraint on one variable, and `ring` a polynomial constraint | the primitive declares the number sorts it decides, and the gate refuses the rest |

A `data` declaration writes a sort, and three rules decide it: `data_inj`, `data_disjoint` and
`data_induction`. The declaration is declarations and not inferences, so those three are the whole of
what it adds to the rule list. `schedule::build` orders the declaration as itself: `Order.declarations`
carries `Decl::Data`, `check` prints one line for it, and `Order.datatypes` is what the replay
registers as a sort before it gates anything. A refusal is the declaration's own
(`Data::refusal`), so a report reads `FAIL data   X: …` and a use of it reads
`depends on X, which was refused`. A line above the declaration that names its sort or one of its
constructors is refused — `Uses: Tree_leaf comes before its declaration: `data Tree(A) = …`
introduces it below this line` — because a source line is read as the file is written; a line below
the declaration is the ordinary forward use and checks (`Measured: the forward use`).

`check --audit` prints one line per lemma and none for a def or a declaration: the primitives the
lemma stands on, then `backend:`, then the `sorts:` the elaboration resolved and the `given` premises
it declares. `std/data/tree.ledger`'s `Tree_leaf_or_node` is the sample, and it stands on no oracle at
all:

```text
std/data/tree.ledger: audit lemma Tree_leaf_or_node: backend: check
```

A law that declares no parameter of its own resolves no sort and states no `given`, so the line is the
backend alone: the sort the quantification ranges over is the declaration's, and the principle's one
parameter is the statement the citation supplies.

A rule that would need more than its sort — that a term denotes the same value below a binder, that
a set has a cardinality, that a relation is a function — is not a rule this kernel has. `eq_subst`
is the one whose shape reading was wider than its sort: replacing a term also rewrote its bound
occurrences, so `x + 1 = y` and `all x in Z: x < x + 1` reached `all x in Z: x < y`. It now stops at
a binder that binds a free variable of the replaced term.

#### A declared sort's three rules

The declaration is the whole of what the three rules read. `kernel/src/datatype.rs` holds the sorts a
replay accepted, the clause each constructor term belongs to, and the set constant each field's
binder ranges over; nothing there or in `rules/data.rs` names a datatype, so an arity the declaration
admits is an arity the rules decide.

The form is `data X(p…) = c₀ | c₁(fields…)`: a sort `X` at the parameters `p…`, one constructor term
`X_c₀` of no field and `X_c₁(…)` of one field per sort the clause writes. A field's sort is a
parameter, the declaration's own sort at those parameters, a carrier, a built-in sort, or another
sort declared above it; a constructor takes any number of fields, since no address arithmetic
carries them, and `tests/data/generated_tern.ledger` is the four-field instance — `data Tern(A) = tip
| fork(Tern(A), A, Tern(A), Tern(A))` — checked and certified through the emitted `inductive`.

A declaration is refused at the line, with the clause and the reason named: a recursive field that is
the declared sort at other parameters (a parameter-reordered family such as `data Pair(A, B) = stop
| step(Pair(B, A), A, B)` stays this refusal); a field whose sort no line declares, or which the file
declares below it one way (a field that cites a later declaration back in a cycle is a mutual block,
below); a field of a declared sort applied to names that are not the declaration's own, or to a count
the sort does not take; and a parameter written with arguments. Each message is pinned in
`crates/cli/tests/refusals.rs` beside its fixture under `tests/refusals/`.

#### A value-indexed family

A `data` declaration may take one value index written at the parameter list as `name : Int` or as
`name : S` where `S` is a declared `data` sort — parameterless, or applied to first-order sort
arguments in a juxtaposition `Bag A` (the parenthesized `Bag(A)` is the same sort) — and its
constructors write their result index with `at index = term`:

```
data Vec(A, n : Int) = vnil at n = 0 | vcons(A, Vec(A, k)) at n = k + 1
data Nat = zero | succ(Nat)
data Vec(A, n : Nat) = vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)
```

The index is an `Int` term or a constructor application at the declared index sort; `SortName::Indexed`
carries the sort parameters and the index term, so `Vec(A, 3)`, `Vec(A, k + 1)` and
`Vec(A, Nat_succ(k))` are sorts, and `vcons(A, Vec(A, k))` names the local index variable `k` its
recursive field determines. A recursive field must be at a local index variable, the constraint must
mention every such variable (so the constructor determines its result index), and the index sort is
`Int` or a declared data sort applied to first-order sort arguments — the family's own sort
parameters, concrete built-in sorts, `Set`/`Seq`/product sorts, or another non-indexed declared
data sort applied to such arguments (`Bag(Int)`, `Bag(Seq(Nat))`, `Bag(Box(Int))`) — so a sort index
written directly as a literal compound sort (`Seq Int`, `Seq A`, `Set Int`, `Int * Rat`) is still
refused with the existing Int message, while an unknown or malformed sort argument (`Bag B`, or
`Bag(Int, Int)` at the wrong arity) is refused with the applied-sort message. On a declared-sort
index the constraint is read structurally as constructors of that sort over the constructor's
fields and its recursive field's local index variables (`vcons(x : A, Vec(A, k)) at n = Bag_badd(x,
k)`); a constraint naming a constructor of another sort, or applying a constructor at the wrong
arity, is refused, and the index sort's own `data_inj`/`data_disjoint` discharge index equalities
and apartnesses rather than integer arithmetic. A field may be named (`x : A`), which is the name
the constraint uses; the constraint must still mention every recursive field's index variable.
`tests/refusals/data_index_undetermined.ledger`, `data_index_fresh_non_affine.ledger`,
`data_index_fresh_outside.ledger`, `data_index_field_outside.ledger`,
`data_index_sort.ledger`, `data_index_sort_sequence.ledger`, `data_index_set.ledger` and
`data_index_product.ledger` (`Seq Int`, `Seq A`, `Set Int`, `Int * Rat`) pin the literal compound
messages, and `data_index_malformed.ledger` pins the Int message;
`data_index_sort_parameters.ledger` (`Bag B`) and `data_index_sort_argument.ledger` (`Bag(Int, Int)`) pin the
applied-sort refusals; `data_index_constraint_constructor.ledger` pins a constructor of another sort
and `data_index_constraint_constructor_applied.ledger` the same at an applied index sort;
`tests/refusals/data_index_fresh_sort.ledger` pins a fresh constructor-introduced index variable
placed at the wrong index sort (`Bad's constraint `n = Bag_badd(Bag_bempty, k)` introduces k at
sort A, and the index sort is Bag(A): a constructor-introduced index variable is typed at the index
sort`), and `data_index_fresh_inconsistent.ledger` pins a fresh variable used at two sorts in one
constraint (`Bad's constraint `n = Bag_badd(k, k)` uses k at both Bag(A) and A: a
constructor-introduced index variable has one sort`); `tests/refusals/data_indexed_family.ledger`
stays refused because the surface indexes an `Int` term on fixed sort parameters and does not
reinterpret parameter reordering as an index.

A numeral in an index position at a declared data sort reads that sort's constructor chain in every
position, not only in a statement: `Vec(A, 3)` in a `data` field sort, a constructor constraint
(`at n = 3`), a lemma statement, a definition signature, a proof step and an indexed-family term
application all become the same index term. The reading is structural (`Data::numeral_reading`): a
declared sort has a numeral form exactly when its two constructors are one nullary and one unary
recursive at the declaration's parameters, and `n ≥ 0` becomes the nullary constructor wrapped in
the unary recursive one `n` times (`Nat_succ(Nat_succ(Nat_succ(Nat_zero)))` for `3`); the check is
on constructor shape, never on the name `Nat`. `Int` indices keep their literal, so `VecI(A, 3)` is
unchanged. `ast::numeral::normalize_numeral_declaration` applies the reading over the scheduled
declarations with every declared sort in scope, before the kernel replay and before emission. A
literal at a declared sort with no numeral form, or a negative literal at a declared sort, is
refused; `Set`/`Seq` and other non-term index sorts keep the index-sort refusals above. Emission
writes the chain in the field sort (`| box : Vec A (Nat.succ (Nat.succ (Nat.succ Nat.zero))) → Box
A`), the constructor constraint, the statement binder and the definition signature, and it builds
under the pin. `tests/data/index_numeral.ledger` (`Three`, `Box`, `Vec_three_self`, `Box_box_self`,
`Unbox`, `Vec_three_some`) checks `10 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::an_index_numeral_checks_with_its_declared_sort_chain` and emitted/built by
`crates/certify/tests/data.rs::an_index_numeral_emits_its_declared_sort_chain` and
`the_index_numeral_builds_in_lean`; `index_numeral_no_form` and `index_numeral_negative` pin the two
refusals.

A definition call in a declared-sort constructor constraint or a computed field index is an index
term: the scheduled declarations unfold macros (`Def`) by substituting their parameters and
structural definitions (`Function`) by rewriting a constructor-headed matched argument through the
arm it picks, recursively, before the constraint or field term is read as a constructor term. With
`def Flip(n : Nat) : Nat = Nat_succ(n)`, `data Even(n : Nat) = ezero at n = Flip(k) |
esucc(Even(k)) at n = Flip(k)` normalizes both constraints to `Nat_succ(k)` (so `ezero` introduces
`k`, `esucc` binds it, and the laws, match refinement and fibre induction read the normalized
constraint), and `Box(A, Double(Nat_zero))` normalizes the field index through the structural
`Double` to `Nat.zero`. The normalized term is what the `data` declaration carries into
`data_inj`/`data_disjoint`, match refinement, fibre `data_induction` and Lean emission. A call that
still leaves a non-constructor term (`Raw(k)`), a recursive call on a symbolic variable (`Double(k)`),
a wrong-arity call (`Flip(k, k)`) and a call at another sort whose result is no term at the target
index (`Three(Nat_zero)` at `Nat`, unfolding to the integer `3`) stay refused; the exact messages are
pinned below. `tests/data/definition_index_term.ledger` checks `19 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_definition_call_index_term_checks_in_constraints_fields_and_laws` and
emitted/built by
`crates/certify/tests/data.rs::a_definition_index_term_emits_the_normalized_constraints_and_fields`
and `the_definition_index_term_fixture_builds_in_lean`. A non-indexed law over a sort with a value
parameter writes its value-parameter binders and ascribes the constructor equality in Lean, so its
implicit parameter is in scope (`Box_box_injective {A : Type} {n : Nat}`). The refusal fixtures are
`data_definition_index_symbol.ledger`, `data_definition_index_symbolic.ledger`,
`data_definition_index_arity.ledger`, `data_definition_index_ill_sorted.ledger` and
`data_definition_index_constraint_sort.ledger`.

#### A sort alias

`sort Name(params) = Sort` is a declaration that names a sort for reuse: `sort V0(A) = Vec(A,
Nat_zero)`, `sort Pair3(A) = Vec(A, 3)` beside the numeral reading above, and a parameterless alias
`sort Vec3 = Vec(A, 3)` over a carrier the file's declared sorts already bind. The parameters the
parentheses list are the sort parameters the alias binds; `V0(Int)` substitutes `Int` for `A` in
the target. `ast::alias::expand` runs on the scheduled declarations before `normalize_indexed`,
numeral normalization, the kernel replay and emission, expanding every use in every sort position —
a `data` field sort, a lemma statement, a definition signature and result, a `data` parameter or
index sort, a `relation` column, an indexed family's sort argument, a constructor or field index
term and nested `Seq`/`Set`/product sorts. The alias declaration stays as a `sort` line in `check`
output and emits no Lean of its own; the emitted Lean inlines the expansion in each use, so no
`abbrev` is needed to reduce it. `tests/data/sort_alias.ledger` (`V0`, `Pair3`, `Vec3`, `Bump`'s
field at `V0`, `V0_self`, `V0_is_expansion`, `Keep`, `Keep_expansion`, `Pair3_self`, `Vec3_self`,
`Holds`'s column and `Bump_field`) checks `14 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_sort_alias_checks_as_its_expansion` and emitted/built by
`crates/certify/tests/data.rs::a_sort_alias_emits_its_expansion` and
`the_sort_alias_builds_in_lean`. The emitted field is `| bump : Vec A Nat.zero → Bump A`, the
statement at the numeral alias is `theorem Pair3_self ... (v : Datatype.Vec α2 (Datatype.Nat.succ
(Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero))))`, and the relation column is `inductive
Holds {α4 : Type} : Datatype.Vec α4 (Datatype.Nat.zero) → Prop where`. A cyclic alias names its
cycle (`sort S = S` is `sort S is cyclic: S -> S`; mutual `A`/`B` names `A -> B -> A` and `B -> A
-> B`), a use at the wrong parameter count names both counts (`One takes 1 parameter(s), and this
use supplies 2`, or `0` for a bare one-parameter alias), a constructor term on the right-hand side
is refused (`sort Bad's right-hand side is Box_box, and Box_box is a constructor's term, not a
sort`) and a right-hand side that is no sort expression is a parser refusal (`a declaration was
expected`).

#### A constructor's result index introduces a fresh index variable (the `Fin`, `Int` and tuple forms)

A variable in a declared-sort index constraint that **no field binds** is a constructor-introduced
(implicitly quantified) index variable: `data Nat = zero | succ(Nat)`, `data Fin(A, n : Nat) =
fzero at n = Nat_succ(k) | fsucc(Fin(A, k)) at n = Nat_succ(k)`. `fzero`'s constraint names the
fresh `k` at the index sort, so `Fin_fzero` has sort `Fin(A, Nat_succ(k))` for any `k`; `fsucc`'s
recursive field `Fin(A, k)` binds `k` as before and its constraint determines `Nat_succ(k)`. The
freshness is structural (`ast::constructor_fresh_vars` is the variables of every component's
constraint no field binds, each typed at that component's index sort): for a tuple-indexed family
`data PairIdx(A, x : Nat, y : Nat) = mk at x = Nat_succ(k), y = Nat_succ(j)` `mk` introduces two
fresh declared-sort variables, and `data PairShared(A, x : Nat, y : Nat) = both at x = Nat_succ(k),
y = Nat_succ(k)` introduces one shared fresh variable typed at the one sort both components name.
The constraint's constructors type each fresh variable at its position: `Bag_badd(Bag_bempty, k)`
refuses `k` at the payload sort `A` rather than the index sort `Bag A`, `Bag_badd(k, k)` refuses
one variable at two sorts, and a tuple-indexed fresh variable used at two different component sorts
(`data Bad(A, n : Nat, m : Int) = c at n = Nat_succ(k), m = k + 1`) refuses `c's constraint `m = k +
1` uses k at both Nat and Int: a constructor-introduced index variable has one sort`.

At an `Int` index the same variable is introduced when the constraint is affine over `Int` variables
and numerals: `data Step(n : Int) = here at n = k * 2 | next(Step(k)) at n = k + 1` and
`data Window(n : Int) = win at n = k + k` introduce `k` at `Int`, so `Step_here` has sort
`Step(k * 2)` and `Window_win` has sort `Window(k + k)`. A tuple of `Int` components introduces
affine fresh variables in each component, including one variable shared across components:
`data IPair(n : Int, m : Int) = ip at n = k * 2, m = k + 1` has `IPair_ip` at `IPair(k * 2, k +
1)`. A constraint whose fresh variable cancels (coefficient zero) keeps `data_index_undetermined`
on a single index and `c's constraint for component n mentions k, which no field's index binds, so
it does not determine component n` on a tuple component, a non-affine constraint (or product of
variables) is refused as `... is not affine, and an Int index constraint is affine over Int
variables and numerals`, and a term outside integer arithmetic is refused as `... writes <term>,
and an Int index constraint is integer arithmetic over Int variables and numerals`. A constructor
application allocates a fresh term metavariable for each constructor-introduced variable and unifies
it with the expected result index tuple component by component; the affine solver solves `k * 2 =
6` as `k = 3`, `k * 2 = j * 2` as `k = j`, and the two tuple equations `n = k * 2`, `m = k + 1`
jointly for the shared `k`, and compares affine indices up to ring equality (`k * 2` and `k + k`).
`data_inj`, `data_disjoint`, match refinement works by the same independent component refinement,
`absurd` accepts an arm whose affine index equation has no integer solution (`affine_conflict`) or
whose declared-sort component is apart, and fibre `data_induction` binds every component's fresh
variable over that component's index sort in each constructor's step. The emitted Lean builds the
implicit index arguments explicitly when the solved term is a closed or local Lean term, so
`Step_here` at `Step(6)` writes `(Step.here (k := 3) : Step 6)` and `IPair_ip` at `IPair(6, 4)`
writes `(IPair.ip (k := 3) : IPair 6 4)`.

Lean emission writes `inductive Fin (A : Type) : Nat → Type where | fzero : {k : Nat} → Fin A
(Nat.succ k) | fsucc : {k : Nat} → Fin A k → Fin A (Nat.succ k)`, with `Fin_fzero_injective`
(trivial at the empty field conjunction), `Fin_fsucc_injective`, `Fin_fzero_fsucc_apart`,
`Fin_cases` (`∃ (k : Nat), «idx0» = Nat.succ k ∧ HEq u (Fin.fzero : Fin A (Nat.succ k))` beside the
`fsucc` disjunct), and `Fin_principle` at the fibre motive with
`(h_fzero : ∀ {k : Nat}, P (Nat.succ k) (Fin.fzero : Fin A (Nat.succ k)))` and the recursor minor
`(fun {k} => h_fzero)`. A structural definition `Fin_to_nat` and the impossible-arm `Fin_empty`
build under the pin. The `Int` form writes `inductive Step : ℤ → Type where | here : {k : ℤ} → Step
(k * 2) | next : {k : ℤ} → Step k → Step (k + 1)` and `inductive Window : ℤ → Type where | win : {k
: ℤ} → Window (k + k)` with their laws, principles and fibre recursion. `tests/data/fin.ledger`
checks `12 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_fin_fresh_index_checks_with_its_laws_and_structural_definition`
and emitted/built by
`crates/certify/tests/data.rs::a_fin_fresh_index_emits_its_indexed_inductive_and_laws` and
`the_fin_fresh_index_builds_in_lean`. `tests/data/int_fresh_index.ledger` checks `18 checked, 0
refused`, pinned by
`crates/cli/tests/data.rs::an_int_fresh_index_checks_with_its_applications_laws_and_fibre` and
emitted/built by
`crates/certify/tests/data.rs::an_int_fresh_index_emits_its_indexed_inductives_and_laws` and
`the_int_fresh_index_builds_in_lean`. The tuple form emits each fresh implicit index binder per
component: `inductive PairIdx (A : Type) : Nat → Nat → Type where | mk : {k : Nat} → {j : Nat} →
PairIdx A (Nat.succ k) (Nat.succ j)`, `inductive PairShared (A : Type) : Nat → Nat → Type where |
both : {k : Nat} → PairShared A (Nat.succ k) (Nat.succ k)` and `inductive IPair : ℤ → ℤ → Type
where | ip : {k : ℤ} → IPair (k * 2) (k + 1)`; the recursive `PairRec` emits `| rzero : {k : Nat} →
PairRec A (Nat.succ k) Nat.zero` and `| rsucc : {j : Nat} → {k : Nat} → A → PairRec A j k →
PairRec A (Nat.succ j) (Nat.succ k)`. `tests/data/multi_index_fresh.ledger` checks `19 checked, 0
refused`: `PairIdx`/`PairShared`/`IPair` applications, `PairRec` with `data_inj`, `data_disjoint`,
match refinement and impossible-arm `absurd`, a structural definition and fibre induction binding
both component variables, crossing `PairIdx`/`PairShared`/`IPair` and `PairRec` into Lean's indexed
inductives, cases, principles, `nomatch`, and solved `(k := 3)` arguments; pinned by
`crates/cli/tests/data.rs::a_multi_index_fresh_family_checks_with_its_laws_and_fibre` and
emitted/built by
`crates/certify/tests/data.rs::a_multi_index_fresh_family_emits_its_indexed_inductives_and_laws`
and `the_multi_index_fresh_family_builds_in_lean`.

A constructor application infers its result index from its recursive fields: `vcons(x, xs)` has
sort `Vec(A, k + 1)` when `xs : Vec(A, k)`, and a term whose index does not match a constructor's
constraint is refused at sort unification. `tests/data/indexed_vec.ledger` states the `Vec` family,
`data_inj` at `vcons`, `data_disjoint` between `vnil` and `vcons`, and the structural definition
`Length(v : Vec(A, n)) : Int` recursing on the tail at its constrained index; `crates/cli/tests/data.rs`
pins its `5 checked, 0 refused` and `crates/certify/tests/data.rs` pins its emission and Lean build.
`tests/data/indexed_nat_vec.ledger` states the declared-sort form (`data Nat = zero | succ(Nat)`, the
`Nat`-indexed `Vec`, its laws, the structural definitions `Length` and `Code`, and the fibre lemma
`Vec_code`), pinned at `9 checked, 0 refused` in `crates/cli/tests/data.rs` and with its emission and
Lean build in `crates/certify/tests/data.rs`. `tests/data/indexed_bag.ledger` states the applied
index sort (`data Bag(A) = bempty | badd(A, Bag(A))`, `data Vec(A, n : Bag A) = vnil at n =
Bag_bempty | vcons(x : A, Vec(A, k)) at n = Bag_badd(x, k)`, its laws, `Length`, `Elements` and the
fibre lemma `Vec_elements`), pinned at `9 checked, 0 refused` in `crates/cli/tests/data.rs` and with
its emission and Lean build in `crates/certify/tests/data.rs`. `tests/data/index_applied_sort.ledger`
states a declared data sort at first-order arguments: `Bag(Int)` indexing `Bad` and the recursive
`BagVec` (with `BagIntSum`'s pattern clauses reading `Bag(Int)`'s payload at `Int`, `BagVec_apart`,
`BagVec_bvcons_inj`, `BagVec_code` and the fibre lemma `BagVec_code_fibre`), `Bag(Seq(Nat))`
indexing `SeqBag`, and `Bag(Box(Int))` indexing `BoxBag`; pinned at `18 checked, 0 refused` in
`crates/cli/tests/data.rs` and emitted/built by
`crates/certify/tests/data.rs::an_applied_index_sort_family_emits_its_indexed_inductives_and_laws`
and `the_applied_index_sort_family_builds_in_lean`.

Lean emission writes the indexed `inductive Vec (A : Type) : ℤ → Type` with
`| vnil : Vec A 0` and `| vcons : {k : ℤ} → A → Vec A k → Vec A (k + 1)`, and at a declared-sort
index the same over the sort's own Lean type: `inductive Vec (A : Type) : Nat → Type` with
`| vnil : Vec A Nat.zero` and `| vcons : {k : Nat} → A → Vec A k → Vec A (Nat.succ k)`, and at an
applied index sort over that sort at the family's parameter: `inductive Vec (A : Type) : Bag A →
Type` with `| vnil : Vec A Bag.bempty` and `| vcons : {k : Bag A} → (x : A) → Vec A k → Vec A
(Bag.badd x k)`; at concrete arguments the same indexed inductive writes the argument through —
`Bad (A : Type) : Bag ℤ → Type`, `BagVec (A : Type) : Bag ℤ → Type` with `(x : ℤ)` and
`Bag.badd x k`, `SeqBag : Bag (_root_.List Nat) → Type`, and `BoxBag : Bag (Box ℤ) → Type`. The constructor law's conclusion is over all fields; a field the result index
names is forced in Lean's equality and the injectivity law binds it once (`Vec_vcons_injective
{A : Type} {k : Bag A} (f0 : A) (f1 : Vec A k) (g1 : Vec A k) (h : Vec.vcons f0 f1 = Vec.vcons f0 g1) :
f0 = f0 ∧ f1 = g1`), while the kernel's `data_inj` still reads the field equality as the trivial one
at the shared fibre. The injectivity law sits at the constructor's shared index; the apartness law carries the index-equality
hypothesis and the `HEq` premise, proved on `Int` by solving the linear index equation and eliminated
at a declared sort by the index sort's own apartness law; `Vec_cases` is the fibre disjunction over
`HEq`; and `Vec_principle` is `Vec.rec` at the full index motive `P : (n : ℤ) → Vec A n → Prop` or
`P : (n : Nat) → Vec A n → Prop`. `Length` emits with `{n : ℤ}` or `{n : Datatype.Nat}` and recurses
on the constrained field. Cross-index equality of one family is emitted as `False` (the kernel reads
it only through `data_disjoint` on disjoint fibres); same-index equality is ordinary Lean equality.

Elimination at the fibre threads that index. `data_induction` over an indexed family (`all v in
Vec(A, n): P(v)`) binds the constructor's local index variables over the index sort (`Int` for
`all k in Z`, the declared sort for `all k in Nat`), writes the motive at the constructor's
constraint for each conclusion (`vnil` at `0` or `Nat_zero`, `vcons` at `k + 1` or `Nat_succ(k)`) and
at the recursive field's index for each induction hypothesis, and concludes at the variable fibre
index. A given that states the motive at the variable index instead of discharging
the constructor's constraint is refused (`the given for Vec_vnil is \`0 = 0\`, and the step says \`0 =
n\``). The emitted step applies `Vec_principle` at the index motive `fun (m : ℤ) (v : Vec α m) => …`
and supplies it the conclusion's index.

A `match` on an indexed value refines the index variable in each arm from the constructor's constraint
(`n = 0` in the `vnil` arm, `n = k + 1` in the `vcons` arm); the refinement joins sort unification, so
a definition arm or a match term in a statement returns the scrutinee's fibre, and a nested match
keeps working. An arm whose result does not fit the refinement is refused (`the vcons arm of match on
Vec has sort Vec[0], and Bad's result is Vec[n]: the constructor's index constraint is k + 1, so the
arm does not refine the fibre index`). Emission is Lean's indexed `match`, whose own dependent pattern
matching refines the index; a constructor with a constant constraint carries its own annotation while
one constrained by a field's index infers it from the fields. The body `absurd` marks a match arm
unreachable: it is accepted only when the constructor's index constraint contradicts the scrutinee's
index by the index sort's own apartness — different constructors, or injectivity down a shared
constructor — and refused otherwise. Thus `def Head(v : Vec(A, Nat_succ(k))) : A = match v with |
vnil => absurd | vcons(x, xs) => x` checks over the `Nat` index, and a nested match's absurd arm
checks in a definition arm and in a lemma statement. The `Int`-indexed `def Head(v : Vec(A, k + 1)) :
A = match v with | vnil => … | vcons(x, xs) => x` stays refused because `0 = k + 1` holds at
`k = -1`; with `absurd` it is refused for the non-contradictory index (`the vnil arm of match on Vec
writes an absurd body, and the arm's index constraint 0 does not contradict the scrutinee's index k
+ 1 by the index sort's apartness`). For a match whose scrutinee sits at a concrete affine `Int` index (for example `Step(1)` with the parity-impossible `here` constraint `1 = k * 2`) and an `absurd` arm is unreachable by an integer contradiction, emission generalizes the match into a local index helper `let «match.aux» («match.idx» : ℤ) (s' : Step «match.idx») : «match.idx» = (1) → S := match s' with | Step.here => fun h => False.elim (by omega) | Step.next xs => fun _ => …; «match.aux» (1) s rfl`, discharging the impossible arm by `omega`; ordinary variable-index matches still emit Lean's dependent match with unreachable arms omitted. `tests/data/affine_parity_absurd.ledger` checks `3 checked, 0 refused` (`def Step_at_one` and the match term `Step_one_same`), pinned by `crates/cli/tests/data.rs::affine_parity_absurd_checks`, emitted by `crates/certify/tests/data.rs::affine_parity_absurd_emits_generalized_match`, and built by `the_affine_parity_absurd_fixture_builds_in_lean`.

A `match` on a scrutinee variable refines the result sort per arm by substituting the arm's pattern
term for the scrutinee variable: the kernel adds the refinement `n := c(x…)` while an arm is read and
normalizes the result sort's index terms with it, so `def Fin_of_nat(n : Nat) : Fin(A, Nat_succ(n))
= match n with | zero => Fin_fzero | succ(k) => Fin_fsucc(Fin_of_nat(k))` checks the `zero` arm at
`Fin(A, Nat_succ(Nat_zero))` and the `succ(k)` arm at `Fin(A, Nat_succ(Nat_succ(k)))`; recursion on
`n`'s `succ` field is structural. The same walk reads a match term in a statement and nests matches
(the outer refinement stays in force): each arm's sort is generalized back over its pattern to the
common result family, which is the match's sort. A value parameter's name is substituted by its
argument term in a definition's result sort, so a recursive call at `k` has sort
`Fin(A, Nat_succ(k))` rather than the declaration's formal `n`. A constructor-headed compound
scrutinee (`Nat_succ(k)`, `pair(a, b)`, `Vec_vcons(x, xs)`, a nullary constructor, or a sequence
`nil`/`cons`) refines the result sort through the constructor's equality with each arm's pattern:
the matching arm reads its fields unified with the scrutinee's fields (`succ(j)` on `Nat_succ(k)`
has `j = k`) and its result sort is generalized back to the enclosing scope, while an arm whose
pattern constructor differs is unreachable and accepts `absurd` — the absurd-body rule reads the
constructor discrepancy as the contradiction. Thus `(match Nat_succ(k) with | zero => absurd |
succ(j) => Vec_vnil)` checks at a dependent result sort, a non-dependent compound match keeps
checking, and an unreachable arm that writes a term at another result sort is refused (`the zero
arm of match on Nat is unreachable, and an unreachable arm writes absurd`). A dependent match whose
scrutinee is neither a variable nor constructor-headed is refused (`match on NatId(k) refines the
result sort, and the scrutinee is no variable`), and an arm sort whose binder stands outside its
pattern is refused (`the fsucc arm of match on Fin has sort Fin[Nat_succ(Fin_to_nat(xs))], and its
pattern Fin_fsucc(xs) does not determine the result sort: xs stands outside the pattern`; and on a
compound scrutinee `the succ arm of match on Nat has sort Box[j], and its pattern
Nat_succ(Nat_succ(j)) does not determine the result sort: j stands outside the pattern`).
`tests/data/compound_scrutinee_match.ledger` checks `17 checked, 0 refused`: declaration, product,
sequence, nullary and indexed constructor heads, field unification, the impossible `absurd` arm, a
non-dependent nested compound match and its emitted Lean `match` over the normalized scrutinee
`Datatype.Nat.succ k`, pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` with
its Lean build; `tests/refusals/dependent_match_nonconstructor_scrutinee.ledger` and
`dependent_match_compound_pattern.ledger` pin the two new refusals. A `let`-bound abbreviation is
read through before that head reading: a match on `x` from `let x = Nat_succ(k)` reads the
`Nat_succ(k)` head, a nested `let` to any depth reads through, and a `let`-bound product reads the
`pair(a, b)` head, under both the formula `let` and the term `let`; a let-bound variable whose
value has no constructor head keeps the variable match. `tests/data/let_scrutinee_match.ledger`
checks `10 checked, 0 refused` (the term and formula forms, nested `let`, a product scrutinee, the
direct X3 matches and a let-bound variable's emitted match), pinned in `crates/cli/tests/data.rs`
and `crates/certify/tests/data.rs` with its Lean build;
`tests/refusals/let_scrutinee_unreachable_body.ledger` pins the same unreachable-arm refusal
through the `let` (`the zero arm of match on Nat is unreachable, and an unreachable arm writes
absurd`). Emission is Lean's dependent match with
the arm's refined result sort written at the motive — `(match n with | Datatype.Nat.zero =>
(Datatype.Fin.fzero : Datatype.Fin α (Datatype.Nat.succ Datatype.Nat.zero)) | Datatype.Nat.succ k
=> Datatype.Fin.fsucc ((Fin_of_nat k : Datatype.Fin α (Datatype.Nat.succ k))) : Datatype.Fin α
(Datatype.Nat.succ n))` — and an indexed constructor or function application ascribes its indexed
result sort when every index variable it writes is a bound Lean name. `std/data/vec.ledger` gains `Fin_of_nat` and the laws
`Fin_of_nat_zero`, `Fin_of_nat_succ`, `Fin_of_nat_to_nat`; `tests/data/dependent_match.ledger`
states them with `Match_statement` (`8 checked, 0 refused`), pinned in `crates/cli/tests/data.rs`
and `crates/certify/tests/data.rs` with its Lean build; `tests/refusals/
dependent_match_scrutinee.ledger`, `dependent_match_nonconstructor_scrutinee.ledger`,
`dependent_match_pattern.ledger` and `dependent_match_compound_pattern.ledger` pin those refusals in
`crates/cli/tests/refusals.rs`. `tests/data/head_positive_index.ledger`
states that `Nat`-indexed form with `Head`, `Head_vcons`, the nested forms and the injectivity case
(`11 checked, 0 refused`);
`tests/refusals/head_int_positive_index.ledger` and `head_int_not_absurd.ledger` pin the two refusals;
`absurd` outside a match arm is pinned as `absurd_outside_arm.ledger` (`absurd is the body of an
unreachable match arm, and it stands nowhere else`).
A nested match's arm refinement is conjoined with the scrutinee's already-refined index: the outer
arm's substitution is applied to the inner scrutinee's index before the inner constructor's
constraint is read, a constraint of the same constructor binds its local index variables to the
scrutinee's corresponding fields, and a constraint apart at the index sort leaves the arm
unreachable (`absurd`). On the declared-sort family (`data Nat = zero | succ(Nat)`, `data Vec(A, n :
Nat) = vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)`), `Swap(a : A, v : Vec(A,
n), w : Vec(A, n)) : Vec(A, n)` checks with `absurd` in the contradictory inner arms (`n = Nat_zero`
in the outer `vnil` arm apart from the inner `vcons` constraint `Nat_succ(k)`, and the outer `vcons`
arm joining the inner `vcons` constraint while the inner `vnil` constraint is apart);
`tests/data/dependent_pair.ledger` states `Swap`, `Swap_nil` and `Swap_vcons` (`5 checked, 0
refused`), pinned in `crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` with its Lean
build. The same shape over the `Int` index stays refused because `0 = k + 1` is satisfiable at `k =
-1` and no apartness contradicts it (pinned as `tests/refusals/dependent_pair_int.ledger`, `the vcons
arm of match on Vec has sort Vec[k + 1], and the constructor's index constraint is k + 1, so the arm
does not refine the fibre index`), and two indexed values at genuinely distinct indices stay
refused naming the sort mismatch: `tests/refusals/dependent_pair_indices.ledger`
keeps `data Flag = on | off(Flag)` as a refusal fixture and pins `the vnil arm of match on Vec has sort
Vec[n], and Zip's result is Vec[m]: the constructor's index constraint is Flag_on, so the arm does not
refine the fibre index`.

A family may take a tuple of value indices, each at `Int` or at a declared parameterless data sort:
`data Pair(A, n : Nat, m : Nat) = pair_nil at n = Nat_zero, m = Nat_zero | pair(A, Pair(A, k, j))
at n = Nat_succ(k), m = Nat_succ(j)`, and the equality family `data Id(A, x : Nat, y : Nat) = refl
at x = y`. Each constructor writes one constraint per component; a recursive field's index is a
tuple of local index variables (`Pair(A, k, j)` binds `k` and `j`), and the constraint tuple
determines each component from those variables. An equation between two index components (`refl at x
= y`) unifies them and chooses the common index as a free local variable, which the constructor
carries as an implicit index field (`Id_refl(x)` has one field at `Nat`); a constraint that omits a
component (`c at n = 0`) is refused with `c writes no constraint for component m, so its result index
component m is undetermined`, a recursive index tuple whose variable no component constraint
determines is refused with `c's recursive field index tuple binds j, and its constraints do not
mention it, so they do not determine component m`, and a recursive field whose index tuple has the
wrong arity is refused with `c's recursive field writes Bad(A, k), and a recursive field is at a
local index variable tuple of 2 component(s)`. A variable in a component constraint that no field
binds is a fresh constructor-introduced index variable typed at that component's index sort (the
`Fin`/`Int`/tuple form above), so `PairIdx`, `PairShared`, `IPair` and `PairRec` in
`tests/data/multi_index_fresh.ledger` check `19 checked, 0 refused`, pinned in
`crates/cli/tests/data.rs` and emitted/built in `crates/certify/tests/data.rs`.
`tests/refusals/data_multi_index_undetermined.ledger`, `data_multi_index_tuple.ledger` and
`data_multi_index_malformed.ledger` pin the missing and unbound component messages.
`tests/data/indexed_multi.ledger` states `Pair` with its injectivity, disjointness, structural
recursion and fibre induction, `Id` with its match refinement and fibre induction, and an
`Int`-tuple `IPair(A, 0, 1)` sort (`16 checked, 0 refused`), pinned in `crates/cli/tests/data.rs`
and with emission and a Lean build in `crates/certify/tests/data.rs`.

Lean emission writes the multi-index `inductive Pair (A : Type) : Nat → Nat → Type` with
`| pair_nil : Pair A Nat.zero Nat.zero` and `| pair : {k : Nat} → {j : Nat} → A → Pair A k j → Pair A
(Nat.succ k) (Nat.succ j)`, and `inductive Id (A : Type) : Nat → Nat → Type` with
`| refl : (x : Nat) → Id A x x`. The `Id` constructor's index is forced by its field, so Lean gives
it no `injEq`; the emitted `Id_refl_injective` is the trivial law at the forced index, while
`Id_cases` is the disjunction `∃ f0, idx0 = f0 ∧ idx1 = f0 ∧ HEq u (Id.refl f0)` and `Id_principle`
is the two-component recursor prover `∀ idx0 idx1 u, P idx0 idx1 u`. `Pair_cases` and
`Pair_principle` carry both component constraints and the recursor at `P : (n m : Nat) → Pair A n m →
Prop`; the apartness law carries a `Nat.zero = Nat.succ` equality per component whose index sort is
apart and closes by that sort's own apartness (`exact Nat_zero_succ_apart k hn0`). Fibre induction
binds each index component in the motive (`fun («fibre.index0» : Nat) («fibre.index1» : Nat) (v :
…) => …`), each step binds its constructor's local index tuple and component constraints, and a match
on `Id` reads the forced field from the scrutinee's own index component.

The set constant of a parameterised indexed sort is the sort at the declaration's sort parameters
and the given index: `Id(A, k, k)` and `Set(Id(A, k, k))` normalize to one kernel form, so `z_in`,
`all`/`some` and comprehension accept either, and an indexed constructor's membership
`Id_refl(k) in Id(A, k, k)` checks and emits `(Set.univ : Set (Datatype.Id α (k) (k)))`. A sort whose
parameter is not the declaration's own (``Id is applied to `B`, and Id's parameter A is written for
the declaration's own``), a value or index term at another sort (``Tag's value parameter 0 `Nat_zero`
is Nat, and a value parameter is Int``, ``Id's index component 0 `n` is Int, and an indexed family's
index is Nat``), or an omitted index (`Id is applied to 2 argument(s), and it takes 3`) is refused.
`tests/data/id_parameterised.ledger` states the parameterised `Id(A, x, y)` with its laws, the bare
and `Set` memberships, and `Vec`/`Fin` memberships (`19 checked, 0 refused`), pinned in
`crates/cli/tests/data.rs`, and emitted and built in `crates/certify/tests/data.rs`.

#### A value parameter on a `data` sort

A `data` header item `x : S` at any first-order sort `S` that **no constructor
constrains** is a value parameter, not an index. It is written in the same parameter list as the
sort parameters and the index (`data Box(x : Int) = box`, `data Tag(A, x : Int) = tag`, and the mix
`data Vec2(A, x : Int, n : Nat) = vnil at n = Nat_zero | vcons(A, Vec2(A, x, k)) at n =
Nat_succ(k)`). The split is structural: leading header items that no constructor writes an `at`
constraint for become value parameters; the first header item a constructor constrains starts the
index list, and every later header item is an index, so a header item some constructor omits keeps
the existing undetermined-index refusal (`data_multi_index_undetermined` and the new
`data_value_parameter_index_undetermined` both print `c writes no constraint for component m, so its
result index component m is undetermined`). A value parameter is not constrained by any constructor:
every constructor is available at every value of it (`Box_box : Box(k)` for every `k`), the sort at
any value term is a sort (`Box(3)`, `Box(k)`, `Tag(A, k)`, `Vec2(A, k, n)`), and `Box(3)` and
`Box(4)` are distinct sorts — a value at one does not check where the other is required, pinned as
`tests/refusals/data_value_parameter_sort.ledger` (`definition Use argument 1 has sort Box[3], and
its signature says Box[4]`).

A constructor's sort at a parameter value is that value, `data_inj` reads its fields at the same
parameter value, and `data_induction` works at a fixed parameter: the motive ranges over the sort at
that parameter and the emitted recursor is parametric in the value binder. For `Box(x)` the Lean
`inductive Box (x : ℤ) where | box : Box x` has `Box.box {x : ℤ} : Box x` and `Box.rec {x : ℤ}
{motive : Box x → Sort u} : motive Box.box → (t : Box x) → motive t`; `Tag` emits `inductive Tag
(A : Type) (x : ℤ) where | tag : Tag A x`, and the mixed `Vec2` keeps the index on the arrow:
`inductive Vec2 (A : Type) (x : ℤ) : Nat → Type where | vnil : Vec2 A x Nat.zero | vcons : {k :
Nat} → A → Vec2 A x k → Vec2 A x (Nat.succ k)`. The derived laws are parametric in the value
binders (`theorem Box_cases {x : ℤ} (u : Box x) : u = Box.box`, `theorem Box_principle {x : ℤ} {P :
Box x → Prop} (h_box : P (Box.box)) : ∀ u, P u`, and likewise `Tag`/`Vec2`, with the index fibre
laws for `Vec2` keeping the value parameter fixed); a definition over `Box(x)` matches its single
`box` arm and a definition over `Vec2(A, x, n)` recurses on the constrained tail. A value parameter
may be written at any first-order sort — `Rat`, `Real`, `Complex`, `Any`, a declared carrier (the
declaration's own or another), `Set T`, `Seq T`, `T * U`, or a declared `data` sort applied to
sort arguments (the family's own or concrete ones) — and is fixed per sort instance with no
constructor constraint, apartness or index refinement; the emitted `inductive Box (x : ℚ)`, `BoxSet`,
`BoxSeq`, `BoxProd`, `Tag` and `BoxPair` build under the pin.

`tests/data/value_parameter.ledger` states `Box` with `Box_read`, `Box_read_box` and `Box_ind`, `Tag`
with `Tag_read`, `Tag_read_tag` and `Tag_ind`, and `Vec2` with `Vec2_vcons_inj`, `Vec2_apart`,
`Code`, `Code_vcons` and the fibre lemma `Vec2_code` (`15 checked, 0 refused`), pinned in
`crates/cli/tests/data.rs` and with emission and a Lean build in `crates/certify/tests/data.rs`.
`tests/data/value_parameter_sorts.ledger` checks a value parameter at `Rat`, `Set Int`, `Seq Int`,
`Int * Rat`, a second carrier `B`, and declared sort arguments (`30 checked, 0 refused`). The
remaining pinned value-parameter refusals are `data_value_parameter_sort` and
`data_value_parameter_index_undetermined` (beside the unchanged `data_index_undetermined` and
`data_multi_index_undetermined`).

#### A value parameter or index at a carrier sort

A declaration's own sort parameter `A`, or any declared carrier sort `B` (`carrier B`), is an opaque
value sort for a leading value parameter (`data Tagged(A, x : A) = tagged`, `data Tag(A, x : B) =
tag`) and for an index (`data Eq(A, x : A, y : A) = refl at x = y`, `data Bad(A, n : B) = c at n =
k`), as well as a constructor-introduced index variable (`data Fresh(A, n : A) = fresh at n = k`,
`data EqB(A, x : B, y : B) = refl at x = k, y = k`). The carrier has no constructors, apartness or
numeral reading; a carrier index refines by equality between its terms, the materialized diagonal
constructor carries the common index as its index field, and `data_induction` binds a fresh carrier
variable over the carrier. The emitted Lean is `inductive Tagged (A : Type) (x : A)`, `inductive Eq
(A : Type) : A → A → Type` with `| refl : (x : A) → Eq A x x`, `inductive Fresh (A : Type) : A →
Type` with `| fresh : {k : A} → Fresh A k`, and for the declared `B`, `inductive Bad (A : Type) : B
→ Type` with `| c : {k : B} → Bad A k` and `inductive EqB (A : Type) : B → B → Type` with `|
refl : {k : B} → EqB A k k`; a constructor use with an open carrier index reads the carrier
variable bound by the enclosing lemma parameter or formula binder, so the fresh carrier argument is
implicit in Lean. A value parameter is accepted at any carrier, while an index at a literal compound
sort (`Seq Int`, `Set Int`) stays refused; `tests/data/carrier_parameter.ledger` checks
`15 checked, 0 refused` and `tests/data/carrier_index.ledger` checks `13 checked, 0 refused`
(`Bad`, `EqB`, `TwoB`, their laws, `data_inj`, `data_disjoint`, match refinement and fibre
`data_induction` at `B`), pinned in `crates/cli/tests/data.rs` and built under the pin by
`crates/certify/tests/data.rs`.

#### A field's sort at an index expression (the telescope)

A constructor field whose sort is another indexed family applies that family at a **term at a
component's index sort** over the constructor's local variables — a local index variable the
recursive field's index tuple binds, a declaration value parameter, a constructor application at a
declared index sort, or integer arithmetic over them. `tests/data/telescope.ledger` declares `data
Nat = zero | succ(Nat)`, the `Nat`-indexed `Vec` and `data Tele(A, n : Nat) = tnil at n = Nat_zero |
tcons(x : Vec(A, k), Tele(A, k)) at n = Nat_succ(k)`: the field `x` has sort `Vec(A, k)` at the
recursive index variable `k` of `tcons`, and the recursive field descends `Tele(A, k)` under the
constraint `n = Nat_succ(k)`. The same form accepts a computed index expression over those local
variables: `Vec(A, Nat_succ(k))` at the declared-sort index, `VecI(A, k + 1)` at the `Int` index
and the composition `Vec(A, Nat_succ(Nat_succ(k)))`. The classification is structural
(`normalize_declaration` rewrites a field applied to a parameterised family's sort arguments and
term arguments into `SortName::Indexed`, the same node as the recursive field), and
`validate_dependent_fields` sorts each term component at the target family's component sort. An
unbound variable is refused (`tests/refusals/data_telescope_unbound.ledger`: `c's field writes x :
Vec(A, j) and j is neither a local index variable of the constructor nor a declaration parameter,
so Vec's term component 0 is out of scope`; `data_telescope_computed_unbound.ledger` pins the same
message inside `Vec(A, Nat_succ(j))`), a term of another sort is refused
(`tests/refusals/data_telescope_sort.ledger`: `c's field writes x : VecI(A, k) and its term k has
sort Nat, and VecI's term component 0 is Int`; `data_telescope_computed_sort.ledger` pins the same
for `Nat_succ(k) + 1`), and a term that is no term at the index sort is refused
(`tests/refusals/data_telescope_computed.ledger`: `c's field writes x : Vec(A, Nat_succ(k, k)) and
its term `Nat_succ(k, k)` is no term at Nat, Vec's term component 0`).

The dependent field instantiates at its computed index in each clause: a constructor application
binds the local index variables from its recursive fields before matching dependent fields, so
`Tele_tcons(v, Tele_tnil)` fixes `k = Nat_zero` from the tail and expects `v : Vec(A,
Nat_succ(Nat_zero))`, `data_inj`/`data_disjoint` read the field at its computed sort, fibre
`data_induction` quantifies `x` over `Vec(A, Nat_succ(k))` / `VecI(A, k + 1)` / `Vec(A,
Nat_succ(Nat_succ(k)))`, and a definition over the telescope recursing on its tail checks.
`tests/data/telescope.ledger` states `Tele` with `Tele_tcons_inj`, `Tele_apart`, `Count`,
`Count_tcons`, the fibre lemma `Tele_count` and the concrete `Tele_one` (`9 checked, 0 refused`),
pinned in `crates/cli/tests/data.rs` and with emission and a Lean build in
`crates/certify/tests/data.rs`. `tests/data/telescope_computed.ledger` states the computed forms:
`Tele` (`Vec(A, Nat_succ(k))`), `TeleI` over `VecI(A, k + 1)`, and `Tele2` over the composition,
each with injectivity, apartness, a structural `Count`, its fibre induction and the concrete
`Tele_one` / `TeleI_one` (`22 checked, 0 refused`), pinned in `crates/cli/tests/data.rs` and with emission and a
Lean build in `crates/certify/tests/data.rs`. Lean emission writes
`inductive Tele (A : Type) : Nat → Type where | tnil : Tele A Nat.zero | tcons : {k : Nat} → (x : Vec
A (Nat.succ k)) → Tele A k → Tele A (Nat.succ k)`, and at the `Int` index `inductive TeleI (A :
Type) : ℤ → Type where | tinil : TeleI A 0 | ticons : {k : ℤ} → (x : VecI A (k + 1)) → TeleI A k →
TeleI A (k + 1)`, with `t2cons : {k : Nat} → (x : Vec A (Nat.succ (Nat.succ k))) → Tele2 A k → Tele2
A (Nat.succ (Nat.succ k))` for the composition; `Tele_principle` carries
`h_tcons : ∀ {k : Nat} (x0 : Vec A (Nat.succ k)) (x1 : Tele A k), P k x1 → P (Nat.succ k) (Tele.tcons
x0 x1 : Tele A (Nat.succ k))`, discharged by `Tele.rec h_tnil (fun {k} x0 x1 ih1 => h_tcons x0 x1
ih1) u`, and `Tele_cases`/`Tele_tcons_injective`/`Tele_tnil_tcons_apart` quantify the dependent
field at the computed index argument. A field at a value parameter (`data Wrap(A, x : Int) = wrap(v :
VecI(A, x))`) uses the same path.

#### An indexed family's recursive field under a container

A recursive field of an indexed family may sit under a `Seq` step at a local index variable: `data
Tree(A, n : Nat) = leaf at n = Nat_zero | node(Seq(Tree(A, k)), A) at n = Nat_succ(k)`. The
field's occurrence is the declared family at `k` inside the `Seq` node; the occurrence's index term
is what the recursive field binds, so `bound` carries `k` and the constructor's constraint
determines the result index by the same check a direct recursive field gets. The container field is
recognised structurally from the field sort (`Field::recursive_index_terms` walks the same declared
`Seq`/container steps `Field::recursion_with` does), with no name keyed on. The index
may also be a **computed index expression over local index variables and declaration parameters**,
sorted like a dependent field's computed index (`Nat_succ(k)` at a declared-sort index, `k + 1` at
`Int`, and compositions such as `Nat_succ(Nat_succ(k))`): `validate_dependent_fields` seeds the
constructor's local index variables from its constraints, named fields and value parameters, and the
container field binds every variable its index expression mentions. A container field at an index
the constraint does not bind refuses with the existing index messages:
`tests/refusals/data_container_index_undetermined.ledger` (whose constraint introduces the fresh
`j` instead of the field's `k`) pins `node's recursive field is at index k, and its constraint `n =
Nat_succ(j)` puts the result index outside that field's index`, and
`tests/refusals/data_container_index_outside.ledger` pins `node's recursive field is at index k,
and its constraint `n = Nat_zero` puts the result index outside that field's index`. A container
field whose element family is at the wrong index sort refuses in the dependent-field check:
`tests/refusals/data_container_index_sort.ledger` pins `node's field writes Seq Tree(A, m) and its
term m has sort Int, and Tree's term component 0 is Nat`, and the computed forms pin the same
dependent-field refusals: `data_container_computed_unbound.ledger` (`node's field writes Seq
Tree(A, Nat_succ(j)) and j is neither a local index variable of the constructor nor a declaration
parameter, so Tree's term component 0 is out of scope`), `data_container_computed_sort.ledger`
(`nodeI's field writes Seq TreeI(A, Nat_succ(Nat_zero)) and its term Nat_succ(Nat_zero) has sort
Nat, and TreeI's term component 0 is Int`), and `data_container_computed_not_term.ledger` (`node's
field writes Seq Tree(A, Nat_succ(k, k)) and its term `Nat_succ(k, k)` is no term at Nat, Tree's
term component 0`). All six are pinned beside their exact messages in
`crates/cli/tests/refusals.rs`.

The kernel binds the container field's occurrence index against the actual element sort on
constructor application (`env::bind_container_field`), descending the `Seq` steps to the indexed
occurrence, so `Tree_node(c, a)` infers its result index from `c` at `Seq(Tree(A, k))` as a direct
recursive field does. `kernel::datatype::bind_index_pattern` matches a compound index pattern
structurally against the actual index (`Nat_succ(k)` against `Nat_succ(t)` binds `k = t`; arithmetic
matches `Add`/`Sub`/`Mul` structurally) before falling back to normalized equality, so a computed
container index binds its variable too. Fibre `data_induction` combines the nested container step
with the fibre motive: the given for `node` binds `k` over `Nat`, the container field over
`Seq(Tree(A, k))` or `Seq(Tree(A, Nat_succ(k)))`, then assumes every entry satisfies the motive at
the field's index, `filter(c, x, P(x, k)) = c` or `filter(c, x, P(x, Nat_succ(k))) = c`, and
concludes `P(n, node(c, a))` at `Nat_succ(k)`; `match` refinement and `absurd` are unchanged. A
structural definition folds the container field with the same `fold` term: `def Count(t : Tree(A,
n)) : Int = match t with | leaf => 0 | node(children, a) => 1 + fold(children, 0, x, acc, Count(x)
+ acc)` checks, its recursive call descends a fold entry, and `tests/data/indexed_container.ledger`
states `Nat`, `Tree`, `Tree_node_inj`, `Tree_apart`, `Count`, `Count_node`, `Zero` and the fibre
lemma `Tree_zero` (`8 checked, 0 refused`), pinned in `crates/cli/tests/data.rs` and with emission
and a Lean build in `crates/certify/tests/data.rs`. `tests/data/container_computed.ledger` states the
computed-index forms: `Tree` at `Seq(Tree(A, Nat_succ(k)))`, `TreeI` at `Seq(TreeI(A, k + 1))` and
the composition `Tree2` at `Seq(Tree2(A, Nat_succ(Nat_succ(k))))`, with their injectivity,
apartness, `Count`/`CountI`/`Count2` folding definitions, equations, fibre lemmas
`Tree_zero`/`TreeI_zeroI`/`Tree2_zero2` and concrete `Tree_one` (`23 checked, 0 refused`), pinned in
`crates/cli/tests/data.rs` and with emission and a Lean build in `crates/certify/tests/data.rs`.

Lean 4.35 refuses a nested indexed inductive whose nested parameter contains the constructor's local
index variable: `List (Tree A k)` fails with `invalid nested inductive datatype 'List', nested
inductive datatypes parameters cannot contain local variables`. The emitter therefore writes the
container as its own indexed inductive in one `mutual` block with the family, `inductive Tree (A :
Type) : Nat → Type` beside `inductive Tree_Seq (A : Type) : Nat → Type` (`nil` and `cons` at any
index `k`), and emits `Tree_Seq_filter` and `Tree_Seq_fold` over it. Surface `Seq(Tree(A, k))` and
the computed `Seq(Tree(A, Nat_succ(k)))` / `Seq(TreeI(A, k + 1))` sorts, `nil`/`cons`, `filter` and
`fold` translate to that container, so a computed container field is emitted as `Tree_Seq A
(Nat.succ k)`, `TreeI_Seq A (k + 1)` or `Tree2_Seq A (Nat.succ (Nat.succ k))`. The mutual indexed
`Tree.rec` has `motive_1 := P` and `motive_2 := fun k v => Tree_Seq_filter (fun e => P k e) v = v`;
`Tree_principle` states the container induction premise in `h_node` at the computed index
(`Tree_Seq_filter (fun e0 => P (Nat.succ k) e0) x0 = x0`) and discharges `Tree.rec` at that
auxiliary motive. The recursive `Count` folds through a local `let rec` over `Tree_Seq` in the
definition (so Lean's termination checker accepts the entry call) and through `Tree_Seq_fold` in
statements. An indexed occurrence under any declared foldable container (one- or multi-parameter, `Bag(TreeBag(A, k))`, `Two(TreeTwo(A, k), A)`), under nested `Seq` steps at any depth (`Seq(Seq(TreeSeqSeq(A, k)))` emits `TreeSeqSeq_Seq` and `TreeSeqSeq_Seq_Seq` with two filter and fold pairs) and under a mutual peer container (`Bag(OddBag(A, k))`) emits a typed auxiliary indexed helper family mirroring the container's own constructors (`TreeBag_Seq` has `bempty`/`badd`), fold and filter definitions. Structural `fold`s, nested container patterns (`node(two(ts, a))`) and mutual definitions translate through that helper namespace, so `tests/data/indexed_container_general.ledger` checks `18 checked, 0 refused` (including `TreeBag_self`, `TreeSeqSeq_self`, `CountBag`/`CountBag_node`, `CountEvenBag`/`CountOddBag`, `CountEvenBag_esucc`, and `CountTwo` over `Two(TreeTwo(A, k), A)`, plus `ZeroBag`/`TreeBag_zero` for declared-container `data_induction`) and builds under the pin.

A description `the(v, R(…))` at a fibre sorts at the fibre's indexed sort (`the(v, v = Vec_vnil, Vec_vnil)` at
`Vec(A, 0)`) and emits the explicit fallback `Vec_vnil` at that fibre's index. `fold` over an indexed family whose
step does not need a varying index checks: the emitted helper (`Vec_fold`) takes the index as an
implicit parameter `{n : ℤ}` and recurses on the constrained tail, and its step binds only the payload
and accumulator, so no fibre index enters the step. `tests/data/indexed_fibre.ledger` states the
fibre induction `Vec_length`, the refined `match` `Reindex`, the indexed fold `SumCount`, and the
fibre description `Desc_at_fibre` (`8 checked, 0 refused`), pinned in `crates/cli/tests/data.rs` and
`crates/certify/tests/data.rs` with its Lean build; `tests/refusals/data_fibre_step.ledger` and
`match_index_refinement.ledger` pin the two fibre refusals above.

A field may also carry the declared sort under a sequence step, `Seq(X(p…))`, under any depth of
them, and under a declared container: a declared `data` sort with any number of parameters applied
to the occurrence at any nonempty set of parameter positions, with every other position carrying a
first-order sort — a declaration parameter, a built-in sort, or another declared sort applied to its
arguments. `tests/data/nested_rose.ledger` is `data Rose(A) =
leaf(A) | rose(A, Seq(Rose(A)))` beside `data Deep(A) = deep(A, Seq (Seq (Deep(A))))`;
`tests/data/nested_bag.ledger` is `data Bag(A) = empty | add(A, Bag(A))` beside `data Nest(A) =
nest(A, Bag(Nest(A)))` and the finite `data Wrap(A) = wrap(A)` beside `data Stick(A) = stick(A,
Wrap(Stick(A)))`; `tests/data/nested_multi_container.ledger` is `data Two(A, B) = two(A, B)` beside
`data Tree(A) = leaf | node(Two(Tree(A), A))`, with `Tree_node_inj`, `Tree_leaf_apart`, the
`Tree_leaf_or_node` induction, the structural `Count` over the nested pattern `node(two(ts, a))` and
its `Count_leaf`/`Count_node` equations; `tests/data/container_multi_occurrence.ledger` is `data
Two(A, B) = two(A, B)` with `data List2(A) = nil | cons(A, List2(A))`, `data Tree(A) = leaf |
node(Two(Tree(A), Tree(A)))` beside `data Tree2(A) = leaf | node(Two(Tree2(A), List2(A)))`, with the
laws, induction at both recursive positions and no assumption at the fixed `List2(A)` field, and
structural definitions through nested patterns on both positions. `tests/data/noncontainer_nested.ledger` checks `5 checked, 0 refused` for `Pair(A, B)` and `Box(A)` carrying `Bad(A)`, `BadBox(A)` and `SeqBad(A)` at nested parameter positions, emitting each declared application and a typed least-set `Bad_principle` that builds under the pin; `tests/refusals/data_field_non_container.ledger` pins the malformed wrong-arity `Pair(Bad(A))` separately. The occurrence is the declaration's
own sort at its own parameters, at any nonempty set of a container's parameter positions, so a
field's sort is a family over sorts and `ast::SortName::Applied` is that node; `Recursion` carries a
tree of container steps and positions, and a fixed parameter position is any first-order sort. The
container is recognised structurally — a `Seq` step, or an application whose head is a declared
`data` sort at its declared arity — with no name keyed on; a declared container with no recursive
clause is the same closure with no recursive field, not a special case. What stays refused is
everything else: `data Bad(A) = bad(Set(Bad(A)))` (a set of bad's is no container the elimination
descends into), a container applied at the wrong arity (`Pair(Bad(A))` for a two-parameter `Pair`),
a container with no parameter position carrying the declared sort (`Two(A, Int)`), and a fixed
parameter that is unknown or malformed (`Two(Tree(A), Flag)` with no `Flag` declared, or a fixed
sort at the wrong arity), each with its pinned message. A nested occurrence at other parameters is
refused with the indexed family's message.

`data_induction`'s given for such a field assumes the container's own induction: every entry of the
field satisfies the motive. A sequence's entries are no set this logic has a membership for — `x in f1`
reads a set, and a sequence is no set — so its hypothesis is the filtered container being the
container: `filter(f1, x, P(x)) = f1`. At two steps the binder is
the inner level's statement, `filter(f1, u, filter(u, x, P(x)) = u) = f1`, and the same reading nests
to any depth. A declared container's entries are read by the container's own `data_induction`: the
hypothesis is the least set its constructors generate under the motive,
`all S in power_set(C): (closed_C(P, S) => f in S)`, where `closed_C` accepts a constructor whose
fields at the container's recursive parameter positions each satisfy `P`, whose fixed fields carry
no recursive assumption, and whose recursive container fields lie in `S`; the container is
instantiated at the field's other parameter arguments, so `Two(Tree(A), A)` closes over `Tree` and
`A`. It is first-order because `Set` is an object sort; no
function, relation or recursive predicate is quantified over.

The emitted Lean is Lean's own nested `inductive Rose (A : Type)` with `| rose : A → _root_.List (Rose
A) → Rose A`, and `Rose_cases`' clauses are parenthesised so a clause of fields is one disjunct and not
a quantifier over the rest of the split. Lean's recursor for a nested inductive takes one auxiliary
motive per container level, so `Rose_principle` is that recursor at `motive_1 := P` and each auxiliary
motive "every entry satisfies `P`" — the same filtered-container formula — with the container's two
list givens proved from the constructor cases; `Deep_principle` at two steps takes two auxiliary
motives. At a declared container the auxiliary motive is the same least-set formula and the minor
premise for each of its constructors is proved from that constructor's own induction step
(`emit/mod.rs::container_given`, which reads the container's recursive parameter positions);
`Nest_principle` and `Stick_principle` are `Nest.rec` and `Stick.rec` at that motive,
`Tree_principle` is `Tree.rec` with `motive_2` over `Two (Tree A) A`, and the release gate builds
them. `X_principle` is `X.rec`, and the certify tests build the `Seq`, one-parameter and
multi-parameter declared-container fixtures under the pin.

Two or more `data` declarations whose fields cite one another are one **mutual block**. The surface
needs no new keyword: the kernel reads the strongly connected components of the field-reference graph
among the file's `data` declarations, so `data Even = zero | succ(Odd)` followed by `data Odd = one |
succ(Even)` is one block while a one-way forward field reference (`data A = a0 | a1(C)` above `data C
= c0`) stays refused with the forward-field message. `tests/data/mutual_even_odd.ledger` is the
fixture: both sorts check with their constructor terms, `data_inj` and `data_disjoint` per sort, and
`data_induction` per sort (a field of the other sort is bound without a premise, since the sort's own
motive is all the principle states). Members of one mutual data block share their sort-parameter list: a block whose members differ in sort parameters is refused with `<first> and <second> state different sort parameter lists, and a mutual data block states one sort parameter list` (`tests/refusals/mutual_data_sort_parameters.ledger`). When member value-parameter lists differ (`data Even(C, n : Int) = evenz(C) | evens(Odd(C))` and `data Odd(C) = oddz | odds(Even(C, 0))`), the common sort parameters stay the block's Lean parameters and each member's value parameters are lifted to leading Lean indices (with an implicit equality constraint on every constructor), so the members share one Lean parameter list and emit as indexed and non-indexed members of one `mutual inductive` block; `tests/data/mutual_data_parameters.ledger` checks `10 checked, 0 refused` with structural definitions and `data_induction` for both sorts, while uniform blocks (`tests/data/mutual_indexed.ledger`, `tests/data/mutual_indexed_container.ledger`) keep their emission unchanged. The emitter writes one Lean `mutual inductive Even … inductive
Odd … end`, each sort's injectivity, apartness and cases laws, each sort's `X_principle` at its own
motive with the other block sorts' motives constant at `True`, and the **joint principle**
`Even_Odd_principle {P0 : Even → Prop} {P1 : Odd → Prop} … : (∀ u, P0 u) ∧ (∀ u, P1 u)`, whose two
conjuncts are `Even.rec` and `Odd.rec` at both motives. Lean's kernel checks the mutual recursor and
the joint theorem; the certify test builds the module under the pin.

A mutual block of **indexed** families is the same strongly connected component of the
field-reference graph: `data Nat = zero | succ(Nat)`, `data Even(A, n : Nat) = ezero at n =
Nat_zero | esucc(Odd(A, k)) at n = Nat_succ(k)` and `data Odd(A, n : Nat) = osucc(Even(A, k)) at n =
Nat_succ(k)` are one block. A peer indexed field at a local index variable binds that variable as a
self recursive field does (`Data::peer_indexed_field` and `Data::mutual_siblings` in
`crates/ast/src/decl.rs`), so each constructor's constraint determines its own result index; a peer
field writes an index the constraint leaves unresolved, or a mutual block mixes an indexed and an
unindexed family at an index without a constraint, and is refused with the existing index messages
(`tests/refusals/data_mutual_index_unresolved.ledger` pins the first;
`data_mutual_index_mixed.ledger` pins `osucc's field writes Even(A, k) and k is neither a local index
variable of the constructor nor a declaration parameter, so Even's term component 0 is out of
scope`). The laws
are per sort at the constrained constructors, `data_induction` is the per-sort fibre principle over
the peer field's index variable, and `def CountEven`/`CountOdd` recurse through the peer field.
Lean 4.35 accepts the direct mutual indexed block — `mutual inductive Even (A : Type) : Nat → Type`
with `| ezero : Even A Nat.zero` and `| esucc : {k : Nat} → Odd A k → Even A (Nat.succ k)`, beside
`inductive Odd (A : Type) : Nat → Type` with `| osucc : {k : Nat} → Even A k → Odd A (Nat.succ k)` —
so no combined tagged sort is needed. The emitter writes each sort's indexed injectivity, apartness
and cases laws, each sort's indexed `X_principle` at its own motive with the other block sort's
motive constant over its index tuple (`fun («idx0» : Nat) (_ : Odd A «idx0») => True`), and the **joint
principle** `Even_Odd_principle {P0 : («idx0» : Nat) → Even A «idx0» → Prop} {P1 : («idx0» : Nat) →
Odd A «idx0» → Prop} … : (∀ («idx0» : Nat) (u : Even A «idx0»), P0 «idx0» u) ∧ (∀ («idx0» : Nat)
(u : Odd A «idx0»), P1 «idx0» u)` whose two conjuncts are `Even.rec` and `Odd.rec` at both
indexed motives. `tests/data/mutual_indexed.ledger` checks `13 checked, 0 refused`; checking is
pinned by `crates/cli/tests/data.rs::a_mutual_indexed_block_checks_with_its_laws_and_mutual_definition`
and emission and the Lean build by
`crates/certify/tests/data.rs::a_mutual_indexed_block_emits_its_indexed_inductives_laws_and_joint_principle`
and `the_mutual_indexed_families_build_in_lean`.

A mutual indexed block's constructor may carry the sibling sort under a **container** at a local
index variable: `data Even(A, n : Nat) = ezero at n = Nat_zero | esucc(Seq(Odd(A, k))) at n =
Nat_succ(k)` beside `data Odd(A, n : Nat) = osucc(Seq(Even(A, k))) at n = Nat_succ(k)`. The
container-wrapped peer field binds `k` through the same structural container walk a self container
field uses (`Field::container_occurrence` and `Data::peer_indexed_field` in `crates/ast/src/decl.rs`),
so each constructor's constraint determines its own result index, and `Data::validate_dependent_fields`
sorts the field's index term at the peer's index sort. A peer occurrence under one `Seq` step is
recognised without a name keyed on; `Data::peer_indexed_field` reads the sibling from the mutual
strongly connected component and `Field::container_occurrence` reads the containers. The kernel binds
the peer container occurrence against the actual element sort on constructor application
(`env::bind_container_field`), and a structural definition descending a peer container's fold entry
is accepted by the same `collect_fold_entries` walk a self container field uses. `match` refinement
and `absurd` are unchanged (`Even_at_zero` on `Even(A, Nat_zero)` states the `esucc` arm absurd). The
refusals pinned are a container-wrapped peer field at an index the constraint leaves unresolved
(`tests/refusals/data_mutual_container_unresolved.ledger`: `esucc's recursive field is at index k,
and its constraint `n = Nat_zero` puts the result index outside that field's index`) and a
container-wrapped peer at the wrong index sort (`tests/refusals/data_mutual_container_sort.ledger`:
`esucc's field writes Seq Odd(A, m) and its term m has sort Int, and Odd's term component 0 is Nat`).

Lean 4.35 rejects a direct `List (Odd A k)` inside the nested indexed mutual block for the same reason
it rejects `List (Tree A k)`, so the emitter writes one auxiliary indexed inductive per block sort
inside the same `mutual` block — `inductive Even_Seq (A : Type) : Nat → Type` with `nil : {«c0» :
Nat} → Even_Seq A «c0»` and `cons : {«c0» : Nat} → Even A «c0» → Even_Seq A «c0» → Even_Seq A
«c0»`, and the same `Odd_Seq` — with their `_fold` and `_filter` definitions. `Even.esucc`'s field is
`Odd_Seq A k` and `Odd.osucc`'s is `Even_Seq A k`; the recursors carry four motives, the two sort
motives and the two filter-equality motives (`motive_3 := fun idx v => Even_Seq_filter (fun e => P0
idx e) v = v`, `motive_4` over `Odd_Seq` with `P1`), the per-sort `Even_principle`/`Odd_principle`
hold the other sort's and helper motives at `True`, and the joint `Even_Odd_principle` carries the
container hypotheses `(Odd_Seq_filter (fun e0 => P1 k e0) x0 = x0) → P0 (Nat.succ k) (Even.esucc x0 :
Even A (Nat.succ k))` at `esucc` and `(Even_Seq_filter (fun e0 => P0 k e0) x0 = x0) → P1
(Nat.succ k) (Odd.osucc x0 : Odd A (Nat.succ k))` at `osucc`. The mutual definitions
`CountEven`/`CountOdd` fold the peer containers through the helper `fold`; `tests/data/mutual_indexed_container.ledger`
checks `16 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_mutual_indexed_container_block_checks_with_its_laws_and_mutual_folding`
and with emission and the Lean build by
`crates/certify/tests/data.rs::a_mutual_indexed_container_block_emits_its_helpers_laws_and_joint_principle`
and `the_mutual_indexed_container_families_build_in_lean`. A declared container over the peer occurrence emits its typed auxiliary indexed helper as well (`tests/data/indexed_container_general.ledger`).

A definition over the sort reads it at the fields the declaration types: `def Crown(r : Rose(A)) : A`
is the payload of either clause. A definition over the container of the declared sort matches the
container and steps on its tail — `def Count(xs : Seq Rose) : Int` — which is the descent a nested
field hands a definition. A definition over the sort that folds the container writes the M2 fold term
(`fold(s, e, x, acc, body)`, `tests/data/nested_size.ledger`); `docs/plan/expressiveness-next5.md`
§`M2 measured` states the measurement.

A `let` term `let P = t in u` is a local abbreviation in any term or formula position: a
definition body, an arm's body, a lemma statement's formula, a proof step, nested inside a `let`
body, or a formula's body. The pattern `P` is a name, `_`, a product pattern `pair(a, b)`, or a
constructor pattern of a sort with one constructor whose field patterns are irrefutable, nested to
any depth. The bound term `t` is checked once in the enclosing scope, each binder of `P` holds at
its field's sort over `u` alone, and a binder shadowing a parameter or an enclosing binder is
refused with the binder-shadow message (`x is in scope, and cannot also be bound`); a binder read
outside `u` is `x is not in scope`, an ill-sorted `t` is refused at its own name even when `u`
never reads it, and a refutable pattern is refused naming another constructor
(`let pattern zero on Nat is refutable: another value takes succ`). Normalization writes each
binder for the term reading its field out of `t` capture-avoidingly — a top-level name for `t`
itself and a `match` projection for a constructor field — so a statement with `let pair(a, b) =
pair(1, 2) in a + b = 3` is `1 + 2 = 3`, and the emitted Lean is the substituted form
with no Lean `let` or `fun` introduced. `tests/data/let_term.ledger` checks `10 checked, 0 refused`
(a definition arm, a nested definition body, a lemma statement, a proof step, a nested formula
`let`, a formula body and a statement with the substituted form), and
`tests/data/let_pattern.ledger` checks `21 checked, 0 refused` (a product pattern, a
one-constructor declared sort, a nested constructor pattern with a nullary constructor, a name and
a wildcard, in definitions and formulas, with constructor-headed statements reducing), pinned in
`crates/cli/tests/data.rs` and `crates/certify/tests/data.rs` with its Lean build; `let_escape`
(`y is not in scope`), `let_shadow` (`x is in scope, and cannot also be bound`),
`let_bound_ill_sorted` (`z is not in scope`), `let_pattern_refutable`
(`let pattern zero on Nat is refutable: another value takes succ`) and `let_pattern_ill_sorted`
(`mkp carries 2 field(s), and this pattern writes 3`) are pinned in `crates/cli/tests/refusals.rs`.

A `match` term eliminates a declared sort (or `Seq T`) in any term position: a definition's arm
body, a lemma statement, a comprehension's body or a `fold`'s body. `tests/data/match_term.ledger`
states a nested match in a definition arm, a match in a lemma statement, and a recursion through a
nested match on a recursive field; `crates/cli/tests/data.rs` pins its `6 checked, 0 refused`, and
`crates/certify/tests/data.rs` pins the emission and builds the module under the Lean pin. The
scrutinee's sort is read structurally (`Env::match_clauses`): a declared `data` sort's constructors,
or the built-in sequence's `nil`/`cons`; an `Int` or any other sort is refused. The kernel refuses an
incomplete arm set (`match on Flag writes 1 arm(s), and the declaration has 2 clause(s)`), a duplicate
arm (`on is written twice, and one constructor of Flag is one arm`), an arm at another sort (`match
arms have one sort, and the arms are Int and Flag`), and a non-declared scrutinee (`match reads Int,
and Int is no declared sort`), pinned in `crates/cli/tests/refusals.rs` (`match_incomplete_arms`,
`match_duplicate_arm`, `match_arm_wrong_sort`, `match_over_int`); the kernel also refuses a wrong
field count and a duplicate binder, and on an indexed scrutinee an arm that does not refine the
constructor's index constraint (`match_index_refinement.ledger`). A nested match is parenthesised,
since `|` separates both arms and set union. Emission is Lean's own `match`, one constructor pattern
per arm with the constructor's field binders; reduction is the kernel's arm equation, and the
structural check admits a recursive call on a recursive-field binder a nested match introduces, as it
does for a `fold`'s entry. An arm's body `absurd` is accepted when the arm's index constraint
contradicts the scrutinee's index by the index sort's apartness — different constructors, or
injectivity down a shared constructor — or when a constructor-headed scrutinee's head differs from
the arm's pattern constructor, and refused otherwise.

| rule | premises | conclusion |
| --- | --- | --- |
| `data_inj` | `c(t…) = c(u…)`, two applications of one constructor of a declared sort | `t₀ = u₀ && … && tₙ = uₙ` |
| `data_disjoint` | `c(t…) = d(u…)`, two constructors of one declared sort | `false` |
| `data_induction` | one given per constructor, in the declaration's order: `P(c₀)`, and for `c₁(…)` a binder per field in field order, `P` at each recursive field assumed in field order, a nested field's container assumed to be all of what the motive accepts (`Seq`'s filtered equality, a declared container's least closed set), then `P(c₁(f…))`; for an indexed family the constructor's local index variables are bound over the index sort (`Int` or the declared sort) first, the conclusion's motive is written at the constructor's constraint, and each recursive assumption at the field's index; in a mutual block a peer field is bound at its index, and a peer container field binds its index variable (`Seq(Odd(A, k))`) while its container hypothesis belongs to the joint principle, since the per-sort motive ranges over the target sort | `all u in X: P(u)` (at the variable fibre index for an indexed family) |
| `relation_induction` | one given per clause, in the declaration's order: the clause's premises in the order written, each recursive premise replaced by the motive at that premise's tuple, then the motive at the clause's own tuple; for a mutual block, one motive conjunct per relation and one given per clause across the block | `all a in A: … all b in B: Relation(…, a, …, b) => P(a, …, b)`, and for a mutual block the conjunction of such implications; the motive is stated at each relation's own tuple |
| `well_founded_induction` | one given: the induction step `all x in S: (all y in S: R(y, x) => P(y)) => P(x)`; `R` names a declared relation of two columns at one sort and `W` a proved closed lemma stating `R`'s minimal-element form | `all x in S: P(x)`, over `R`'s carrier `S` |
| `quotient_lift` | `all a in X: all b in X: R(a, b) => F(a) = F(b)` | `the(y, some x in X: q(a) = q(x) && y = F(x), a) = F(a)` |

A constructor is its fields, so two applications of one constructor are one term exactly where every
field is, and two constructors construct different terms. That is `X_inj` and `X_disjoint` without a
proof: the rules read the declaration, not a coding of it.

What these rules read is the citation as the line wrote it. A constructor term is the declaration's,
so `Tree_node(a, x, b)` elaborates to a term of `Tree` and stays a constructor application: the
elaboration reads the declaration's field sorts and does not unfold the term, and `block::Frame`
keeps each stated line beside its elaborated form so a rule that decides a sort reads the written
one. A local definition cannot shadow a constructor term, since a declaration's own name and its
constructors are names no binder and no `def` may claim.

`data_induction`'s conclusion is `all u in X: P(u)`, and the sort `X` is the binder set's own name:
the premise's binders are the fields' set constants, so a recursive field ranges over `X`, a field of
another declared sort over that sort's name, and a field of a parameter's sort over the set the
declaration binds that parameter to. The principle is instantiated at a statement, and a
statement's hole is supplied the way a citation names one: `P = u = u` names its hole, and
`P = n = Nat_zero || some m in Nat: n = Nat_succ(m)` leaves the one free variable to be read as the
hole. The field binders are the rule's, so a citation writes no name for them and no two citations
can fix one differently.

A field whose sort is a parameter of the declaration ranges over the set the declaration binds that
parameter to, so a family states its principle as a sort does: `data Tree(A) = leaf |
node(Tree(A), A, Tree(A))` states `all u in Tree(A): P(u)` from `P(Tree_leaf)` and the node's given
under `all f0 in Tree(A): all f1 in A: all f2 in Tree(A)`.

#### A quotient declaration

A `quotient Q(X = Base, R = Rel, q = map)` declaration names a first-order base sort expression
`Base` — `Int`, `Rat`, `Real`, `Complex`, `Any`, `Set T`, `Seq T`, `T * U`, a declared sort at its own
or concrete sort/value arguments, or a sort alias — a relation `Rel` of two columns at `Base`, and the
class map `map : Base -> Q`. A leading `Q(A, n : Sort, ...; X = Base, ...)` binds the base sort's
sort and value parameters: the quotient sort is then `Q(A, n)`, and every open parameter the base
mentions must be in that list or the declaration is refused (`Q's base Seq B writes B, and B is no
parameter of Q: a quotient base's open parameters are written before the semicolon`;
`Q's base BoxV(A, n) writes n: n is not in scope`; a wrong-sort value parameter is refused with its
written and declared sorts). The quotient sort itself is a declared first-order carrier in every
sort position, bare (`Q`) or applied (`Q(Int)`, `Q(A, n)`): it is a set constant in
`all d in Q(Int)`, `some c in Q(A, n)`, `c in Q(Int)` by `z_in`, comprehension binders, data fields
and value parameters, sort aliases, and symbol/predicate signatures, emitting
`(Set.univ : Set (Q ℤ))` or `(Set.univ : Set Q)` as Lean's universe of the quotient type. A wrong
quotient arity is refused with `IntMod is applied to 1 argument(s), and it takes 0`. The relation's two columns are
checked at the base sort as any relation's are, and a mismatch is refused naming the column and the
base. Its three obligations are written in the declaration as closed formulas — reflexivity, symmetry
and transitivity — and each must be discharged by a proved lemma whose statement is exactly that law;
an `axiom` or an import is refused as an assumption. The declaration introduces the quotient sort `Q`,
whose set constant is the domain of quantifiers and whose value parameters are part of the sort, the class map `map`, the representative
`Q_rep : Q -> Base`, and two generated law facts: `Q_q_eq(a, b)` stating
`(map(a) = map(b) => Rel(a, b)) && (Rel(a, b) => map(a) = map(b))`, and `Q_rep_eq(c)` stating
`map(Q_rep(c)) = c`. Nothing is assumed: the three laws are checked proof objects, and the emitted
Lean is Lean's own `Quot Rel_setoid.r`, with a `Setoid` instance whose `r` is `Rel` and whose three
`iseqv` fields are the obligation theorems; `map` is `Quot.mk Rel_setoid.r`, `Q_q_eq` uses
`Quot.sound` and `Quotient.exact`, `Q_rep` is `Quot.out`, and `Q_rep_eq` is `Quot.out_eq`. A base of
`Set T`, `Seq T`, a product, a declared sort at concrete arguments, a quotient sort (`Q(A, n)` as well as a bare quotient) or `Q(A)` keeps its Lean type parameter or parentheses, and a `Seq T` base omits the membership proof the emitter otherwise passes to a `all` binder's lemma. A quotient sort is also a declared index sort (`data Ind(a : Q(A, 3)) = ind at a = x`); `tests/data/quotient_base_index.ledger` covers a quotient over `Q(A, n)` with its laws, representative and lift beside the indexed family at `Q(A, 3)`, and `tests/data/quotient_bases.ledger` and `tests/data/quotient_valueparam_positions.ledger` keep their fixtures, pinned with their Lean builds; `tests/refusals/quotient_base_{column,malformed,parameter}.ledger` pin the three base refusals.

A representative's law is the strongest one a relation's three obligations state. `Q_rep_eq` says
`Q_rep(c)` lies in the class `c`, and `Q_q_eq` at `Q_rep(c)` turns it into
`Rel(Q_rep(c), a) <=> map(a) = c`: the class is exactly the elements related to its representative.
`map(Q_rep(c)) = a` is false in general, since a class holds more than one element and `Rel` says
only which ones are equal. The representative's emitted Lean is
`noncomputable def Q_rep (c : Q) : Base := Quot.out c` and
`theorem Q_rep_eq (c : Q) : Q_q (Q_rep c) = c := Quot.out_eq c`: `Quot.out` is Lean's chosen element
of a class, from `Quot.exists_rep` and `Classical.choice` — the choice every description in the tree
already emits as `Classical.choose` — so the representative adds no `axiom`, no primitive and no rule.
The one new rule,
`quotient_lift`, states the computation of a function on the quotient lifted from a term family `F(x)`
that respects `Rel`: the description `the(y, some x in Base: q(a) = q(x) && y = F(x), a)` is `F(a)`, and
its emitted proof builds the lifted function with `Quot.lift`. No function is quantified over and no
lambda is added to the surface; the rule is first-order and sound because Lean's `Quot.lift`
constructs the value.

#### A canonical form

A declaration may also name a canonical form: three optional lines after the three laws,

```
  canon: P
  canon_exists: all a in Base: some b in Base: P(b) && Rel(a, b) by P_exists
  canon_unique: all a in Base: all b in Base: P(a) && P(b) && Rel(a, b) => a = b by P_unique
```

where `P` is a definition of one variable at `Base` (a macro over a statement, not a `predicate`, so
nothing is assumed), and `P_exists` and `P_unique` are closed proved lemmas. The kernel reads the
predicate at one variable and unfolds it, checks `P_exists` and `P_unique` against the two canonical
laws built from it exactly as the three equivalence laws are checked, and refuses a predicate that is
no definition, a statement that is not the law, and a lemma that is not proved here. A declaration
without the lines keeps every name, statement and emitted line it had.

With the canonical form the declaration also generates two law facts: `Q_rep_canon(c)` stating
`P(Q_rep(c))`, and `Q_canon_rep(a)` stating `P(a) => Q_rep(map(a)) = a`. Its emitted Lean writes the
predicate as `def Q_canon (x : Base) : Prop := <P unfolded>`, proves
`Q_rep_class_canon (c : Q) : ∃ b, Q_canon b ∧ Q_q b = c` from the existence obligation at `Quot.out c`
and `Quot.sound`/`Quot.out_eq`, and defines
`noncomputable def Q_rep (c : Q) : Base := Classical.choose (Q_rep_class_canon c)`. Then
`Q_rep_eq` is the choice's second component, `Q_rep_canon` its first, with the base's value binder
on each, and `Q_canon_rep` is the
uniqueness obligation applied to `Q_rep_canon (Q_q a)`, `a`'s own canonical law, and
`Quotient.exact` of `Q_rep_eq (Q_q a)`. Lean checks all four: no `axiom` is declared, no `sorry` and
no `opaque` is written, and the canonical representative is built from the two obligations and Lean's
`Quot` alone. `std/int/modular.ledger`'s `Residue` is the first use: its `ModCanon(a)` is a
representative inside `Range(n)` for `0 < n`, inside `Range(0 - n)` for `n < 0`, and any
representative for `n = 0`, its two laws are `ModEq_canon_exists` and `ModEq_canon_unique`, and
`Residue_rep_of_range` reads the normal form off the two generated facts.

#### Why the principle is the sort's initiality

A `data X = c₀ | c₁(…)` writes that every element of `X` is a constructor applied to fields, and that
nothing else is one. That is the initial algebra of the signature the constructors write: the sort is
generated by its constructors, and no two constructor terms are equal unless the constructors agree
field for field. `data_induction` is that statement as an inference — a property that holds of `c₀`
and holds of `c₁` wherever it holds of each recursive field holds of every element — and
`data_inj` and `data_disjoint` are the two consequences of it that an equality reads. None of the
three is a lemma about a representation: there is no address, tag, level or cardinality in the
premises, so nothing has to be proved about a coding for the laws to hold.

The principle is first-order. `X_induction(P/1)` is a schema over a *formula*, exactly as
`Induction(P/1)` in `std/int/induction.ledger` and `data_induction` in the rule list are; a citation
supplies the formula, whose one hole is the variable the constructor's field occupies, and the kernel
instantiates it at each constructor with the ordered holes it already substitutes for a predicate
parameter. No parameter is a function, no quantifier ranges over a relation, and the fields are
quantified over sets the declaration names, so the object logic stays first-order.

The kernel trusts one item more than it did: **a declared inductive sort is its initial algebra**.
Everything else about a declared sort follows from that item by construction — injectivity and
disjointness are decided by the elaboration of two constructor terms, and the case split is the
principle at `P(u) = (u = c₀ || some f…: u = c₁(f…))`. The item it replaces is the same fact stated
the other way round: the withdrawn encoding writes a datatype as a code set over `Seq Int`, proves an
address arithmetic injective, disjoint, closed and ranked, and concludes that the coding models the
sort — about 270 proved declarations per shape, whose statement is the item above and whose trust is
the coding's. One schema and one trusted statement replace the 270 declarations, and the emitter
writes Lean's own `inductive`, so a second kernel constructs and checks the recursor: the same
two-checker discipline the arithmetic oracles already keep. The four laws the emitter writes for a
declaration, and the definition form that reads one, are the next subsection.

#### The definition form, and the four laws a declaration writes

A `data` line writes four laws and no proof: the emitter writes the sort at the head of its block as
`inductive X (A : Type)` — every field typed by the sort its clause names, a clause list being the one
position where the declaration's own name shadows every other name the word also has
(`kernel::datatype::shadowed`), so `Z` is `ℤ`, `Seq Int` a `List`, a set a `Set` and the declared sort
itself: `data Seq(A) = nil | cons(A, Seq(A))` writes `cons : A → Seq A → Seq A` and a principle whose
cons premise carries the hypothesis at that field — then that rule's Lean as one step per law:
`X_c_injective` from `X.c.injEq`, `X_c_d_apart` from `cases h`, `X_cases` from `cases u`, and
`X_principle`, whose statement is `X.rec`'s at the declaration's one given per clause. The four stand
in a `Datatype` namespace, so a declared `List` shadows Lean's own nowhere. Each is a law of the
`inductive`, and a step citing one emits against it: `data_inj` applies `X_<c>_injective` to its
premise, `data_disjoint` applies `X_<c>_<d>_apart` (through the equality's symmetry when the premise
writes the other order), and `data_induction` supplies `P` and applies `X_principle`. A constructor
term renders as the `inductive`'s own (`Datatype.Tree.node`), the sort's name as its type at one Lean
type variable per parameter, and a declaration's parameters as type variables, so a law over
`Tree(A)` emits over an arbitrary `α`. A sort another module declares stands at that module's
`Datatype` namespace (`data.list.Datatype.List`), since one file per module is what the emitted tree
imports, and a sort the file declares itself keeps the short form. `std/data/tree.ledger`,
`std/data/list.ledger`, `std/data/nat.ledger` and `std/data/seq.ledger` each read their case split
off their own principle — at `Tree(A)`, at `List(A)`, at `Nat` and at `Seq(A)` — and the `data_inj`
of the last reads `Seq_cons_nested`. `Seq` is the one sort whose name is also a keyword, so a sort
position reads it as the built-in family and a term position as the sequence set; the built-in `Seq`
keeps its unqualified spelling, and `std/data/seq.ledger` binds the declaration's parameter with
`carrier A`, so each `data_induction` step emits the prelude's `Ledger.seq_principle`.

The counts the binary prints for that reading: `ledger check std/main.ledger` is 1404 declarations
with 0 refused, `ledger report std/main.ledger` ends `tree: 1168 proved, 0 attributed`,
`ledger rules` lists 38 rules — the three above, `relation_induction` and
`well_founded_induction` among them — and
`ledger primitives` lists 5. The library declares nine data sorts — `Tree`, `List` and `Nat` (259,
302 and 457 lines), the indexed `Vec(A, n)` and `Fin(A, n)` and the value parameter `Tagged(x)` in
`std/data/vec.ledger`, the equality families `Id(A, x, y)` in `std/data/id.ledger` and
`Eq(A, x, y)` at the carrier parameter in `std/data/eq.ledger`, the product projections
`First`/`Second` in `std/data/pairs.ledger`, and `ModPoint` in `std/int/modular.ledger` — each
reading its laws off the declaration's principle; the additional sort `Seq` is the kernel's
registration and its four laws are the prelude's, because Lean declares that sort as `List`.

The two product rules are retired: `Pow` in `std/int/valuation.ledger` is a definition by a stated
measure (`def Pow(a : Int, k : Int) : Int decreasing k`), emitted together with its equations as
`@[simp]` theorems (`Pow_eq_nonpos`, `Pow_eq_succ_pos`, `Pow_eq_succ`, `Pow_eq_zero`), and the two
citations in `valuation` are `eq_refl` over the definition. `product_repeat_succ` and `product_equal`
were the only two citations, so the rule count fell to 65 at that stage; `primitives` is 5. `Div` in
`std/int/division.ledger` and `Gcd` in `std/int/gcd.ledger` are the same measured form beside the
`Division` lemma and the `Divides`/`Is_gcd` predicates, and emit the same four equations per
function. `powers_length` and `powers_nth` are retired the same way: `PowSeq` in
`std/algebra/power.ledger` is now a definition by the stated measure `k` (a successor appends `PowG`
at its predecessor), and `PowSeq_length` and `PowSeq_nth` are proved by `Induction`, taking the rule count to 63 at that stage, 38 at the tip.
The nine sequence-operation rules (`nth_cons_succ`, `nth_cons_zero`, `nth_append_left`,
`nth_append_right`, `append_length`, `repeat_succ`, `repeat_length`, `repeat_nth`,
`repeat_nonpos`) are retired by the `Append`, `Nth` and `Repeat` definitions in
`std/data/seq.ledger` and their named theorems in `std/seq/mod.ledger`; those keyword spellings
elaborate to the definitions when the file imports them, fourteen sequence rules in all, and the
count is 38 at the tip; `filter_in`, `filter_out`, `filter_distinct`, `of_fn_length`, `of_fn_nth` and `gfold_cons` are retired by the described terms in `std/data/described.ledger` and `std/data/filter.ledger`; `power_set_in`, `power_set_out`, `union_in`, `union_out`, `s_union_in`, `s_union_out`, `pair_in` and `pair_out` are retired by the comprehension definitions and named theorems in `std/set/terms.ledger`, and `empty_elim` by `Empty_set = {e in Set({}): false}` in the same file.

`def F(x : S, …) : T = match x with | c₀ => … | c₁(f…) => …` is the second form of `def`: a term
former, first-order like every other, whose *equations* are its arms. `kernel/src/function.rs` holds
the definitions a replay accepted — a signature, the parameter the `match` reads, and one arm per
clause of that sort — and `Function::equations` is the one list the kernel's rewrite and the emitted
Lean both read.

The clauses a `match` reads are `ast::Clauses`: a `data` line's constructors, or the built-in
sequence's two, whose terms the language already writes as `nil` and `cons` at every element sort.
So `def Sum(xs : Seq Int) : Int = match xs with | nil => 0 | cons(x, ys) => x + Sum(ys)` is a
structural recursion over the built-in sequence, its equations are `Sum(nil) = 0` and
`Sum(cons(x, ys)) = x + Sum(ys)` by reduction, and the emission is Lean's `def … match` over
`List ℤ` with `List.nil` and `List.cons` as the patterns. Induction over that sort is
`data_induction` and its injectivity `data_inj`, at every element sort, because the sequence family IS
a declared sort: the kernel registers `Seq(A) = nil | cons(A, Seq(A))` (`kernel::datatype::sequence`),
`Datatypes::application` reads `Term::Nil` and `Term::Cons` as its two clauses, and
`Datatypes::instance` reaches it from `Seq Int` and from `Seq(A)`. Its four laws are Lean's own over
`List`, so they stand once, in the emitted prelude, and no module writes a second `inductive List`.
`std/data/seq.ledger` carries `Sum`, `Concat`, `Rev` and the relation `Filter` with their laws.

The one condition is structural recursion: every call to the definition in an arm is applied to a
*binder the arm binds for a recursive field of the matched clause*. A call on a term the arm builds
(`F(List_cons(x, xs))`), on the matched value itself (`F(l)`), or on a field of another sort (`F(x)`)
is refused at the declaration, and the message names the call and the field:
`F's call \`F(List_cons(x, xs))\` is not on a field of List: \`List_cons\` is a term this arm builds,
and cons's recursive field is xs`. That is totality by construction — a constructor's field is smaller
than the value it came from, so there is no measure to invent and no obligation to prove — and the
justification is the initiality the principle already rests on: a structural recursion is the unique
homomorphism out of the initial algebra. The form adds no trusted item, so the five of §2.5 stay five.

A definition whose recursion steps on something that is no constructor's field states the measure it
descends on: `def F(a : Int, k : Int) : Int decreasing k = match k with | nonpos => … | succ(m) => …`.
The two arms are the integer's own clauses — `nonpos` is every `k` at most zero and `succ(m)` every
`k` one more than a non-negative `m`, so the two partition `Z` where a `data` line's constructors
partition their sort — and `ast::Clauses::Integer` is that list, beside the declared sort's and the
sequence's. The kernel accepts a call only when it proves `0 ≤ m(call)` and `m(call) < m(args)` from
the clause's guard and the `cond` conditions the call sits under, by `ring` and `arith`; the order is
`Induction`'s over `Nonneg` (`std/int/induction.ledger`), so the definition rests on a well-ordering
the tree already states and adds no trusted item. The emitted Lean is the same two arms as an `if`,
with `termination_by` naming the measure's `Nat` and `decreasing_by omega`.

Two facts the condition leaves open, and both are the definition's own arity. A call supplies one
argument per parameter, and the recursive field is the argument at the parameter the `match` names —
so `Append(l, m)`'s step calls `Append(xs, m)` and the second argument is carried, not recursed on.
And a call to *another* definition outside the block is no recursive call: that definition was total
where it was declared, so nothing is gained by refusing it, and `Reverse`'s step is
`Append(Reverse(xs), …)`.

Definitions that call one another (for example `CountEven(Even_succ(o)) = CountOdd(o)` and
`CountOdd(Odd_succ(e)) = CountEven(e)` in `tests/data/mutual_even_odd.ledger`) are one **mutual
block**: the schedule reads the strongly connected components of the call graph among `def` lines, so
a cycle of definitions is accepted while `tests/refusals/cycle.ledger` (macros and lemmas) keeps its
`refers to itself through another declaration` refusal. Each call to a peer must descend a binder of
the caller's matched clause that carries a sort in the same mutual `data` block (or the caller's own
sort); a peer call on the matched value stays refused — ``BadA's mutual call `BadB(n)` is not on a field
of Nat: a mutual call descends BadB's matched field, and n is not one; succ's recursive field is m``
(`tests/refusals/function_mutual_non_structural.ledger`). The emitter writes Lean's `mutual … end`
around the definitions, and Lean's structural recursion checker accepts the mutual descent with no
`termination_by`.

A mutual block may instead state one shared `decreasing` measure: every member states the same
measure, and a member that states none or a different one is refused (`<f> states no decreasing
measure in a mutual block whose <g> states `<m>`, and a mutual block states one shared measure`, or
`<f> states the decreasing measure `<m2>` in a mutual block whose <g> states `<m>`, and a mutual block
states one shared measure`). The kernel reads the block's stated measure once and checks every call
to any member of the block in every arm against the caller's arm's value and fields, reusing the
existing measure prover: a `Z` expression, a declared-sort `Size(t)` form, or a lexicographic tuple
whose peer call must decrease at the first differing position. A structural field descent is not
required when the measure justifies the call, and a peer call that keeps or increases the measure is
refused with the measure prover's message (`<f>'s call `<g>(<args>)` does not decrease the measure
`<m>`: …`). The emitter writes each member's own `termination_by` and `decreasing_by` inside Lean's
`mutual … end`, the tuple and declared-sort-size forms included. `tests/data/mutual_measure.ledger`
checks `9 checked, 0 refused`: `A`/`B` over `decreasing k` and `C`/`D` over the tuple
`decreasing (k, j)`, with equation lemmas; the nondecreasing, mismatched and missing-measure blocks
are refused in `tests/refusals/function_mutual_measure_{nondecreasing,mismatch,missing}.ledger`. A
single definition's measure form is unchanged.

A measure may also be a **definition of the declaration's own sort**: `def Leaves(t : Tree) : Int
decreasing Size(t)`, where `Size` is a definition of `Tree` into `Z`. The recursion then descends on
`Size`'s value, not on the match's structure. The kernel requires `Size` to be a definition whose one
parameter is at a declared sort, whose result is `Z`, and whose every arm is a `Z` expression over its
own recursive calls whose nonnegativity follows from the equations: literals, fields, calls on its
own recursive fields, arithmetic, and conditionals whose defining macros were unfolded. It unfolds
`Size`'s equations at the arm's value and at each call — `Size(Tree_node(l, x, r))` is
`1 + Size(l) + Size(r)`, and `Depth`'s `1 + Max(Depth(l), Depth(r))` is
`1 + cond(Depth(r) < Depth(l), Depth(l), Depth(r))` — naming each residual size as a variable of the
arithmetic, adds the nonnegativity of every one of them, proves the arms nonnegative, and proves
`Size(call) < Size(arm)` by splitting each conditional, assuming its condition in each branch, and
handing both branches to `ring`/`arith`. A call whose argument the equations do not decide — no field
the arm binds and no term the arm builds — is refused, and so is a call the arithmetic cannot put
below the arm's value; an arm whose needed nonnegative fact does not follow from the equations is
refused naming the missing fact. The checker reads the branches structurally and never by name, so
any such definition works; the fixture `tests/data/size_measure.ledger` likewise states and proves
the three `Max` laws `Max_left`, `Max_right` and `Max_nonneg` with the existing rules.

A lexicographic measure may include a declared-sort position, e.g. `decreasing (Size(t), n)`: each
size position is unfolded from its equations as above with its residual sizes' nonnegativity, and the
tuple is compared position by position with the earlier positions' equalities assumed for the later
ones.

The nonnegativity is what makes the measure Lean's: `Z` under `<` is not well-founded, so Lean's
`termination_by` reads each size as a `Nat`, and the step from a nonnegative size to its `toNat` is
the theorem `<Size>_nonneg` the emitter writes beside the definition's equations — `induction` on the
sort, each arm closed by `omega`, and a conditional arm by `split_ifs <;> omega`. For a single-size
measure the `decreasing_by` is `all_goals (first | omega | (dsimp only [Size]; ledger_sizes
Size_nonneg))`; for a tuple with a size position it is
`all_goals (first | (simp_wf; omega) | (simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega) |
(simp_wf; dsimp only [Size]; ((try split_ifs) <;> (first | ledger_sizes Size_nonneg | omega))))`,
where the prelude's `ledger_sizes` states the nonnegativity of every size the goal reads so `omega`
closes both the comparison and the `toNat` rewrite.

A parameter is in scope in every arm, so an arm's term is the parameter wherever the rewrite has no
field to supply: `Append`'s nil arm is its second parameter, and `Append(List_nil, m)` rewrites to
`m`. Both parameters are substituted, not the arm's binders alone.

A third fact is the surface's rather than the definition's: the parameter the `match` names writes its
sort as one name, `l : List`, and that name is an `Opaque` sort and no family. So a `data` clause may
take a keyword as its sort name (`parse::decl::declared_sort` reads a word), and such a sort would be
named in a sort or a term position by the module path that declares it: `l : data::seq::Seq` and
`all u in data::seq::Seq(A)`, which `parse::qualify` resolves to `Seq`, a name the `match` reads and
`data_induction` quantifies over. The bare word stays the built-in family, and `std/data/seq.ledger`
does not declare `Seq` a second time: it writes `carrier A` for the declaration's parameter and states
its definitions and inductions over the built-in `Seq(A)`.

`normalize_term` rewrites by those equations, so the equations hold *by reduction*:
`Length(List_nil)` is `0` and `Length(List_cons(x, xs))` is `1 + Length(xs)`, and `eq_refl` closes
each (`std/data/list.ledger`'s `Length_nil` and `Length_cons`). An application whose matched argument
is no constructor application is no reduction, so a definition over an open value stays written.

The emission is Lean's own `def` with its own `match`, every parameter bound by name so that an arm
that mentions one has it in scope, so Lean's kernel checks the equations and the recursion:

```lean
def Length {α0 : Type} (l : Datatype.List α0) : ℤ :=
  match l with
  | Datatype.List.nil => (0 : ℤ)
  | Datatype.List.cons x xs => ((1 : ℤ) + Length xs)


def Append {α1 : Type} (l : Datatype.List α1) (m : Datatype.List α1) : Datatype.List α1 :=
  match l with
  | Datatype.List.nil => m
  | Datatype.List.cons x xs => (Datatype.List.cons x (Append xs m) : Datatype.List α1)
```

The arms are the declaration's, arm for arm, so the two readings are one set of equations;
`crates/certify/tests/functions.rs` reads the emitted arms back and diffs them against
`Function::equations`. A sort in a definition's signature is written without its parameters —
`l : List`, as every signature writes one — and the emission binds one Lean type variable per
parameter of each declared sort the signature names, so `Length` is polymorphic exactly as
`all xs in List(A)` is. `std/data/list.ledger` carries `Length`, `Append` and `Reverse` — the third
recursing on the tail with `Append` in the step — and `std/data/tree.ledger` carries `Size`, `Depth`,
`Mirror` and `Flatten`: the first recurses on both of the node's recursive fields, `Mirror` returns
the declaration's own sort, and `Flatten` consumes a second declared sort and returns a third value
of it.

`def P(R/2, x : S, …) = match x with | c₀ => … | c₁(f…) => …` writes no result sort, and then it is a
*defined predicate*: its arms are statements, its equations rewrite a statement rather than a term,
and the emitted Lean is `def P (R : α → α → Prop) … : Prop` with the same arms. It is first-order for
the reason a defined function is: the name is a term former, not a quantifiable object, so `Map`'s
`R` is a relation the caller supplies and no formula ranges over `Map` itself. The structural check
is the term form's, read over the arm's statement: `std/data/list.ledger` declares
`Map(R/2, l : List, m : List)` whose nil arm is `m = List_nil` and whose cons arm is
`some y in A: some ys in List(A): R(x, y) && Map(R, xs, ys) && m = List_cons(y, ys)`, so
`Map(R, List_nil, m)` rewrites to `m = List_nil` and `Length_map`'s step reads the cons arm off the
hypothesis it assumes. A recursive call the arm writes into a statement is refused there too:
`Map's call \`Map(R, List_cons(y, xs), m)\` is not on a field of List:`
(`tests/refusals/function_predicate_recursion.ledger`).

What the form still does not reach is a list-*producing* map: a definition that returns a declared
sort takes values only, so `def Map(R/2, l : List) : List` is refused (`Map is a predicate parameter,
and a definition takes values`, `tests/refusals/function_predicate_parameter.ledger`), and its arm
would stand on a description term at the element sort, which `the(y, …, d)` now is
(`tests/machinery/described_at_a_datum.ledger`). The relation form carries the length law today.

#### Inductively defined relations

`relation Reachable(R/2, a : List, b : List) =` and one clause per line writes the same generation as
`data`, at the level of statements rather than values:

```
relation Reachable(R/2, a : List, b : List) =
  | here: Reachable(R, a, a)
  | step: R(a, c) && Reachable(R, c, b) => Reachable(R, a, b)
```

A clause is an implication whose right side is the relation applied to its tuple and whose left side
is what the clause assumes. The premises are one `&&`-chain, so each is one statement, and a premise
that applies the relation itself is a *recursive* premise: what a definition by recursion cannot
state, since its arms are one equation per clause of a value it matches. A clause's variables take
their sorts from the columns of the relation they fill, and `| next(x : A, xs : List): …` writes the
sorts of the ones no column gives one — the `A` of a list's element, for instance, is not a column of
a relation over `List`.

The justification is the one a `data` line rests on, at one level up. The clauses are a monotone
operator on the powerset of the tuple sort — adding a tuple never removes one, since every premise is
a positive occurrence of the relation — so the operator has a least fixed point, and the relation *is*
that fixed point: the tuples the clauses generate and no others. `docs/shape.md` §2.4's initiality
item and this are the same item read at two levels. The declaration refuses a clause that binds a
variable no column or binder list gives a sort, that does not apply the relation to its own tuple,
and that assumes more than one statement per premise: a premise is one atom, so the relation never
occurs negated and the operator is monotone.

Both directions of the declaration are named, and neither is a rule of its own beyond the one
elimination:

- **Introduction** is the clause itself. The least fixed point contains every instance of every
  clause, so `Reachable(R, a, a)` holds by `here` alone; a proof cites the clause by the name the
  declaration writes for it, `<relation>_<clause>`, which is a lemma of the declaration (its
  parameters are the relation's relation parameters and its clause's variables, its givens the
  clause's premises). No rule introduces a relation: the citation is the clause, as a constructor
  term is a `data` line's.
- **Elimination** is `relation_induction`, the one rule that item added (68 → 69 at the time; the
  six retirements took the count to 54 at H1, later retirements to 38, `docs/plan/expressiveness-next.md` §Final tally). Its conclusion
  states the motive at the relation's own tuple, `all a in A: all b in B: Reachable(R, a, b) => P`,
  and it reads one given per clause: the clause's premises, each recursive premise replaced by the
  motive at that premise's tuple, and the motive at the clause's own tuple. That is the declaration's
  recursor, so the rule assumes nothing — it is the elimination form of a declaration, checked as a
  recursor by Lean, and an axiom would have been the same statement with no way to check it.

The emission is Lean's own `inductive`:

```
inductive Reachable {α0 : Type} (R : Datatype.List α0 → Datatype.List α0 → Prop) :
    Datatype.List α0 → Datatype.List α0 → Prop where
  | here : ∀ (a : Datatype.List α0), Datatype.Reachable R a a
  | step : ∀ (a : Datatype.List α0) (b : Datatype.List α0) (c : Datatype.List α0),
      R a c → Datatype.Reachable R c b → Datatype.Reachable R a b
```

One constructor per clause, in the order the clauses are written, and the clause's variables as the
constructor's own telescope so the case the recursor hands `relation_induction` is the telescope the
ledger side binds. A column at a sequence's sort is the exception in the written form only: `all xs
in Seq T` binds a typed variable and no membership — the sequence's members are the whole type — so
the principle's lambda binds that column alone and its case passes the variable without a membership
proof, which is the same split the `all`'s own emission makes. Lean's kernel is what checks the
recursor, and `relation_induction` emits `Reachable.rec` at the motive the conclusion states.

The `inductive` pins `inductive.autoPromoteIndices` off, and the reason is the arity of the motive.
Lean promotes a prefix of an inductive's indices to parameters when every clause binds them itself,
which a relation whose clauses carry no recursive premise does: `relation Single(R/2, xs : List, ys :
List) = | mk(xs : List, ys : List): R(xs, ys) => Single(R, xs, ys)` promotes both columns, and the
recursor at a promoted column takes that column as a fixed parameter — `Single.rec {xs ys} {motive :
Single R xs ys → Prop} …` binds no column in the motive and no column in the case. `relation_induction`
concludes under one `all` per column and states the clause's variables as the case's telescope, so the
promoted form is a different statement and Lean refuses it at the motive's arity. Pinning the option
keeps every column an index, the recursor's motive at the tuple's arity plus the proof, and the
emission's one motive shape — `fun <columns> _ => P` — right at every relation.
`tests/data/relation_single_clause.ledger` is the shape that pins it, emitted and checked by
`crates/certify/tests/data.rs`. Each clause is emitted beside it as a theorem
applying its constructor, which is the fact a citation names. `std/data/relation.ledger` carries
`Reachable` and `Closure` — the second closing over a relation on the *element* sort, so its clauses
recurse in a column the relation never names — with `Reachable_refl`, `Reachable_trans` and
`Length_closure`; the last is the law a structural recursion states through a relation, and all three
are checked by the introduction and the elimination alone.

A relation column may be at an indexed sort whose value index names an earlier column of the same
relation. The surface writes the index column before the indexed column, and the tuple carries only
the columns (`A` is the inferred sort parameter of `Vec(A, n)`):

```
relation All(n : Nat, v : Vec(A, n)) =
  | all_nil: All(Nat_zero, Vec_vnil)
  | all_cons(a : A, n : Nat, v : Vec(A, n)): All(n, v) => All(Nat_succ(n), Vec_vcons(a, v))
```

Every value index variable an indexed column names must be an earlier column at that family's index
sort, so every clause fixes the column's index by its tuple: `Bad(v : Vec(A, n))` is refused because
`n` is no earlier column of `Bad`, and a clause that closes at a value whose inferred sort has another
index is refused naming the column and its written index. A clause substitutes the earlier column
arguments into a later column's written sort before unifying the value's inferred sort, for its
conclusion and for a recursive premise; an application of the relation substitutes the applied tuple's
earlier arguments into each column's index terms and compares the indices structurally. The relation
still has one least fixed point on its dependent tuple, its introduction facts are the clause
telescopes, and `relation_induction` binds the index and the indexed value at the motive's sort
(`all n in Nat: all v in Vec(A, n): All(n, v) => P(n, v)`), extending the conclusion scope with each
`all` binder at its binder set's element sort before instantiating the declaration's sort parameters.
The equality family at a tuple index uses the same form: `relation Same(x : Nat, y : Nat, v : Id(A,
x, y)) = | refl_case(k : Nat): Same(k, k, Id_refl(k))`.

The emission binds every column a later index mentions dependently in the codomain and writes the
clauses as constructors of a `Prop`-valued inductive:

```lean
inductive All {α0 : Type} : (n : Datatype.Nat) → Datatype.Vec α0 (n) → Prop where
  | all_nil : Datatype.All Datatype.Nat.zero (Datatype.Vec.vnil : Datatype.Vec α0 (Datatype.Nat.zero))
  | all_cons : ∀ (a : α0) (n : Datatype.Nat) (v : Datatype.Vec α0 (n)), Datatype.All n v → Datatype.All (Datatype.Nat.succ n) (Datatype.Vec.vcons a v)

inductive Same {α1 : Type} : (x : Datatype.Nat) → (y : Datatype.Nat) → Datatype.Id α1 (x) (y) → Prop where
  | refl_case : ∀ (k : Datatype.Nat), Datatype.Same k k ((Datatype.Id.refl k : Datatype.Id α1 (k) (k)))
```

`relation_induction` emits `Datatype.All.rec (motive := fun n v _ => Datatype.All n v)` at the full
motive over the index and value. `tests/data/relation_indexed.ledger` states `All`, `All_intro` (by
`data_induction`), `All_refl` (by `relation_induction`), `Same` and `Same_refl`; it checks `8 checked,
0 refused`, pinned in `crates/cli/tests/data.rs` and (with the Lean build) in
`crates/certify/tests/data.rs`. Refusals pinned in `crates/cli/tests/refusals.rs`:
`relation_index_undetermined` pins `Bad's column v is written at Vec(A, n), whose index `n` names n, and
n is no earlier column of Bad: an indexed column's index is one of the relation's own columns`, and
`relation_index_wrong` pins `All's clause bad closes at `Vec_vnil`, which is Vec[Nat_zero], and its
column v is written at Vec(A, n): the value's index does not match the clause's index`.

Two or more relations whose clauses refer to one another — directly or through a chain — form one
**mutual block**, the strongly connected component of the relation-dependency graph. A mutual block's
clauses may recurse through any peer relation, each application checked against that peer's columns;
the emitter writes one Lean `mutual inductive ... end` block, one constructor per clause and one clause
introduction theorem per clause, still with `inductive.autoPromoteIndices` off. `relation_induction`
on a mutual block takes the conjunction of one implication per block relation as its conclusion and
one given per clause in block order; the emission applies `Relation.rec` with one motive per block
relation and the same case list to each conjunct. Members need not share one column shape or arity:
`Even(n : Nat)` and `Odd(a : Nat, b : Nat)` are one block, each checked and emitted with its own
telescope, and `relation_induction` binds one conjunct per relation at its own columns with one given
per clause in block order. When members list different relation parameters, such as `Even(P/1, n :
Nat)` and `Odd(n : Nat)`, each member's predicate parameters are emitted as leading indices in the
one `mutual inductive` block, so the shared parameter list is only the sort-parameter prefix; a
parameterized constructor quantifies its predicate index implicitly and its clause theorem keeps the
predicate binder. `relation_induction` keeps its one-parameter-list form: eliminating a block whose
members state different relation parameter lists is refused with `<first> and <second> state
different relation parameter lists, and relation_induction eliminates a block whose relations state
one relation parameter list`, because an indexed predicate premise would need a universally
quantified predicate variable that the first-order formula language does not write. A clause may
not assume a relation in a non-application position, and a one-way relation reference outside the
block keeps its single-relation refusal. Fixtures `tests/data/mutual_relation.ledger` (uniform
`Even`/`Odd` and joint elimination), `tests/data/mutual_relation_hetero.ledger` (heterogeneous
columns with joint elimination) and `tests/data/mutual_relation_parameters.ledger` (heterogeneous
relation-parameter lists emitted as indices) all build under the pin;
`tests/refusals/mutual_relation_{negative,forward,peer_arity,induction_parameters}.ledger` pin the
refusals. The form is
first-order. The relation is a term former for statements, nothing quantifies over it, and its
relation parameters are relations the caller supplies at the arity they are declared with, exactly
as a defined predicate's are; nested relations are not written, and a relation whose clause binds a
variable at no sort is refused with the variable named.

#### The declaration forms, in one place

A declaration defines something by one of these forms. Each is a term or formula former with its own
justification, and none adds a rule or a trusted item:

| form | written as | emitted Lean | why it is sound |
| --- | --- | --- | --- |
| structural recursion | `def F(x : S) : T = match x with \| c₀ => … \| c₁(f…) => …` | `def F {α : Type} (x : Datatype.S α) : T := match x with …` | every call is on a binder the arm binds for a constructor's recursive field, so the descent is on a strictly smaller value: the initial algebra has a unique homomorphism out of it, and the equations are `eq_refl` |
| defined predicate | `def P(R/2, x : S) = match x with \| c₀ => … \| c₁(f…) => …` | `def P (R : α → α → Prop) … : Prop := match …` | the same structural check, read over a statement: the arms rewrite a formula and the descent is the same field |
| a stated measure | `def F(a : Int, k : Int) : T decreasing k = match k with \| nonpos => … \| succ(m) => …` | `def F (k : ℤ) : T := if k ≤ 0 then … else … termination_by (k).toNat decreasing_by omega` | the kernel proves `0 ≤ m(call)` and `m(call) < m(args)` per call by `ring` and `arith`; the order is `Induction`'s well-ordering of `Z≥0`, which the tree already states |
| a lexicographic measure | `def Ack(m : Int, n : Int) : Int decreasing (m, n) = match m with \| nonpos => … \| succ(j) => …` | `def Ack (m : ℤ) (n : ℤ) : ℤ := … termination_by ((m).toNat, (n).toNat) decreasing_by all_goals (first \| (simp_wf; omega) \| (simp_wf; rw [Int.toNat_lt_toNat (by omega)]; omega))` | the kernel proves each call below the arm lexicographically: at the first position where the components differ, the call's component is nonnegative and below the arm's, with the earlier positions equal; a finite product of `Z≥0` under `<` is well-founded, so the lexicographic order on it is, and Lean's `termination_by` takes the same pair |
| a stated relation | `def Countdown(k : Int) : Int decreasing Desc well-founded by Desc_wf = match k with \| nonpos => … \| succ(m) => …` | `private instance (priority := high) Countdown_well_founded : WellFoundedRelation ℤ := ⟨Datatype.Desc, Ledger.wellFounded_of_minimal (R := Datatype.Desc) Desc_wf⟩` before `def Countdown … := if k ≤ 0 then … else …`, with `termination_by (fun x : ℤ => x) k` and `decreasing_by` applying `Datatype.Desc_step` then `omega`/`ring` | the kernel checks the cited `Desc_wf` is a proved closed lemma stating the first-order minimal-element form of well-foundedness of `Desc`, then checks each call `Desc(call, arm)` from `Desc`'s clause introductions and the arm's guard facts; Lean's instance uses the same lemma through `wellFounded_of_minimal`, and its clause introduction theorem closes the same obligation, so both checkers accept the same calls and no termination prover is added |
| a measure into a declared sort | `def Leaves(t : Tree) : Int decreasing Size(t)`, where `def Size(t : Tree) : Int = match t with \| leaf => 0 \| node(l, x, r) => 1 + Size(l) + Size(r)`, and a tuple `decreasing (Size(t), n)` or a `Max`-valued arm `1 + Max(Depth(l), Depth(r))` | `termination_by (Size t).toNat decreasing_by all_goals (first \| omega \| (dsimp only [Size]; ledger_sizes Size_nonneg))`, a tuple `termination_by ((Size t).toNat, (n).toNat)` with `decreasing_by` also unfolding `Size` and closing both positions through `ledger_sizes`, and beside `Size`'s own `def` the theorem `theorem Size_nonneg {α : Type} (t : Datatype.Tree α) : 0 ≤ Size t := by induction t with \| leaf => … \| node l ih_l x r ih_r => simp only [Size]; omega` (a conditional arm by `split_ifs <;> omega`) | the kernel unfolds the measure definition's equations at the arm and at each call, splits any conditional from another definition's unfolded equation and assumes its branch condition, and proves body nonnegativity and `Size(call) < Size(arm)` — or each tuple position lexicographically — over the residual sizes, each nonnegative by the arms; `Z` under `<` is not well-founded, so Lean's measure is the size's `toNat` and `Size_nonneg` is what makes the two the same fact — Lean's obligation is read through the same `omega` arithmetic, and no nonnegativity is assumed: it is proved from the equations |
| a described term at a sort | `the(y, P, d)` at any first-order sort `T` with an explicit fallback `d : T`, e.g. `def Filtered(xs : Seq (Set A), S : Set (Set A)) : Seq (Set A) = the(ys, Filter(S, xs, ys), nil)`, one `def` polymorphic in `A` | `(if «the:h» : (∃ y : T, y ∈ (Set.univ : Set T) ∧ ((fun y => P) y ∧ ∀ «y#the», «y#the» ∈ (Set.univ : Set T) → ((fun y => P) «y#the» → «y#the» = y))) then Classical.choose «the:h» else d)` | the kernel reduces no description: its whole reading is `the_intro`, which requires existence and uniqueness together, so a step reads `P(the(y, P, d))` only where a premise names exactly one element; the emitted term is `Classical.choose` of that same premise where it holds and the explicit fallback `d` where it does not |
| a quotient of a first-order sort | `quotient Q(X = Base, R = Rel, q = map)` or `quotient Q(A, n : Sort, ...; X = Base, R = Rel, q = map)` with `refl:`/`symm:`/`trans:` obligations, and optionally `canon: P` with `canon_exists:`/`canon_unique:` | `def Q_setoid : Setoid Base` from the three checked obligations, then `abbrev Q := Quot Q_setoid.r` (or `abbrev Q (α : Type) : Type := Quot (@Q_setoid α).r` when the base carries sort parameters), `def map := Quot.mk Q_setoid.r`; without a canonical form `noncomputable def Q_rep := Quot.out` and `theorem Q_rep_eq := Quot.out_eq`, and with one `def Q_canon`, `theorem Q_rep_class_canon`, `noncomputable def Q_rep := Classical.choose (Q_rep_class_canon c)`, `Q_rep_eq`, `theorem Q_rep_canon := Q_canon (Q_rep c)`, `theorem Q_canon_rep : P(a) => Q_rep (map a) = a` | the three equivalence obligations and the two canonical-form obligations are checked against their canonical laws and each cited lemma must be proved, so Lean`s own `Setoid`/`Quot` carries the sort; `Q_rep`/`Q_rep_eq` are Lean`s `Quot.out`/`Quot.out_eq` without a canonical form, and with one the representative is the canonical choice from the existence obligation, pinned by the uniqueness obligation through `Quotient.exact`; the base is any first-order sort expression, its sort parameters are the quotient's, and the elimination `quotient_lift` emits `Quot.lift` at any base, so no rule is an assumption |
| a relation | `relation R(R/2, a : S, b : S) = \| clause: … => R(…, …)`, and an indexed column `relation All(n : Nat, v : Vec(A, n)) = \| all_nil: All(Nat_zero, Vec_vnil) \| all_cons(a : A, n : Nat, v : Vec(A, n)): All(n, v) => All(Nat_succ(n), Vec_vcons(a, v))` | `inductive R {α : Type} (R : α → α → Prop) : S → S → Prop where \| clause : …`, and `inductive All {α0 : Type} : (n : Datatype.Nat) → Datatype.Vec α0 (n) → Prop where \| all_nil : … \| all_cons : …` | the clauses are a monotone operator on the powerset of the tuple sort — no premise negates the relation — so it has a least fixed point and the relation is that fixed point; an indexed column binds its index to the relation's earlier index columns and Lean checks the same dependent `All.rec` the elimination rule applies |
| a definition whose equations are theorems | a measure definition's `match` arms, e.g. `def Pow(a : Int, k : Int) : Int decreasing k` | `@[simp] theorem Pow_eq_nonpos …`, `Pow_eq_succ_pos …`, `Pow_eq_succ …`, `Pow_eq_zero …` beside the `def` | the kernel accepts the equations by the arm's reduction under the proved measure descent; Lean's equation compiler cannot close an `Int`-exponent recursion by `rfl`, so the emitter writes the same equations as `@[simp]` theorems, each proved from the accepted `def`, and the translation re-reads every emitted statement and cited fact through them; Lean proves no equation the kernel did not already accept, and the two checkers agree equation for equation |

The measure and relation forms' `decreasing_by` is Lean's obligation, not a step of this kernel's:
the kernel has already proved the descent by `ring`/`arith` or by the relation's clause introductions
where it accepted the declaration, so Lean proves the same fact a second time, independently. The
measure is a term in the definition's own scope, which is what `termination_by` takes; a relation is
paired with the cited well-foundedness lemma in a private `WellFoundedRelation` instance, and its
clause introduction theorems close the same `R(call, arm)` goals. What `termination_by` costs is
reduction: a Lean `def` with a termination proof does not reduce definitionally, so `Pow 2 0 = 1`
is not `rfl` there while the kernel rewrites it. The equations form is that gap closed at emission: the
emitter writes the definition's equations as `@[simp]` theorems beside the `def`, and emits each
statement or cited fact in the tree's written form, re-reading it through those theorems wherever
the kernel had reduced it. `std/int/valuation.ledger`'s `Pow`, `std/int/division.ledger`'s `Div` and
`std/int/gcd.ledger`'s `Gcd` are measure definitions with these emitted equation theorems, and the
kernel and Lean agree on each equation because both read the same accepted arm; `Countdown` in
`std/int/countdown.ledger` is the relation definition with the same equation theorems.

The relation form's two directions are named and neither is a rule beyond the one elimination:
introduction is the clause, cited by `<relation>_<clause>`, and elimination is `relation_induction`,
the declaration's recursor. A relation is not a term, so nothing substitutes one for a value: the
forms cover a value former, a formula former, a value former by a measure, a value former by a
lexicographic measure, a value former by a stated well-founded relation, a value former by a measure
into a declared sort, a term naming the one element a formula describes, a formula former generated
by clauses, a measure definition whose equations are emitted as theorems, and a quotient — the
classes of a declared sort under an equivalence relation the kernel checks.

A recursion that descends on a stated relation has a dual, and it is a proof rule rather than a
declaration form: `all x in S: P(x) by well_founded_induction(1, R = Desc, W = Desc_wf)` concludes a
property at every element of the relation's carrier `S` from the induction step
`all x in S: (all y in S: Desc(y, x) => P(y)) => P(x)`. `R` and `W` are the two names a
`decreasing Desc well-founded by Desc_wf` declaration cites, and the kernel reads them through the
*same* check: `R` is a declared relation of two columns at one sort, `W` a proved closed lemma whose
statement is the minimal-element form, and the carrier is the one the check returned. `P` is written
as the conclusion's own body, so the induction needs no schema argument. The emission is Lean's own
recursor — `WellFounded.induction (C := fun x => x ∈ S → P) (Ledger.wellFounded_of_minimal (R := R) W)`
at the statement's binder — so Lean's kernel checks the induction, no axiom stands in for it, and the
rule adds a way to *use* the checked minimal-element lemma, no way to assume anything.
`std/int/well_founded.ledger`'s `Desc_induction` states the principle once, as a lemma over a
predicate parameter, and is the one use of the rule in `std/`.

### 2.5 What the language cannot derive: the trusted base

A primitive is a named thing with an id and a kind. The built-in ones are the values of one closed
enum in `kernel/src/primitives`: it is the only list of them, `ledger primitives` prints it, and
§10 has one row per id. The kind is a closed enum of its own, five values wide — `decision`,
`axiom`, `symbol`, `opaque` and `imported` — and every built-in primitive is one of the first two:

| id | kind | sorts it reads | claim |
| --- | --- | --- | --- |
| `arith` | `decision` | one `Int` | the goal's constraint follows from the premises' constraints |
| `rat_arith` | `decision` | one `Rat`, or two `Rat` coordinates of a `Complex` | the goal's constraint follows from the premises' constraints, and over `Complex` an equality does too |
| `ring` | `decision` | one `Int`, `Rat`, `Real` or `Complex` | the goal's polynomial constraint follows from the premises', and over `Complex` an equality does too |
| `nlinarith` | `decision` | one `Int`, `Rat`, `Real` or `Complex` | the goal's nonlinear consequence follows from the premises': a factor of a product equal to zero is zero, and at an ordered sort a product's sign is the product of its factors' signs |
| `well_ordering` | `axiom` | `Set Int` | a subset of `Z>=0` with an element has a least one |

A `decision` is an oracle, and it can be wrong by being incomplete: it answers the one question its
sorts name and refuses the rest, so a gap costs a proof and not the claim. No arithmetic oracle is a
lemma — a proof of "these bounds leave no integer above `k`" is the bound arithmetic itself, and that
arithmetic is code — and §2.4 says what each decides and §10 where it lives. The statement, and the
premises a decision is asked about, are written by the user.

`check` runs these oracles and is a pre-filter, not the release authority: `certify` asks Lean the
same question, so a lemma accepted by `check` alone audits as `backend: check` and is not certified.

`nlinarith` is decided at neither of the two places the rest of the trusted base is: no rule carries
it, so no algorithm of the rule list answers for it, and no `source:` clause imports a Lean theorem
for it. What answers is the certificate `certify` writes for every use from the derivation the
fragment read — one sign lemma per factor, or the product law at the premise's own product — which
Lean's kernel checks at the release gate; the Rust fragment `check` runs over two shapes is a
pre-filter, never the authority, so a step it accepts is that same `backend: check` and certified
once Lean has accepted the certificate written for it. A step reads one sort — the product law and
the sign lemmas are Lean's per sort, so a premise that compares at one and a conclusion at another
is refused rather than certified — and it reads a shape that sort can state, which
`kernel::nlinarith::gate` is the one authority for: a zero product is every integral domain's law
and `Complex`'s included, and a sign is `<`'s, so a sign step at `Complex` is refused with
`Complex is not ordered` where a product step there is certified.

`Any` extends neither the tower nor the trusted base: it is a sort no primitive reads, so it adds a
way to state a type and no way to decide one. It stands in the pin's module `Ledger`, which every
emitted file imports through the prelude.

An `opaque` declares a carrier, and it is a kind of its own: trusted to denote the Lean type its
`from:` names, or an unbacked type when it names none. Its name is a sort a signature may take and
the set constant its members belong to, so a `symbol` over it applies exactly as over a number
sort. Its kind is the whole of the rule: it may be declared in any file, and `primitives` counts it
as backed or unbacked.

An `axiom` is taken as true: nothing in the tree proves it, and no refusal closes it. `well_ordering`
is the one such value of the enum. A file declares more with an `axiom` declaration, which is a
declaration kind and not a rule, so the rule count stays 38.

A `symbol` is the third kind, and a file supplies it rather than the built-in list: it is trusted to
denote a function of exactly the signature it is declared with, and nothing in the tree justifies
that. Its kind is the tag: a `symbol` may be declared in any file, and every use of it is an
assumption the audit names.
A `predicate` is that kind and not one of its own: the kind already says *trusted to denote*, so
`predicate Short : Complex` is a `symbol`-kind primitive trusted to denote a relation of its
argument sorts. It exists for a theorem whose statement this language cannot formulate —
`Short(s)` is the statement, and an `import` attributes the proof.

An `imported` is the last kind, and it is a `lemma` whose tail is a `source:` clause rather than a
`proof:` block: the statement is attributed to another system instead of derived here, and nothing
in this tree justifies it. Its id is the name it was declared under, so it is cited like any
lemma — `by Euler_product()` — and its kind is the tag: it may be declared in any file. Its
statement may be a predicate's application: `lemma Short_forms: prove: Short(i)` attributes the
proof of that statement and nothing else. An axiom is a claim `ledger` makes on its own authority;
an import is one it attributes, so the two are different kinds and the audit keeps their ids apart.
A `source: lean:` clause names a Lean declaration, so it is emitted as `theorem Name: <statement> :=
by exact <constant>` and its module is imported; a clause naming another system names no Lean term
and stays an `axiom`, and so does a `lean:` clause whose module the `--lean-root` package holds no
`.olean` for, since the module an `exact` reads is the artefact that package built. The audit is
root-blind: it prints `imported: 1 (lean <name>)` for that clause whether or not a package built the
module, `certify --audit` included, whose `certify` backend and `imported:` count name the clause and
not the declaration the file carries for it, and `primitives --certify` prints it `attributed`, so
`certify` on a tree citing an unbuilt module accepts the emitted axiom and proves no statement. A
generated tree is the case that asks for it: a stand-in predicate is not the Lean statement, so no
`exact` proves one.
`ledger primitives <files...>` prints the enum and then every symbol, predicate, carrier, import and
`axiom` those files declare, since a list that stops at the enum would leave out the kinds a file
adds. A `symbol`, `predicate` or `opaque` may carry a `from:` clause naming the Lean definition or
type it abbreviates: the emitted `abbrev` is checked against that definition rather than taken as an
axiom. The system must be `lean` and the identifier a module and a constant; a run with
`--lean-root` resolves the module's `.olean` there, and an emit-only run writes the `abbrev` and
leaves the artefact to the Lean run. An unbacked name is emitted as an axiom and the audit prints
it as `unbacked`; a backed one prints `backed` with the constant. A theorem cannot back a name,
because its type is a proposition and the abbreviation's annotation is its type.

Reading — parsing, printing, and the check that a script is a script — is trusted too, and is not a
primitive: reading is not a fact about numbers or sets, so no `.ledger` file can justify it, and no
step can cite it.

Everything else must be derived. A rule whose justification is a theorem and whose statement is not
in the rule table in §2.4 is a defect in this design, not a missing feature.

#### The sequence base

The pin's Lean base is `crates/certify/lean/Ledger.lean`, one module: `Any`, `Ledger.length`,
`Ledger.seq_nth`, `Ledger.Range`, `Ledger.length_eq`, `Ledger.gfold` and `Ledger.powSeq`. Every emitted
file imports it through the prelude, the emitted module `Prelude`, which adds the filter and the
range facts the rules read. Nothing there states a ledger law: a guarded kernel rule that states one
proves it in the emitted file, from Lean's own `List` and `Int` library, and the range premise the
step carries is the guard that proof is applied under.

| rule | the fact its step is |
| --- | --- |
| ~~`nth_cons_succ`, `nth_cons_zero`, `nth_append_left`, `nth_append_right`, `append_length`~~ retired | named theorems in `std/seq/mod.ledger` over the `Append` and `Nth` definitions |
| ~~`repeat_succ`, `repeat_nonpos`, `repeat_length`, `repeat_nth`~~ retired | named theorems in `std/seq/mod.ledger` over the `Repeat` definition |
| ~~`product_repeat_succ`~~ retired | `List.prod`'s `cons` step |
| ~~`product_equal`~~ retired | `congrArg List.prod` at the cited equality of sequences |
| ~~`of_fn_length`, `of_fn_nth`~~ retired | named theorems in `std/data/described.ledger` over `Of_fn` |
| ~~`gfold_cons`~~ retired | named theorem in `std/data/described.ledger` over `Gfold` and `Gfold_val` |
| ~~`gfold_equal`~~ retired | named theorem `gfold_equal` in `std/algebra/power.ledger` |

`nth_cons_zero` cites none, because its step is the guard's direction and `rfl`.

A `source: lean:` clause still states a lemma by attribution, and emits
`theorem Name: <statement> := by exact Module.Name`, so the statement the ledger cites is the
theorem's own type and the audit counts it as `imported`, never as an axiom. `std/` carries none: it
proves every statement it states, and declares no `axiom`. `Perm_sign` is a `def` over `Perm` — the
ledger definition `std/seq/perm.ledger` writes over `Count` — `Map` and `product`, and
`FTA_uniqueness` is a ledger proof of it (`docs/analysis/lean-minimality.md` §2.3).

#### Set algebra

`std/set/algebra.ledger` writes `Inter(A, B)`, `Diff(A, B)`, `Compl(U, A)` and `Prod(A, B)` as
terms: the first three are comprehensions (`{x in A: x in B}`, `{x in A: !(x in B)}`,
`{x in U: !(x in A)}`) and the fourth is `pair_set(A, B)`. Each has one membership law stating both
directions — `In_inter`, `In_diff`, `In_compl`, `In_prod` — proved from `comprehend_in`,
`comprehend_out` and the logic rules, and for the product from `pair_out` and `pair_in` under an
equality. The four add no rule: `ledger rules` stays 38, since a comprehension's members are
`comprehend_in`/`comprehend_out` and the product's are the named theorems `pair_in`/`pair_out` over
`Pair_set`. The kernel's `&` and `-`
remain set terms with no introduction and no elimination, which is why the three are written as
definitions. `Inter_comm`, `Inter_idem`, `Inter_empty`, `Diff_self` and `Compl_self` are the first
laws over them; `Inter(C, D)` is the set `Is_partition` reads its overlap witness from, and
`Prod(Z, power_set(Z))` is the sort `Mixed` states the class map at.

#### Cardinality

Cardinality is a definition, not a primitive: `std/set/cardinality.ledger` writes `Card_of(A, xs, n)`
as `length(xs) = n`, every index in `Range(n)` reading an element of `A`, every member of `A` read at
some index, and distinct indices reading distinct elements; `Card(S, A, n)` is
`some xs in S: Card_of(A, xs, n)`. `S` is the sequence sort the caller names — `Card(Seq Int, A, n)`
for a set of integers, `Card(Seq (Set Int), A, n)` for a set of sets — because a `def` has one sort,
and generic `nth` is what lets the second sort read its elements. `Card_classes(n)` is
`Card(Seq (Set Int), Classes(n), n)` for `0 < n`, read from `Classes_card_of`, a ledger proof over
`Class_seq(n) = Class_from(n, 0, n)`; it is the literal `|Z/nZ| = n` stated rather than assumed.
There is no `card` term, no new sort, and no axiom.

Both counting laws are ledger proofs; `Card_subsets` reads a subset enumeration the tree writes
(`std/set/subsets.ledger`, `std/set/cardinality.ledger`):
`Image_length` and `Image_nth_eq` are ledger proofs over the image's structural recursion and
family union, and the image enumeration `Card_bijection` and `Coset_order` rest on them. Each statement
names `Card_of`, `Set` and `nth` alone: two enumerations of one set have one count, and a set of `q`
pairwise disjoint blocks of `m` members has `m * q`. None mentions a group, a coset or a divisor, so
none is an algebra fact; two disjoint enumerated sets do enumerate by the concatenation of their
enumerations, and that one is a ledger proof: `append_length` counts the concatenation at every
element sort and `Append_index` splits an index of it. `Card_append_at` is that count at every
element sort: its `D`, `C` and two sequences take the sort their first use pins, and it carries the
two counts' non-negativity, because a length is non-negative only at a sort a formula names
(§ below); `Card_append` is its `Set Int` reading, where `Length_nonneg` is the premise.
`Card_eq` reads the two counts of `Card` without naming an enumeration;
`Distinct(xs, d)` in `std/seq/mod.ledger` is repeat-freedom — `nth(xs, k, d)` and `nth(xs, j, d)` equal only
at `k = j` — and `Distinct_bound` bounds such a sequence by the count of any enumeration of the set
its entries lie in, so `Pigeonhole` repeats one entry at two increasing indices when `n + 1` entries
lie in a set counted `n`, and `Card_of_unique` reads the bound both ways since `Card_of`'s fourth
conjunct makes each enumeration distinct. The laws that induction reads are
`std/data/seq.ledger`'s: `Length_nonneg` is `0 < Length(l) || 0 = Length(l)` over `carrier A`, one statement every
element sort reads, and `Range_cons_zero`, `Range_cons_succ`, `Distinct_cons_head` and
`Distinct_cons_tail` are the `cons` and `Distinct` laws a count reads below it, also at `Set A`. A
length is non-negative only at a sort a formula names,
because `data_induction` concludes `all xs in Seq T` over the sort's own set constant, so a count's
non-negativity is a premise of every law stated at an unpinned sort: `Append_covers_at` and
`Card_append_at` carry it, and `Append_covers` and `Card_append` read it off `Length_nonneg`.
`Card_partition` is a ledger proof of the same statement, and it needs no former out of a bounded
`forall ... some`: `Blocks_count` induces on the family's enumeration with the count at `m *` its
length, eliminates one block's `Card` witness at the index that block occupies, and prepends it to
the tail's count with `Card_append_at` — so the witness the conclusion needs is assembled one block
at a time, and the family's finiteness is the enumeration's own induction. The induction carries the
block sequence's length non-negativity besides the count, for the reason the `Set Int` laws carry
it: index `0` of a `cons` is in `Range(length(cons(a, ws)))` only where that length is not
negative, and `data_induction` concludes over one element sort — so a lemma whose own sort is
unpinned cannot name the element sort `Length_nonneg` is stated at. That premise is now
dischargeable where the sort is written, since one statement reads at every set element sort; it is
carried as a premise here because dropping it changes these laws' signatures and their callers
(`docs/analysis/lean-minimality.md` §2.2).
`Card_subsets` is the count
of a set of subsets: a set `B`
inside `power_set(A)` for a counted `A` has a count in the subsets' own sequence sort, and it is
enumerated from `B`'s own membership — `Filtered(Sub_enum(xs), B)` keeps the entries `B` holds
out of the power set's enumeration. `Card_remove` drops one entry, and it is a ledger proof:
`Removed(ys, n, k)` describes the sequence `Removed_from(ys, k, 0, n - 1)` through
`Removed_rel` and `the`, reading `ys` at every index below `n` except `k`; the four conjuncts of
`Card_of` are the four lemmas `Removed_length`, `Removed_in`, `Removed_covers` and
`Removed_distinct`. The three-way split its bijection needs is
`Lt_trichotomy`, and the two integrality steps are `Lt_succ` and `Nonneg_pred`, because a
two-variable difference is `ring`'s over the rationals and `arith` reads one variable at a time.
None names a group, a subgroup, a coset, an operation, an identity, a divisor or an order: each is
`List` recursion over `Ledger.seq_nth`, and they are the structural base the element-order layer reads. `std/algebra/finite.ledger` derives `Lagrange`:
`Divides(m, n)` for a subgroup of order `m` in a group of order `n`, with `Left_cosets` as the
partition and `Coset_order` as the block size.

#### Exponents

`std/int/valuation.ledger` defines the two comparisons the exponent formulas read, each an `if` of
its own: `def Min(a, b) = cond(b < a, b, a)` and `def Max(a, b) = cond(b < a, a, b)`. It defines
`Pow(a : Int, k : Int) : Int` by the stated measure `decreasing k`: a non-positive exponent is `1`
and a successor multiplies one more copy of `a`. `Pow` is total at every integer exponent — the
`nonpos` arm is `1` and the `succ` arm multiplies — so `Valuation(p, n, e)` states the exponent
without a guard, and `Count(xs, p, c)` reads a sequence's occurrences of `p` through `Card`.
`Pow_zero` and `Pow_succ` are ledger proofs by `eq_refl` over the definition's equations: the
kernel reduces `Pow(a, 0) = 1` and `Pow(a, k + 1) = a * Pow(a, k)` at a non-negative `k` by the two
arms. Both are stated over integers and integer arithmetic alone, and neither names a group. The
emission writes those equations as `@[simp]` theorems (`Pow_eq_nonpos`, `Pow_eq_succ_pos`,
`Pow_eq_succ`, `Pow_eq_zero`) because Lean's `termination_by` definition does not reduce by `rfl`;
the retirements `product_repeat_succ` and `product_equal` are exactly those equations replacing the
two former rules. `Pow_nonpos_at` states the non-positive arm, also by `eq_refl` over the `nonpos`
equation. `Div` in `std/int/division.ledger` and `Gcd` in `std/int/gcd.ledger` are the same measured
form, decreasing on the dividend and on the second argument and emitting the same four equation
theorems.
`Gcd_exponents` and `Lcm_exponents` are ledger proofs of the `Min`/`Max` corollaries: the gcd's
exponent is the lesser of the two, so the lesser power divides each input's power and `Divides_Pow`
names the multiple, and the lcm's is the greater, bounded above because the lcm divides every common
multiple. `Exponent_formula` in `std/int/factorization.ledger` is the finite-support reading of
`n = 2^v2 * 3^v3 * ...`, and it is a ledger proof: `Count_map_val` and `Count_map_transfer` are the
count law under a product, and `Existence_positive` returns a witness whose entries are positive.

#### Group powers

`std/algebra/power.ledger` defines the group power by the stated measure
`PowG(A, O, e, g, k)`: `e` at `k <= 0`, and at a successor the described value
`the(pval, pval in A && [PowG(A, O, e, g, m), g, pval] in O, {})`. `PowG(A, O, e, g, k)` is the
left-associated product of `k` copies of `g` under `O`, read inside the carrier `A`. The five laws
are ledger proofs and cite no Lean theorem: `PowG_zero` reduces, `PowG_nonpos` reads
`repeat_nonpos`, and `PowG_succ_eq`, `PowG_succ_mem_op` and `PowG_exp` read the measure equation and
the described operation under `Op_total`/functionality. None names a
group, a subgroup, a coset or a divisor. `PowG_step_eq`, `PowG_step_at` and `PowG_succ_at` are proved
here: `Op_total` names the unique product inside `A` and the step law reads it back, so a group step
is a ledger theorem and not a Lean import. `PowSeq(A, O, e, g, k)` is the power sequence
`[g^0, ..., g^(k-1)]`, a definition by the stated measure `k`: `nil` at a non-positive exponent and
`append(PowSeq(A, O, e, g, m), cons(PowG(A, O, e, g, m), nil))` at a successor, so entry `i` is
`PowG(A, O, e, g, i)`. `PowSeq_length` and `PowSeq_nth` are proved there by `Induction`, replacing
the retired rules `powers_length` and `powers_nth` of §2.4. `PowG_in_A` places every
non-negative power in the carrier, `PowG_add` is `g^k * g^j = g^(k+j)`, and `PowG_mul` carries
`g^d = e` to `g^(d*q) = e`; each is proved here, over the group's associativity and totality, so no
Lean import states a group fact.

`Order_of_element(A, O, e, g, m)` is the predicate the layer states: `m` positive, `m` copies of
`g` the identity, and no smaller positive exponent one. `PowG_pigeonhole` reads `Pigeonhole` at the
`n + 1` powers of `g`, turns the repeated pair into `g^(v-u) = e` with `PowG_add` and left
cancellation, and `Order_exists` derives the least exponent from `Order_le`, an induction over the
bound that keeps the carrier and the group bound inside the predicate. Every element of a finite
group therefore has an order.

`Powers(A, O, e, g, d)` is the set of powers at an exponent below the order, and
`Powers_subgroup` proves it is a subgroup: the exponents add, `Division` splits the sum as
`d * q + r`, and `PowG_add_mult` reads the remainder because `d` copies are the identity; the
inverse reads the complement `d - j` and cancels one factor. `Powers_distinct` reads the order's
minimality at the gap between two equal powers, `Powers_card_of` enumerates the subgroup by
`PowSeq`, and `Powers_card` states `Card(Seq (Set Int), Powers(A, O, e, g, d), d)`.

`Cyclic_generated` is the same set: `Powers_in_cyclic` inducts on the exponent with `Cyclic_step`
reading the generated subgroup's closure, `Cyclic_in_powers` reads its leastness at `Powers`, and
`Cyclic_eq_Powers` is the equality by `set_ext`. `Cyclic_card` carries the count across it, and
`Cyclic_order_divides` is `Divides(d, n)` at the subgroup `g` generates.

`Group_pow_order` closes the layer: `Left_cosets_card` reads `Card_subsets` at the carrier's
enumeration to count the left cosets of `Powers`, `Powers_lagrange` reads `Lagrange` at that
subgroup, and the quotient `n = d * q` with `PowG_mul` gives `PowG(A, O, e, g, n) = e`.

#### Fermat's little theorem

`std/int/fermat.ledger` reads that layer. `Nonzero_classes(p)` is the class set with the class of
zero removed, `Class_mul(p)` is class multiplication read off the triple's three indices, and
`Group_on`'s five conjuncts are proved over those definitions rather than assumed: `Op_total` and
`Op_assoc` rest on `Class_mul_agrees`, which is the representative-independence of the product,
`Op_identity` on `1 * a = a`, and `Op_inverse` on `Prime_imp_field`. The order is `p - 1`:
`Card_classes` counts the classes, and `Card_remove` drops the class of zero. `Group_pow_order` then
gives `PowG(Nonzero_classes(p), ..., Class(a, p), p - 1) = Class(1, p)`, and `PowG_class_bridge`
reads that power back as `Class(Pow(a, k), p)` by induction over the exponent, which is where
`Pow_zero`, `Pow_succ` and `Not_divides_pow` are used. `Fermat_unit` turns the identity into
`Congruent(Pow(a, p - 1), 1, p)` for a prime not dividing `a`, and `Fermat` splits `p | a` against
`!Divides(p, a)` and multiplies by `a` in the second branch. No group law, order law, coset law or
divisor law is imported for either congruence, and no statement of the theorem is assumed.

#### RSA

`std/int/rsa.ledger` reads `Fermat_unit` at `p` and `q`. `Exponent_congruent` turns
`Congruent(d * e, 1, k)` and `0 < d, e` into `d * e = 1 + (r - 1) * u` with `u >= 0`;
`Pow_mod_prime` splits on `r | a` and otherwise uses `Fermat_unit` at exponent
`r - 1`; `Prime_coprime` and the Bezout `Divides_product` turn the two prime
divisibilities into `p * q | a^(d*e) - a`; `Pow_mul` and `Congruent_pow_at`
transport `b ≡ a^e` through the `d`-th power; `n = p*q` and transitivity give
`Congruent(a, Pow(b,d), n)`. `Pow_mul` and `Pow_one` are proved in the file and
`Pow_add` and `Pow_exp` in `std/int/valuation.ledger`, each from `Pow_zero`/`Pow_succ`;
no RSA or CRT statement is imported.

#### Sequence induction

The principle is the declaration's, generic in the element sort: at the element sort `T` the
conclusion names, from `P(nil)` and `all a in S(T): all xs in Seq T: P(xs) => P(cons(a, xs))` it
concludes `all xs in Seq T: P(xs)`, where `S(T)` is `T`'s own set constant — `Z` for `Int`, `Rat`,
`Real`, `Complex`, `Any` and a carrier, `power_set(U)` for `Set U`, `Seq U` for `Seq U`. Those two
premises are `data_induction`'s givens for `Seq(A) = nil | cons(A, Seq(A))` instantiated at `T`: the
kernel registers the family (`kernel::datatype::sequence`), `Datatypes::application` reads
`Term::Nil` and `Term::Cons` as its two clauses, and `Datatypes::instance` reaches the declaration
from `Seq Int` as from `Seq(A)`, so the sort is one declaration at every element. The conclusion
binds over `Seq T` itself and not over a subset of it: `nil` and `cons` generate every sequence of a
sort and no proper subset of them, and `data_induction` reads the declaration's own sort, so a
conclusion over a comprehension names no declaration at all. It is the declaration read as its
initial algebra, the same item `data` trusts for `Tree(A)`, and the sequence now has no rule of its
own: `seq_induction` and `cons_inj` are retired (`rules` then 69 → 67; the later retirements and the
two additions take it to 38, `docs/plan/expressiveness-next3.md` §Final tally).

With the declaration, the structural laws of the sequence sort are lemmas or imports, not
axioms. `nth` is total on every `Seq T` through the caller's explicit fallback `d : T`: the kernel reduces
`nth(nil, i, d)` to `d`, `nth(cons(t, xs), 0, d)` to `t`, and `nth(cons(t, xs), n, d)` to
`nth(xs, n - 1, d)` for a literal `n > 0`, and keeps a `cons` at any other index as written. The
third argument is written at the element sort at every first-order sort, with no `Inhabited`
instance needed. The guarded
successor law `k in Range(length(xs)) => nth(cons(t, xs), k + 1, d) = nth(xs, k, d)`
is `Nth_succ` in `std/seq/mod.ledger`, proved there from the named theorem `nth_cons_succ`, which emits the
`List` recursion `List.getElem_cons_succ` under the same guard; the zero law
`0 = k => nth(cons(t, xs), k, d) = t` is `Nth_zero_guarded` there, proved from the named theorem
`nth_cons_zero`, which emits the guard's direction and the reduction `Ledger.seq_nth` already computes.

`data_inj` is what makes the sort free rather than merely inductive: it reads
`cons(a, xs) = cons(b, ys)` as `a = b && xs = ys`, so an equation of two spines is an equation of
their heads and their tails, one layer at a time. It is the one rule that inverts a constructor, and
it inverts an `=` and not a membership: `pair_out` and `comprehend_out` turn a membership into a
`some`, which is a witness no step identifies with a component in hand. `certify` emits it as the
prelude's `Ledger.seq_cons_injective`, which is `List.cons.injEq`, so Lean's own constructor law is
what is checked and the ledger states nothing Lean does not. What it does not give is the other
direction of the spine law: `nth(xs, i, d)` at a variable sequence is kept by the reducer, and a
symbolic index reads no entry, so a sequence cannot be read back field-wise from
`length(xs) = n` — the equation of two spines is the half of that law this kernel has, and a literal
index reads one entry at a time.

## 3. Deriving

| construct | cost | why it is safe |
| --- | --- | --- |
| `def f(x) = F` | none | a macro, over a statement or a set: unfolded before any comparison, so it adds no assumption; a body that mentions `f` is refused, and a name a `def` owns cannot also be a bound variable |
| `let F = ...` in a `proof` or a block | none | the same macro, scoped to the block that declares it: a set, an integer, or a statement, gone at that block's `end`, so it neither leaks into a later lemma nor shadows a name already in scope |
| `lemma L: give... prove... proof...` | one checked proof | checked against the rule list; every lemma is citable before it is checked, and the schedule refuses any declaration that reaches itself |
| `by L(...)` | the citation's premises | the cited statement is substituted and compared; the parameters are erased by substitution, and one citation may carry both premises and parameters — `Nonempty(5, P = P(n))` |

Two parameter kinds. `Param::Value` is a set or integer the caller supplies as a term.
`Param::Predicate{name, arity}` is a formula the caller supplies. Arity one means the argument has
one free variable the enclosing scope does not bind, and that variable is the hole the applied term
fills — this is what makes induction statable at all, `P` being a meta-level parameter. An argument
that names one such variable and another the scope binds is about the first: `all D: all C: all xs:`
fixes `D` and `C`, and the induction over `xs` asks for `P = ... D ... C ... xs ...`. An argument
whose every free variable the scope binds has no such choice to leave, and the sole variable it
names is its hole; only one variable can be, so two are refused. The hole is one decision for the
whole argument, taken once from the scope, and every site of the argument reads it as the term
applied there and every other name as itself — so a fixed name is the same term in the base case,
the step and the goal, and a site whose term names a fixed name is refused, since one statement
cannot hold two variables of one name. Arity zero means the argument is the statement itself, taken
whole, with the target's binders renamed if they would capture one of its names — this is what makes
the propositional rules statable: `Modus_tollens(P/0, Q/0)` is the form
`P => Q, !Q ⊢ !P`, cited as `Modus_tollens(P = E(0), Q = S(0))`.

A parameter of arity above one names its holes: the citation writes them after the statement, each as
the name against itself and in the order the parameter applies its arguments, so
`Graph(P = t = Tree_node(l, x, r), t = t, l = l, x = x, r = r)` reads `P` at `(t, l, x, r)`. The
form is the `name = value` shape every citation argument already writes, so the parser and the printer
read it as it stands, and the name is the whole of what the argument says: a value that is not that
name is refused, so nothing written is ignored. The order is written rather than read off the
statement because the parameter's arguments are positions and a free variable's first occurrence is a
spelling: a citation that reordered the holes would state the right set and be refused only by the
comparison, which names no order. A free variable that is no hole and that the scope does not bind is
refused, as arity one refuses the second candidate; a hole the statement does not carry and a hole
written twice are refused with their own messages. Arity zero and one are unchanged, and one hole may
still be left unnamed when the scope leaves exactly one candidate.

Order is free: a use site may come before the declaration it uses, so a file reads from the claim a
reader wants first and the machinery sits below it. The one name that is not free is a declaration's
own: a sort and its constructors are written where the `data` line stands, so a line above it that
names one is refused (§2.2). The checker establishes
declarations in dependency order, which a file never shows: it refuses a declaration that reaches
itself (`P refers to itself through another declaration`), and every declaration that depends on a
refused one (`C depends on a declaration that refers to itself`). Recursion is therefore refused
rather than analysed, and a citation cannot launder a proof that was never accepted.

Every construct here is the general case of one already in the language: `of_fn` writes an entry
per index where `cons` writes one entry, and `powers` names the iterate `repeat` cannot. `filter`
reads its entries by the formula the caller writes and drops the rest, so an empty selection is `nil`:
the edge case is the former's own reduction and the two membership laws, not a branch in a consumer. A
description is the third: `the(lv, P, d)` has one rule and no edge case of its own, since existence and
uniqueness are `the_intro`'s premise — a formula that holds at two values, or at none, is a premise
no step can supply rather than a case the term carries. The
edge cases belong to the construct's own definition — an empty count, an empty family — and never
to a branch in a consumer: a rule that carries a case for one term, a second spelling of a sort,
or an exception in the emitter is a defect of the construct, and the fix is the general form.

## 4. The library

The library is `std/main.ledger`, a crate root whose `mod` lines reach `std/logic`, `std/order`,
`std/rational`, `std/complex`, `std/real`, `std/seq`, `std/int`, `std/set`, `std/algebra` and
`std/data`; one test checks the root and every file
(`crates/cli/tests/tree.rs`, `the_library_tree_checks`).
A `symbol`, `predicate`, `opaque` or `import` may be declared in any file (see §2.5), which
`tests/machinery/std/mathlib/mod.ledger` and `tests/structure/std/mathlib/structural.ledger` pin.
`std/data/mod.ledger` reaches `std/data/tree.ledger`, `std/data/list.ledger`,
`std/data/nat.ledger`, `std/data/vec.ledger`, `std/data/id.ledger`, `std/data/eq.ledger`,
`std/data/seq.ledger`, `std/data/relation.ledger`, `std/data/described.ledger` and
`std/data/filter.ledger`: a `data` line
for each sort, the laws the library reads off one, the closure relations `Reachable` and
`Closure`, and the filter as a described term with its membership laws. `list.ledger` and `nat.ledger` have no `use` line, since neither cites another
file; `vec.ledger` reaches `nat.ledger`'s `Nat` and `Add` and declares the indexed `Vec(A, n)` and
`Fin(A, n)` families with their fibre induction, append, length, reverse, map, `Vec_vnil_member`
(`Vec_vnil in Vec(A, Nat_zero)`) and `Fin_of_nat` enumerations with `Fin_of_nat_zero`,
`Fin_of_nat_succ` and `Fin_of_nat_to_nat`, the value parameter `Tagged(x)` with its reader, and the
fibre alias `Vec3(A)`; `id.ledger` reaches `nat.ledger`'s `Nat` and declares the carrier-parameterised
equality family `Id(A, x, y)` with `Id_principle`, `Symm`, `Trans`, `Id_symm`, `Id_trans`,
`Id_subst` and the `let` statement `Id_let`; `eq.ledger` declares the carrier equality
`Eq(A, x : A, y : A)` with `Eq_principle`, `Symm`, `Trans`, `Eq_symm`, `Eq_trans`, `Eq_subst` and
the diagonal membership lemmas `Eq_refl_member`, `Eq_refl_member_set` and `Eq_some`; `tree.ledger` reaches `std/data/list.ledger`'s `List` and `Length` and `std/int/valuation.ledger`'s
`Max`, and `seq.ledger` reaches `std/int/modular.ledger`'s `Range` and `std/int/order.ledger`'s
`Nonneg`; `described.ledger` reaches `std/data/seq.ledger`'s `Nth`, `std/int/modular.ledger`'s
`Range` and `Range_in`, `std/logic/excluded_middle.ledger`'s `Excluded_middle`, and `std/seq`'s
`Range_nonneg_bound`, `nth_cons_ne` and `nth_cons_zero`.

`std/data/described.ledger` writes a description at `Seq (Set A)`, and it is not the only
module that writes one away from `Z`: `std/set/cardinality.ledger`'s `Removed(ys, n, d) :
Seq (Set Int)` is `the(xs, Removed_rel(ys, n, d, xs), nil)`. In `described.ledger`
`relation Filter(S : Set (Set A), xs : Seq (Set A), ys : Seq (Set A))` is
the filtered sequence as a relation of three columns — the set, and the two sequences at its element
sort `Set A` — with the empty clause, the kept head assuming `x in S`, and the dropped head
assuming `!(x in S)`, and `def Filtered(xs : Seq (Set A), S : Set (Set A)) : Seq (Set
A) = the(ys, Filter(S, xs, ys), nil)` is the term `the` names. The element is `Set A`, one set above the
sequence declaration's carrier, and not the carrier: the columns are a scheme, so this one copy
serves `Seq (Set Int)` at `A := Int` and `Seq (Set (Set Int))` at `A := Set Int`, and the element is
a set so one filter relation serves the set-valued sequence sorts, with the explicit fallback `nil`.
The set is a column and not a
relation parameter: a parameter is applied and a column holds a term, so a filter over a set a proof
binds is one description at that set. `Filter_total`, `Filter_nil`, `Filter_case` and `Filter_unique`
discharge the existence and uniqueness `the_intro` reads, each by `relation_induction` at whichever
sort the citation fixed, `Filter_described` states the relation at
the description, and `Filtered_nil`, `Filtered_keep` and `Filtered_drop` rewrite the description; the
two membership laws `Filter_in` and `Filter_out` are theorems in `std/data/filter.ledger`.
`std/data/seq.ledger`'s `def Filter(R/2, xs : Seq Int, ys : Seq Int)` is a defined predicate over an
arbitrary relation at `Seq Int`, the shape `std/data/list.ledger`'s `Map` has. A description is a term
former, so nothing here is a new form: the relation is §2.4's, `the` is §2.4's, and the module adds
no rule and no trusted item.
`std/data/tree.ledger` declares `data Tree(A) = leaf | node(Tree(A), A, Tree(A))`, defines `Size` by
structural recursion over both recursive fields, and proves `Tree_leaf_or_node`, every tree is the
leaf or a node of two trees and a payload, by `data_induction`; `std/data/list.ledger` declares
`data List(A) = nil | cons(A, List(A))`, defines `Length`, and proves `List_nil_or_cons` by
`data_induction`. Each of the two reads its definition's two equations with `eq_refl`: the arms are
what the left sides reduce to, so no lemma says what a definition means. `std/data/nat.ledger`
declares `data Nat = zero | succ(Nat)` and proves `Nat_zero_or_succ`, every nat is the zero or a
successor, by `data_induction`. `std/data/seq.ledger` binds the built-in sequence declaration's parameter with `carrier A`, defines
`Length`, `Append`, `Nth` and `Distinct` over `Seq(A)`, and proves its cases and its induction off
`data_induction`, whose sequence step emits the prelude's `Ledger.seq_principle`; no second
`data Seq` line stands beside the kernel's registration. A tree's
node carries a parameter's payload, so its principle quantifies a field no set names (§2.4); a nat's
carries none, so its principle is citable. The spine, `std/order/mod.ledger` and
`std/int/induction.ledger`:

| item | kind | derived from |
| --- | --- | --- |
| `Nonneg` | def (set) | — |
| `Subset(A, B)` | def | — |
| `Le(a, b)` | def | — |
| `Subset_refl(A)` | lemma | `all_intro`, `hypothesis` |
| `Subset_id(A)` | lemma | citation of `Subset_refl` |
| `Zero_lt_one`, `One_lt_two` | lemma | `arith` |
| `Le_zero_zero` | lemma | `eq_refl`, `or_intro_r` |
| `Nonneg_of_subset(P/1)` | lemma | `all_intro`, `comprehend_out`, `and_elim` |
| `Positive(P/1, l)` | lemma | `arith`, `not_intro`, `classical`, `all_elim` |
| `Zero(P/1, l)` | lemma | `eq_subst`, `not_elim` |

`std/int/induction.ledger` is the derivation the axiom `well_ordering` exists for: `lemma
Induction(P/1)` takes `P(0)` and `all n in Nonneg: P(n) => P(n + 1)`, and reaches
`all n in Nonneg: P(n)` in twenty-seven statements, and the three lemmas below it hold what a reader
may choose to skip: `Nonneg_of_subset` the six statements that turn `v in F` into
`0 < v || 0 = v`, and `Positive` and `Zero` the two branches of `0 < l || 0 = l`. A set parameter
would not unfold, so each states the comprehension shape it needs. The witness `k` and its two
projections are what the elimination hands over; `well_ordering` takes `k in F` itself, so no
nonemptiness statement is needed.

| the spine | what it establishes | where the detail sits |
| --- | --- | --- |
| `3. !!G by not_intro` … `27. G by classical(3)` | the goal, by refuting its refutation | — |
| `5. some n in Nonneg: !P(n) by duality(4)` | a counterexample exists | — |
| `10. k in F by comprehend_in(8, 9)` | one counterexample, named | — |
| `11. all v in F: 0 < v \|\| 0 = v by Nonneg_of_subset(P = !P(n))` | `F` sits inside `Nonneg` | `lemma Nonneg_of_subset` |
| `12. some b in F: … by well_ordering(10, 11) [F]` | a least counterexample exists | the axiom `well_ordering` |
| `22. false by or_elim(21)` | the split on `0 < l \|\| 0 = l` | `lemma Positive`, `lemma Zero` |

A reader who trusts `Positive` and `Zero` reads twenty-seven statements and stops. Anyone who does not
turns the page and finds the branch argument at the top of a lemma, with the hypothesis it assumed
promoted to a `given`.

`std/int/division.ledger` is division with remainder for an arbitrary divisor: `Division(a, b)` reaches
`some q in Z: some r in Z: (0 < r || 0 = r) && r < b && a = b * q + r` from `0 < b` alone, and
`Division_negative(a, b)` the same bound at `0 - b` from `b < 0`. The divisor is a variable, so every
polynomial step is `ring`'s — `a = b * q + m` to `a = b * (q + 1) + (m - b)`, and `(0 - b) * q` to
`b * (0 - q)` — while integrality stays `arith`'s, which supplies the two facts no ordered ring has:
`1 < c || 1 = c` from `0 < c`, and the predecessor `c < 0 - 1 || c = 0 - 1` from `c < 0`. Existence is
the textbook least nonnegative remainder: `S = {r in Nonneg: some c in Z: a = b * c + r}` holds an
element by the sign of `a` (`a` itself, or `a - b * a`, or `0`), `well_ordering` hands over its least
`m`, and `m - b` is the smaller element unless `m < b` — a cut `arith` decides because it reduces to
`b <= 0` and the given is `0 < b`. Uniqueness is `No_small_multiple`: a multiple of `b` lying between
`0 - b` and `b` is `0`, so `b * (q - q2) = r2 - r` with both ends inside that interval forces the two
remainders equal and the quotients with them. A negative divisor is the same theorem at `0 - b`:
`Division_negative` cites `Division` at `b = 0 - b` and rewrites the quotient, `Division_negative_unique`
cites `Division_unique` the same way. The audit line of each lemma names `arith` and `ring`, and those
of `Division` and `Division_negative` name `well_ordering` with them.

`std/int/gcd.ledger` is Bézout: `Gcd_is_a_combination` reaches `some d in Z: some m in Z: some n in
Z: (0 < d || 0 = d) && d = m * a + n * b && Is_gcd(a, b, d)` for every pair, so the gcd is an integer
linear combination and carries the universal property with it. `Combinations(a, b)` is the textbook
set of positive combinations, each element naming its own multipliers because the language has no
pairs; `well_ordering` picks its least `d`; `A_least_remainder` is `Division`'s remainder argument,
restated rather than cited from `std/int/division.ledger`, so the file carries its own copy; a `use`
would reach it, and the tree checks that.
`Least_combination_divides` cites it at each dividend, so the file carries it once; and
`Every_common_divisor_divides_the_least` substitutes the two divisibilities into
`d = m * a + n * b`, so that `d = c * (m * u + n * v)`. The polynomial steps are `ring`'s, and the
signs are `arith`'s —
`a < 0 || a = 0` from `!(0 < a)` — with the four witnesses of `Combinations_are_not_empty` written as
literal combinations, `a`, `(0 - 1) * a`, `b` and `(0 - 1) * b`, so each identity is `ring`'s alone.
The two-zero branch is its own case because the combination set is then empty and `well_ordering` has
no element to pick: `d = 0` divides both by the witness `0`, and the universal property follows from
its own antecedent. The audit line of `Gcd_is_a_combination` names `arith`, `ring` and
`well_ordering`, and no `given` premise.

`std/rational/mod.ledger` holds the same kind of facts for the rationals: the order facts and the
midpoint, and `std/rational/ring.ledger` the instance `Ring_on(Rat, Rat_add, Rat_mul, 0/1, 1/1)`, as
`std/int/ring.ledger` carries the integer one, `std/real/ring.ledger` the real one and
`std/complex/ring.ledger` the complex one. `Real` has no closed numeral in the surface, so the real
ring's zero and one are written `q - q` and `q - q + 1/1` at a parameter `q : Real`; the axioms hold
at that term for every `q`, so nothing is weakened. `Complex` has closed terms and needs no
parameter: its zero is `0/1 i`, the rational zero written before `i`, and its one is `i - i + 1/1`,
which is `0 + 1` because a literal at `Complex` is imaginary, so a bare `1/1` is a `Rat` term that no
element position takes and `i - i` is what pins the sort. One cancellation serves all four:
`IntegralDomain_cancel_left` at `(Z, Int_add, Int_mul)`, at `(Rat, Rat_add, Rat_mul)`, at
`(Real, Real_add, Real_mul)` and at `(Complex, Complex_add, Complex_mul)`. What the fourth instance
spends is `Complex_zero_product`'s step, which is `nlinarith`'s: the product law holds at `Complex`
because it needs no order, and a sign is the shape that sort refuses.

`std/seq/perm.ledger` defines `Perm` over `Count` and proves `Perm_refl`, `Perm_symm`, `Perm_trans`
and `Perm_eq`; with `std/seq/mod.ledger` and `std/int/factorization.ledger` the sequence base is the
five constants of §2.5, and no declaration of
`std/` is an axiom. The fixtures under `tests/machinery/std/trusted` show the shape: a
`symbol`, one lemma attributed to Lean, one attribution to a paper, and `Conclusion` composing them
by `modus_ponens` alone. Its audit line is the two imports and no `given` premise, so the kernel decides nothing and
supplies no premise there. What the line cannot
show is whether an attributed formula is the statement it cites — `verify` resolves the name, not
the meaning — which is the author's claim (§2.5, §10).

Transitive closure is the second derivation, and it needs no new rule: `power_set` and `&` are
already terms, so `^R = &{S in power_set(X x X): R <= S && S.S <= S}` is writable, given a definition
of the product and of relation composition. Both are `.ledger` files, not Rust.

## 5. Surface

```text
file          := decl*
decl          := "def" name params? "=" (formula | term)
               | "def" name params? ":" sort ("decreasing" measure)? "=" "match" name "with" arm+
                 -- a definition by structural recursion or a stated measure: one arm per constructor of the matched sort
               | "lemma" name params? ":" premise* "prove" ":" formula
                 ("proof" ":" proof | "source" ":" source)
               | "example" params? ":" premise* "prove" ":" formula
                 ("proof" ":" proof | "source" ":" source)
               | "axiom" name params? ":" formula   -- a statement taken as true, with no proof
               | "symbol" name ":" signature ("from" ":" source)?
               | "predicate" name (":" sort ("->" sort)*)? ("from" ":" source)?
                 -- every sort an argument; no result
               | "opaque" name ":" "Type" ("from" ":" source)?
               | "data" name params? "=" constructor ("|" constructor)*
                 ("from" " :" source)?  -- the name is a word: a keyword is a sort name here
               | "mod" name ";"
               | "use" path ";"
arm           := "|" name ("(" name ("," name)* ")")? "=>" term
source        := token                -- `<system>:<identifier>`, one token with exactly one colon
constructor   := name ("(" field ("," field)* ")")?   -- no parentheses is a constructor of no fields
field         := name ("(" name ("," name)* ")")?   -- the declared sort at its parameters, or a sort
               | name                 -- one of the declaration's parameters: the payload it carries
signature     := sort ("->" sort)*      -- the result last, the arguments before it
sort          := "Int" | "Rat" | "Real" | "Complex" | "Any" | name  -- a declared carrier
               | "Seq" ("(" sort ")")? | "Set" ("(" sort ")")?
path          := ("crate" | "self" | ("super" "::")+) ("::" name)+
proof         := let* step*
let           := "let" name params? "=" (formula | term)
params        := "(" (param ("," param)*)? ")"
param         := name (":" sort)? | name "/" decimal   -- its sort, or a predicate's 0 or 1
premise       := "given" decimal ":" formula
step          := decimal "." formula "by" justification blocks
blocks        := ("steps end")*      -- exactly as many as the rule reads
steps         := step*
justification := rule ("(" items ")")? ("[" term "]")*
               | "nlinarith" ("(" ref ("," ref)* ")")?     -- the one primitive a step writes in its own name
               | name "(" items ")"
items         := (ref | argument) ("," (ref | argument))*
argument      := name "=" formula | name "=" term
ref           := decimal | "given" decimal
formula       := disjunction ("=>" formula)?
disjunction   := conjunction ("||" conjunction)*
conjunction   := unary ("&&" unary)*
unary         := "!" unary | "all" name "in" term ":" formula
               | "some" name "in" term ":" formula
               | "let" name "=" term "in" formula | relation
relation      := "false" | "(" formula ")" | call
               | term ("=" | "<" | "in") term
call          := name "(" (term ("," term)*)? ")"
term          := product (("|" | "&" | "+" | "-") product)*
product       := atom ("*" atom)*
atom          := "{}" | "{" name "in" term ":" formula "}"
               | "power_set(" term ")" | "(" term ")" | "Z" | "Rat" | "Real" | "Complex" | "Any"
               | "Seq" ("(" sort ")")? | "nil" | "cons(" term "," term ")"
               | "product(" term ")" | "length(" term ")" | "nth(" term "," term "," term ")"
               | "append(" term "," term ")" | "[" (term ("," term)*)? "]"
               | "fold(" term "," term "," name "," name "," term ")"
               | "match" term "with" ("|" name ("(" name ("," name)* ")")? "=>" term)+
               | "let" name "=" term "in" term
               | ratio | "i" | ratio "i" | integer | name
               | call                 -- a `def` or a `symbol` applied, in term position
```

`call` is one production for two readings, and the name settles it: `zeta(w)` in term position is a
symbol's application (§2.2) and `P(w)` on a line is a statement — a parameter, an unfolded `def`, or
a `predicate` (§2.3). An argument keeps the reading its name has: a `def` over a term is that term,
so `t = F(a)` is the `F(a)` a term position writes, and a `def` over a statement is no argument for a
set.

A lemma's tail is one of the two clauses, never both and never neither. The `source` is one token,
`<system>:<identifier>`: the system a name, then a colon, then a non-empty identifier that holds no
second colon. One token is the whole rule, so a citation is greppable and checkable against the
system it names, and free prose after it does not parse. The clause may stand before or after
`prove:`.

An `example` is a lemma with no name: it is checked and certified like one, its generated name is
`example?<n>`, and no surface identifier can spell the `?`, so it cannot be cited or imported.
The audit prints that generated name where a lemma's name would stand.

An `axiom` is a lemma with no premises and no proof: it is registered before any proof is checked,
so a citation reaches it exactly as it reaches a lemma, and it declares no new rule. Its parameters
are a citation's arguments, as a proved lemma's are, which is what lets `Seq_induction` be stated
over a predicate parameter. Its statement is `axiom Name: <formula>`, and a proof that cites it rests
on it (§2.5).

A `def` with a result sort is a definition by structural recursion, and the sort is what tells it
from the macro: the arms are one per constructor of the sort the `match` reads, and each binds that
clause's fields in the declaration's order. An arm's body is a term *below* the union level, since
`|` is the arm separator as well as the set union, so a union written there takes parentheses.

A `data` declaration is a name, its sort parameters, and its constructors with their fields
(`data X(A) = c₀ | c₁(X(A), A)`). A field is the declared sort at the declaration's own parameters —
a recursive argument — one of those parameters — the payload it carries — a sort §2.2 already has
(`Z`, `Seq Int`, a set, a declared carrier, another declared sort), the declared sort under `Seq`
steps at any depth, or the declared sort under a declared container at any number of parameters
with any nonempty set of parameter positions carrying it and the rest first-order sorts; two or more
declarations whose fields cite one another are one mutual block (§2.4). A recursive field that writes
another name for the sort is refused at the declaration
(`step's field writes Deed(S) and the declared sort is Deed(A), so a recursive field is the declared
sort at the declaration's own parameters`), and a field of a parameter that carries arguments is
refused for the same reason. It parses, prints and round-trips like the other declarations, and the
replay registers it as a sort (`kernel/src/datatype.rs`) rather than replacing it with anything
(§2.4). The clause's sort name is read as a *word*, not as an identifier, so a keyword is a sort name
in that one position (`crates/parse/src/decl.rs`'s `declared_sort`): `data Seq(A) = nil | cons(A,
Seq(A))` parses and checks. What it does not buy is a recursion, since a *sort* position still reads
`Seq` as the built-in family, so that field is `Seq A` and `l : Seq` is no sort a `match` reads
(§2.4). A `mod`
name and a `use` path's components are the other places `data` is read as a name rather than as a
keyword, which is what makes `std/data/mod.ledger` reachable (`crates/parse/src/lexeme.rs`).

Three statements about the addressing, which is where a proof script is easy to get wrong:

- One counter runs over the whole lemma: the premises take `1..=k`, and every statement, at any
  depth, takes the next number. The number is written by the file and required to equal the counter,
  so the number a reference names and the number printed are one fact.
- `n` names statement `n`, wherever it sits. A statement is in scope inside the blocks that enclose
  it and in the blocks they enclose, and nowhere else, so a reference across sibling blocks is
  refused.
- Every line is `formula by rule`, a block's first line included, and a block that eliminates a fact
  names it on both lines: `6. ... by some_elim(5)` above, `7. k in Nonneg && !P(k) by witness(5)`
  below. Neither line has to be read through the other, and the two citations must agree.

## 6. Modules

`mod` and `use` say where the files are and what each one may name. They are the only declarations
that are not statements, so the replay never sees them. `check <file>` replays one file;
`check <main.ledger>` follows the root's `mod` and `use` and checks the tree, so a file's `use`
lines bind the names it may cite from another file. `certify` emits the target module's `import`
and qualifies the cited name.

```text
     …the proof…
mod order;
use crate::order::Nonneg;
```

The printer puts them last (`ast::render`), because a reader who stops early has come for the proof.
The parser accepts them anywhere.

| `mod name;` in `dir/x.ledger` | finds |
| --- | --- |
| the crate root `main.ledger` | `name.ledger` or `name/mod.ledger`, beside it |
| a module file `a/b.ledger` | `a/b/name.ledger` or `a/b/name/mod.ledger` |
| a directory module `a/mod.ledger` | `a/name.ledger` or `a/name/mod.ledger` |

`ledger structure <root>` prints the tree, one line per module, with what each imports under it:

```console
$ ledger structure tests/machinery/tree/main.ledger
crate = main.ledger
  Nonneg = crate::order::Nonneg
  Ring = crate::ring::Ring
crate::order = order.ledger
  Root = crate::Root
crate::ring = ring.ledger
  Divides = crate::order::integer::Divides
crate::order::integer = order/integer.ledger
  Nonneg = crate::order::Nonneg
```

A `use` path starts at `crate::`, `self::`, or `super::` (repeated for each step up), and ends at a
symbol its module declares. The last segment is the symbol; the rest is the module. A component is an
identifier, or the one keyword a path may name: `data` is a declaration keyword and a module
component at once, so `std/data/mod.ledger` and `crate::data::tree::Tree_leaf_or_node` are names the
language reads, and after `mod` or a `::` it names no declaration. The tree refuses
what cannot be a tree: a `mod` whose file is missing, a file no `mod` reaches, two files for one
module, a `use` that names nothing, one that walks above the root, and one that binds a name the file
already has.

`layout` is the crate that decides all of this, and it knows nothing else: it takes paths and the
names each file declares, and answers which module each file is and what each `use` names. No
parser, no checker, no files of its own.

`structure`, `report` and `verify` read a root through one walk (`structure::tree`), so a file one
verb reaches is a file every verb reaches.


## 7. Command line

| verb | does | exit |
| --- | --- | --- |
| `ledger check <files...> [--quiet]` | replay every declaration; a `main.ledger` is checked as a tree, any other file alone | `0` all checked, `1` a refusal, `2` unreadable or unparsable |
| `ledger check <files...> --audit` | replay, then print per lemma the primitives it stands on -- its own, every cited lemma's, and every import and `axiom` the citation chain reaches -- then `backend:`, naming the backends that accepted it (`check`), then `sorts:` with the sort the elaboration resolved for each parameter (`sorts: a: Int, b: Int, c: Int`; every variable inside a sort resolved, `?n` for one nothing pinned, one parenthesized tuple per distinct application of a predicate parameter, `()` at arity zero, `?` for a predicate parameter the lemma never applied), then the `given` premises it declares and the imports its chain reaches; a refused lemma prints `backend: nothing` and no sorts; per accepted carrier, print the trust its `from:` names as `audit opaque <name>: unbacked` or `backed: <source>`, and per `axiom` print `audit axiom <name>: unbacked`, with no line for either the replay refused | `0` all checked, `1` a refusal, `2` unreadable or unparsable |
| `ledger certify <files...> [--emit-lean <dir>] [--lean-root <dir>] [--audit] [--core]` | elaborate each declaration to Lean, resolve the `use` bindings and `from:` clauses, and run the kernel on the emitted tree; `--emit-lean` writes only, `--audit` prints `backend: check, certify`, `--core` is version two and refused | `0` the kernel accepts, `1` a refusal, `2` unreadable/unparsable or a pin the run cannot find |
| `ledger primitives [files...]` | print the primitive enum — id, kind, and the sorts each reads — then, for each file, every `symbol`, `predicate`, carrier, import and `axiom` it declares: a symbol or predicate with its signature as the sorts it reads, a carrier with its set constant and its own `opaque` kind, an import and an `axiom` with `nothing`; with `--certify`, the same list and the `unbacked`, `backed` (with the constant each abbreviates) and `attributed` counts | `0`, `2` unreadable or unparsable |
| `ledger structure <root>` | print the module tree under a crate root | `0`, `1` a tree that cannot be one, `2` unreadable or unparsable |
| `ledger report <root>` | print per file, per module and for the tree how many declarations are `proved` (a `proof:` block) and how many are `attributed`, the latter broken down by the system each `source:` names | `0`, `1` a tree that cannot be one, `2` unreadable or unparsable |
| `ledger verify <root> --lean <src>` | resolve every `source: lean:<Module>.<decl>` against the Lean sources under `<src>`: the module file must exist and contain a declaration of that name; print one line per unresolved citation, then `cited N, resolved M, unresolved K, not-checkable J` | `0` all citations resolved, `1` a tree that cannot be one or `K > 0`, `2` unreadable or unparsable |
| `ledger gen --lean <tree> --out <dir>` | write the tree `<tree>` implies: one file per Lean module under `<dir>/lean`, a `predicate` and an attributed import per `theorem`, `lemma` or `axiom`, and the `mod` wiring from `<dir>/main.ledger` | `0`, `1` a tree that cannot be one, `2` unreadable or unparsable |
| `ledger show <file>` | print the parsed declarations, `mod` and `use` last | `0`, `2` |
| `ledger rules` | print the rule list with the number of nested proofs each reads | `0` |

`ledger rules` is generated from `ast::Rule::ALL`, which is the only way a spelling becomes a rule
(`Rule::of_spelling`). Adding a rule in Rust is therefore visible in one line of that enum and in the
output of this verb. `ledger primitives` reads the primitive enum the same way, so the five
built-in primitives have one list and this verb prints it rather than restating it. A `symbol`, a
`predicate`, a carrier and an import are not in that enum — a file declares them — so `files` is
read and each is printed beside the enum, the import's id being the name it was declared under.

## 8. What the build refuses

Each of these is a refusal with a message, not a silent pass:

| input | refusal |
| --- | --- |
| a `def` that mentions itself | `R mentions itself` |
| a `def` with a predicate parameter | `a predicate parameter belongs to a lemma, not a macro` |
| a definition's parameter with no sort | `n has no sort, and a definition's parameter declares the sort it takes` |
| a recursive call on a term the arm builds, on the matched value, or on a field of another sort | `F's call `F(List_cons(x, xs))` is not on a field of List: `List_cons` is a term this arm builds, and cons's recursive field is xs` |
| a recursive call supplying fewer arguments than the definition takes | `Append takes 2 argument(s), and `Append(xs)` supplies 1` |
| another definition's name written where a term it applies to belongs | `G is a definition, so it is applied to its arguments and never named alone` |
| a definition with a predicate parameter | `Map is a predicate parameter, and a definition takes values` |
| a definition whose arms are not one per constructor | `Half matches on Nat and writes 1 arm(s), and the declaration has 2 clause(s)` |
| a definition whose arm is not at the result sort | `succ's arm is a Nat, and Half's result is Int` |
| a match term with an incomplete arm set | `match on Flag writes 1 arm(s), and the declaration has 2 clause(s)` |
| a match term with a duplicate constructor | `on is written twice, and one constructor of Flag is one arm` |
| a match term whose arms have different sorts | `match arms have one sort, and the arms are Int and Flag` |
| a match term over a sort that is no declared sort | `match reads Int, and Int is no declared sort` |
| a `let` variable read outside its body | `y is not in scope` |
| a `let` binding that shadows a parameter or enclosing binder | `x is in scope, and cannot also be bound`, `y is bound by `let y = 1`, and cannot also be bound` |
| a `let` whose bound term is ill sorted in the enclosing scope | `z is not in scope` |
| a predicate argument naming a number of holes its parameter does not take | `the argument for P names 2 holes, and the parameter takes 4` |
| a hole written twice in one argument | `the argument for P names `x` twice, and one hole is one variable` |
| a hole the argument does not leave free | `the argument for P names `x` as a hole, and it is not free in the statement` |
| a free variable of the argument that is no hole and that the scope does not bind | `the argument for P has free variables the scope does not bind and the holes do not name: `x`` |
| a step numbered out of order | `step n comes where step m belongs` |
| a `mod` whose file is missing | `finds neither` |
| a file no `mod` reaches | `no `mod` reaches this file` |
| two files for one module | `finds both` |
| a module component no `mod` line can name | `cannot be a `mod` name, so no `mod` line could reach it` |
| a `use` naming nothing, or walking above the root | `declares no X`, `walks above the crate root` |
| a header rule outside a block | `<rule> opens a block, and no block is here` |
| a block-owning step naming no fact, or two | `<rule> names the fact it eliminates, and this line names n` |
| the step and its opening line naming different facts | `the step eliminates `X`, and this line names `Y`` |
| a block-owning step of another rule naming a fact | `<rule> takes nothing but a block, and this line names n fact(s)` |
| a block whose first line names another rule | `the block opens on `<A>`, and this line says `<B>`` |
| a witness escaping its block | `the goal ... mentions the witness x` |
| a witness line naming no fresh variable, or two | `... must name exactly one fresh variable` |
| `arith` on a difference that keeps two variables | `arith does not decide ...` |
| `arith` on a premise that is not a constraint | `arith does not decide ...` |
| `ring` on a term that is not a polynomial over a number sort | `ring does not decide ...` |
| a product of two non-constant terms, in `arith` or `rat_arith` | `arith does not decide ...`, `rat_arith does not decide ...` |
| `<` between terms of sort `Complex` | `Complex` is not ordered |
| `<` between terms of sort `Any` | `Any is not a number` |
| `<` between terms of sort a declared carrier `G` | `Group is not a number` |
| `arith` or `rat_arith` on a constraint whose terms are of sort `Any` | `<rule> does not read Any: an opaque sort is for stating, not deciding` |
| `arith`, `rat_arith`, `ring` or `well_ordering` on constraints naming a declared carrier `G` | `<rule> does not read Group: an opaque sort is for stating, not deciding` |
| `arith` or `rat_arith` on constraints naming two variables | `<rule> does not decide ...` |
| `arith` or `rat_arith` on a constraint whose terms are of sort `Real` | `<rule> does not read Real: a real is the ring oracle's to decide` |
| `well_ordering` on a set whose element sort is not `Int` | `well_ordering reads Set<Int>, and {v in Real: 0 < v} is a Set<Real>` |
| a value written where a statement belongs | `<name> names a value, not a statement` |
| a declaration that reaches itself | `<name> refers to itself through another declaration` |
| a declaration depending on a refused one | `<name> depends on a declaration that refers to itself` |
| a statement mentioning a name out of scope | `<name> is not in scope` |
| a well-sortedness failure | `<sort> is not <sort>` |
| a `pair_set` whose operand is not a set | ``pair_set takes a set of first components, and `1` is Int``; ``pair_set takes a set of second components, and `1` is Int`` |
| a sort binding that would make `?n` its own part | `<variable> occurs in <sort>, and no binding makes a sort its own part` |
| a `cons` whose head and tail disagree on the element sort | `cons takes a tail of sequence Rat, and its tail is Seq<Real>` |
| a `let` naming something already named | `<name> is already a name, so it cannot be defined again` |
| a carrier naming an existing declaration or declared twice | `<name> is already a name, so it cannot be declared as a carrier` |
| a name a `def` owns used as a binder, parameter, or witness | `<name> names a definition and cannot also be bound` |
| a set `def` used as a statement | `<name> is a set, not a statement` |
| a `def` applied to the wrong number of arguments | `def f takes n arguments, not m` |
| a `symbol` applied at the wrong sort | `symbol zeta argument 1 has sort Int, and its signature says Complex` |
| a `symbol` applied to the wrong number of arguments | `symbol zeta takes n arguments, not m` |
| a `symbol` written where a statement belongs | `<name> is a symbol, and its application is a term, not a statement` |
| a symbol's name claimed as a binder, parameter, or witness | `<name> is a symbol, and cannot also be bound` |
| a `predicate` applied at the wrong sort | `predicate Short argument 1 has sort Int, and its signature says Complex` |
| a `predicate` applied to the wrong number of arguments | `predicate Short takes n arguments, not m` |
| a predicate's name claimed as a binder, parameter, or witness | `<name> is a predicate, and cannot also be bound` |
| a carrier's name claimed as a binder, parameter, or witness | `<name> is a declared carrier, and cannot also be bound` |
| a binder repeating a name a `given:` or `prove:` line binds | `<name> is in scope, and cannot also be bound` |
| a binder repeating a name an enclosing binder took | `<name> is bound by \`<binding>\`, and cannot also be bound` |
| a citation of a fact whose free name a block has bound since | `step <n> states \`<formula>\`, and the block that cites it binds <name> again` |
| a citation of a value parameter at a sort its declaration does not accept | `<name>'s parameter <p> is declared <s>, and the argument is <t>` |
| a narrowed argument the step or a premise reads at another sort | `a narrowed argument is read at <s>, so the step has to be at that sort, and it is <t>`; `... so premise <n> has to be at that sort, and it is <t>`; `... so the step has to be at that sort, and one it fills is <t>`; `... so the step has to be at that sort, and it names no comparison` |
| a `from:` under a system other than `lean` | `\`from: <source>\` names another system, and only \`lean\` is resolved` |
| a `from:` whose identifier names no module | `\`from: <source>\` names no module, so no artefact resolves it` |
| a `from:` naming a module the root has not built | `\`from: <source>\` names module <module>, and <dir> has not built it` |
| a lemma with both a `proof:` and a `source:`, in either order | `<name> carries both a proof and a source, and a lemma is one or the other` |
| a `nil` at an element sort no line pins | `` `nil` has no element sort pinned: `?n` is unsolved, and no name in scope is read at it... `` |
| a missing fallback in `nth` or `the` | `` `nth(xs, i, d)` takes a sequence, an index and an explicit fallback `d` ``; `` `the(x, F, d)` takes a variable, a formula and an explicit fallback `d` `` |
| a lemma with neither a `proof:` nor a `source:` | `a declaration was expected` |
| a lambda term or a parameter whose sort is a function `Int -> Int` | `a declaration was expected` |
| a term-family parameter `f/1` used in a term position | `f is not a set` |
| a function or relation bound by a quantifier and applied | `<name> is a <sort>, not a statement` |
| `funext` cited as a rule | `funext is not a lemma` |
| a `data` declaration with no constructor | `a datatype has a constructor` |
| a constructor field that writes two names where the declaration takes one, or a name where it takes none | `<c>'s field writes Deck(A, A) and the declared sort is Deck(A), so a recursive field is the declared sort at the declaration's own parameters` |
| a recursive field writing a name other than the declaration's parameter (`data_field_sort`, `data_two_instantiations`, `data_indexed_family`) | `<c>'s field writes <written> and the declared sort is <declared>, so a parameter varies between the declaration and its recursive field` |
| a constructor field that carries arguments where the sort is a parameter | `<c>'s field writes A(Int) and A is a parameter, which names a sort and takes no argument of its own` |
| a constructor term written above its declaration | `<c> comes before its declaration: `data X(A) = …` introduces it below this line` |
| a declared sort's name or a constructor's used as a binder or redefined | `<name> names a declaration and cannot also be bound` |
| a principle cited at a given count the sort does not declare | `Count declares 2 constructor(s), so its principle reads one given each, and this line cites 1` |
| a principle cited at a term rather than a statement | `data_induction takes a statement for P` |
| a principle over a sort a constructor field writes the declaration's parameter at | `<c>'s field writes A, and A is a sort parameter of <X>: a principle quantifies each field over the set its sort names, and a parameter names no set constant` |
| a `data` index that is not a term index (`data_index_sort`, `data_index_sort_sequence`, `data_index_set`) | `<X>'s index <n> is written at <sort>, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope` |
| an index constraint at a declared carrier with a numeral (`data_index_carrier`) | `<X>'s constraint `<n> = 0` writes 0, and the carrier index <B> has no constructors, arithmetic or numeral reading` |
| a declared data index sort applied to an unknown or malformed sort argument at the wrong arity (`data_index_sort_parameters` `Bag B`, `data_index_sort_argument` `Bag(Int, Int)`) | `<X>'s index <n> is written at <sort>, and an indexed family's index is an Int or a declared data sort applied to first-order sort arguments: a sort index (a family indexed by types) stays out of scope` |
| a `data` index written at a literal compound product sort (`data_index_product`, `Int * Rat`) | `<X>'s index <n> is written at <sort>, and an indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope` |
| an `Int` index constraint whose fresh variable cancels with zero coefficient (`data_index_undetermined`) | `<c>'s constraint `<n> = <term>` mentions <v>, which no field's index binds, so it does not determine the constructor's result index` |
| a non-affine constructor-introduced `Int` index constraint (`data_index_fresh_non_affine`) | `<c>'s constraint `<n> = <term>` is not affine, and an Int index constraint is affine over Int variables and numerals` |
| a constructor-introduced `Int` index term outside integer arithmetic (`data_index_fresh_outside`) | `<c>'s constraint `<n> = <term>` writes <term>, and an Int index constraint is integer arithmetic over Int variables and numerals` |
| a constructor-introduced index variable at a sort other than the index sort (`data_index_fresh_sort`) | `<X>'s constraint `<n> = <term>` introduces <v> at sort <S>, and the index sort is <I>: a constructor-introduced index variable is typed at the index sort` |
| a constructor-introduced index variable used at two sorts in one constraint (`data_index_fresh_inconsistent`) | `<X>'s constraint `<n> = <term>` uses <v> at both <S> and <T>: a constructor-introduced index variable has one sort` |
| a constructor-introduced index variable used at two different component sorts (`data_multi_fresh_sort`) | `<c>'s constraint `<m> = <term>` uses <v> at both <S> and <T>: a constructor-introduced index variable has one sort` |
| a non-affine `Int` component constraint (`data_multi_fresh_non_affine`) | `<c>'s constraint `<n> = <term>` is not affine, and an Int index constraint is affine over Int variables and numerals` |
| an `Int` component constraint whose fresh variable cancels (`data_multi_fresh_cancelling`) | `<c>'s constraint for component <n> mentions <v>, which no field's index binds, so it does not determine component <n>` |
| a declared-sort index constraint naming a constructor of another sort (`data_index_constraint_constructor`, `data_index_constraint_constructor_applied`) | `<X>'s constraint `<n> = <term>` names <c>, which constructs <Y>, and the index sort <S> is not <Y>: a declared-sort index compares constructors of its own sort` |
| a definition call in a declared-sort index constraint that leaves a non-constructor call (`data_definition_index_symbol`, `data_definition_index_symbolic`, `data_definition_index_arity`) | `<X>'s constraint `<n> = <term>` names <c>, which is no constructor of the index sort <S>: a declared-sort index compares constructors of its own sort` |
| a definition call in a declared-sort index constraint at another sort (`data_definition_index_constraint_sort`) | `<X>'s constraint `<n> = <term>` writes <term>, which is no constructor application at the index sort <S>: a declared-sort index compares constructors of its own sort` |
| a definition call in a computed field index whose normalized term has another sort (`data_definition_index_ill_sorted`) | `<c>'s field writes <sort> and its term <t> has sort <S>, and <F>'s term component <i> is <T>` |
| a numeral at a declared index sort with no numeral form (`index_numeral_no_form`) | `<n> is a numeral at the index sort <S>, and <S> has no numeral form: a numeral at a declared sort reads its nullary and unary recursive constructors` |
| a negative numeral at a declared index sort (`index_numeral_negative`) | `<n> is a negative numeral at the index sort <S>, and a numeral at <S> is nonnegative` |
| a cyclic sort alias (`alias_cycle_self`, `alias_cycle_mutual`) | `sort <S> is cyclic: <S> -> <S>` or `sort <A> is cyclic: <A> -> <B> -> <A>` |
| a sort alias applied at the wrong parameter count (`alias_arity`, `alias_arity_bare`) | `<name> takes <n> parameter(s), and this use supplies <m>` |
| a sort alias whose right-hand side names a constructor's term (`alias_rhs_not_sort`) | `sort <name>'s right-hand side is <sort>, and <c> is a constructor's term, not a sort` |
| a sort alias whose right-hand side names no sort or is no sort expression | `sort <name>'s right-hand side is <sort>, and no sort is declared by <name>: an alias names a sort`, or the parser's `a declaration was expected` |
| a recursive field whose index the constraint leaves out of the result index (`data_index_field_outside`) | `<c>'s recursive field is at index <v>, and its constraint `<n> = <term>` puts the result index outside that field's index` |
| a recursive field written at a compound index (`data_index_malformed`) | `<c>'s recursive field writes <sort>, and a recursive field is at a local index variable` |
| a multi-index constructor omitting an index component constraint (`data_multi_index_undetermined`) | `<c> writes no constraint for component <m>, so its result index component <m> is undetermined` |
| a multi-index recursive index tuple whose variable no component constraint determines (`data_multi_index_tuple`) | `<c>'s recursive field index tuple binds <v>, and its constraints do not mention it, so they do not determine component <m>` |
| a multi-index recursive field whose index tuple has the wrong arity (`data_multi_index_malformed`) | `<c>'s recursive field writes <sort>, and a recursive field is at a local index variable tuple of <n> component(s)` |
| a value-parameter value checked where another value of the parameter is required (`data_value_parameter_sort`) | `definition <f> argument <i> has sort <S>[<v>], and its signature says <S>[<w>]` |
| a leading value parameter followed by an index some constructor omits (`data_value_parameter_index_undetermined`, `data_multi_index_undetermined`) | `<c> writes no constraint for component <m>, so its result index component <m> is undetermined` |
| a value parameter whose sort expression names no sort or applies a declared sort at the wrong arity | `<X>'s value parameter <p> is written at <sort> and no sort is declared by <name>: a value parameter writes a sort`, or `<X>'s value parameter <p> is written at <sort> and <name> takes <n> parameter(s), which this value parameter supplies <m>` |
| a partial value-parameterized data or quotient sort application in a declaration position (`partial_valueparam_sorts`, `partial_quotient_sorts`) | `<name> is applied to <n> argument(s), and it takes <m>`, or `<c>'s field writes <sort> and <name> takes <n> parameter(s), which this field supplies <m>`, or `<data>'s value parameter <p> is written at <sort> and <name> takes <n> parameter(s), which this value parameter supplies <m>` |
| a mutual data block whose members state different sort-parameter lists (`mutual_data_sort_parameters`) | `<first> and <second> state different sort parameter lists, and a mutual data block states one sort parameter list` |
| a dependent field's index expression naming a variable no local index variable or declaration parameter binds (`data_telescope_unbound`, `data_telescope_computed_unbound`) | `<c>'s field writes <sort> and <v> is neither a local index variable of the constructor nor a declaration parameter, so <F>'s term component <i> is out of scope` |
| a dependent field's index expression at another sort than the target component (`data_telescope_sort`, `data_telescope_computed_sort`) | `<c>'s field writes <sort> and its term <v> has sort <S>, and <F>'s term component <i> is <T>` |
| a dependent field's index expression that is no term at the target component's index sort (`data_telescope_computed`, e.g. a constructor application of the wrong arity) | `<c>'s field writes <sort> and its term `<t>` is no term at <T>, <F>'s term component <i>` |
| a container field's occurrence at an index no field binds or the constraint leaves outside the result index (`data_container_index_undetermined`, `data_container_index_outside`) | `<c>'s recursive field is at index <v>, and its constraint `<n> = <term>` puts the result index outside that field's index` |
| a container field's element family at the wrong index sort (`data_container_index_sort`) | `<c>'s field writes <sort> and its term <v> has sort <S>, and <F>'s term component <i> is <T>` |
| a container field's computed index expression naming an unbound variable (`data_container_computed_unbound`) | `<c>'s field writes <sort> and <v> is neither a local index variable of the constructor nor a declaration parameter, so <F>'s term component <i> is out of scope` |
| a container field's computed index expression at the wrong index sort (`data_container_computed_sort`) | `<c>'s field writes <sort> and its term <t> has sort <S>, and <F>'s term component <i> is <T>` |
| a container field's computed index expression that is no term at the index sort (`data_container_computed_not_term`) | `<c>'s field writes <sort> and its term `<t>` is no term at <T>, <F>'s term component <i>` |
| a mutual indexed peer field whose constraint leaves its index out of the result index (`data_mutual_index_unresolved`) | `<c>'s recursive field is at index <v>, and its constraint `<n> = <term>` puts the result index outside that field's index` |
| a mutual block mixing an indexed and an unindexed family at an index no field binds (`data_mutual_index_mixed`) | `<c>'s field writes <sort> and <v> is neither a local index variable of the constructor nor a declaration parameter, so <F>'s term component <i> is out of scope` |
| a container-wrapped peer field in a mutual indexed block whose constraint leaves its index out of the result index (`data_mutual_container_unresolved`) | `<c>'s recursive field is at index <v>, and its constraint `<n> = <term>` puts the result index outside that field's index` |
| a container-wrapped peer field in a mutual indexed block at the wrong index sort (`data_mutual_container_sort`) | `<c>'s field writes Seq <F>(<args>, <v>) and its term <v> has sort <S>, and <F>'s term component <i> is <T>` |
| a fibre induction step not discharging the constructor's index constraint (`data_fibre_step`) | `the given for <c> is `<given>`, and the step says `<stated>`` |
| a match arm that does not refine the fibre index (`match_index_refinement`, `head_int_positive_index`, `dependent_pair_indices`) | `the <c> arm of match on <X> has sort <arm>, and <f>'s result is <result>: the constructor's index constraint is <constraint>, so the arm does not refine the fibre index` |
| an `absurd` arm whose index constraint does not contradict the scrutinee's index (`head_int_not_absurd`) | `the <c> arm of match on <X> writes an absurd body, and the arm's index constraint <constraint> does not contradict the scrutinee's index <index> by the index sort's apartness` |
| `absurd` written outside a match arm (`absurd_outside_arm`) | `absurd is the body of an unreachable match arm, and it stands nowhere else` |
| a dependent-pair match whose two indices differ (`dependent_pair_indices`, `dependent_pair_int`) | `the <c> arm of match on <X> has sort <arm>, and <f>'s result is <result>: the constructor's index constraint is <constraint>, so the arm does not refine the fibre index` |
| `data_inj` at two constructors, `data_disjoint` at one, or either at a term that is no constructor application | `<c> and <d> are two constructors of <X>, and `data_disjoint` is the rule that reads two` |
| a citation whose arguments fix no sort for a carrier its signature names | `<lemma> is declared over `<A>`, and no argument of this citation fixes it: write the argument whose sort is <A>'s` |
| an argument whose sort contradicts the carrier an earlier argument fixed | `<lemma>'s parameter <p> is declared <sort>, and the argument is <sort>` |
| a `relation_induction` given written at the declaration's own sorts | `the given for <name>'s clause <i> is <the given the rule built>, and the step says <the given the line states>` |
| a mutual relation clause assuming a relation not as an application (`mutual_relation_negative`) | `<name>'s clause <clause> assumes `<premise>`, and a relation recurs only as a premise of its own or a mutual relation's application` |
| a one-way relation reference outside a mutual block (`mutual_relation_forward`) | `<name>'s clause <clause> assumes `<premise>`, and a relation recurs only as a premise of its own application` |
| a clause whose peer relation application has the wrong tuple arity (`mutual_relation_peer_arity`) | `<relation>'s clause <clause> applies it to <n> argument(s), and its tuple is <m>` |
| `relation_induction` on a block with different member relation parameter lists (`mutual_relation_induction_parameters`) | `<first> and <second> state different relation parameter lists, and relation_induction eliminates a block whose relations state one relation parameter list` |
| a quotient whose base mentions an open sort parameter not in its parameter list (`quotient_base_parameter`) | `<q>'s base <sort> writes <parameter>, and <parameter> is no parameter of <q>: a quotient base's open parameters are written before the semicolon` |
| a quotient whose malformed base applies a declared sort at the wrong parameter count (`quotient_base_malformed`) | `<q>'s base <sort> applies <name> to <n> sort argument(s), and <name> takes <m>` |
| a quotient sort applied at the wrong parameter count (`quotient_sort_arity`) | `<q> is applied to <n> argument(s), and it takes <m>` |
| a quotient whose base value parameter is not bound before the semicolon (`quotient_valueparam_unbound`) | `<q>'s base <sort> writes <name>: <name> is not in scope` |
| a quotient whose base value parameter is written at another sort (`quotient_valueparam_sort`) | `<q>'s base <sort> writes <name> at <sort>, and <base>'s parameter <name> is written at <sort>` |
| a quotient relation whose column is at another sort than the base (`quotient_base_column`) | `<rel>'s column <column> is <sort>, and a quotient relation's column <i> is written at <base>` |
| an indexed relation column whose index names no earlier column (`relation_index_undetermined`) | `<r>'s column <c> is written at <sort>, whose index `<t>` names <v>, and <v> is no earlier column of <r>: an indexed column's index is one of the relation's own columns` |
| a relation clause whose indexed column value has another index (`relation_index_wrong`) | `<r>'s clause <c> closes at `<value>`, which is <sort>, and its column <col> is written at <sort>: the value's index does not match the clause's index` |
| a `fold` over a sort that is neither a sequence nor a declared container | `fold reads <sort>, and <sort> is no declared container: a fold folds a sequence or a declared sort with one base constructor and one payload constructor` |
| a `fold` whose identity and step have different sorts | `fold takes an identity at <sort> and a step at <sort>, and a fold's two arms have one sort` |
| a mutual call not descending a matched field | ``<f>'s mutual call `<g>(<arg>)` is not on a field of <S>: a mutual call descends <g>'s matched field, and <arg> is not one; <c>'s recursive field is <field>`` |
| a mutual peer call that keeps or increases the shared measure | ``<f>'s call `<g>(<args>)` does not decrease the measure `<m>`: …`` |
| a mutual block member stating no measure | ``<f> states no decreasing measure in a mutual block whose <g> states `<m>`, and a mutual block states one shared measure`` |
| a mutual block member stating a different measure | ``<f> states the decreasing measure `<m2>` in a mutual block whose <g> states `<m>`, and a mutual block states one shared measure`` |
| a measure into a declared sort naming no definition of that sort | ``<f>'s measure `<M>(t)` names `<M>`, and `<M>` is a <kind>: a measure into a declared sort is a definition of that sort into `Z`, whose equations the kernel unfolds`` |
| a measure call the equations cannot put below the arm's size | ``<f>'s call `<f>(r)` does not decrease the measure `<M>(t)`: the kernel unfolds `<M>` at the call and at the arm, reads the sizes its equations leave as the arithmetic's own variables, and cannot prove that `<M>(r)` is below `<M>(l)` from the nonnegativity of every one of them and the facts the arm assumes`` |
| a measure call whose argument the size definition's equations do not decide | ``<f>'s call `<f>(u, l)` reads `<M>(u)`, and `<M>`'s equations do not decide the form of `u`: it is no field the arm binds and no term the arm builds`` |
| a size arm whose nonnegativity does not follow from the unfolded equations | ``the kernel cannot prove the body nonnegative from the equations it unfolds and the nonnegativity of its recursive calls: the missing fact is `<fact>` `` |

A comprehension is entered and left only by `comprehend_in` and `comprehend_out`, and membership in
`{}` is the membership of `Empty_set = {e in Set({}): false}`, so it yields `false` through those same
two rules — `empty_elim` is the named theorem that states it, not a rule: no rewrite happens behind
the user's back, so the
`t in {x in a: F}` the file writes is the `t in {x in a: F}` the checker compares. The five set term
formers are comprehensions too, so they are entered and left by those same two rules and by nothing
else: `power_set(A)`, `A | B`, `s_union(S)`, `pair_set(A, B)` and `{}` unfold to `Power_set`/`Union`/
`S_union`/`Pair_set`/`Empty_set` of `std/set/terms.ledger`, and the facts their rules used to state are the
named theorems `power_set_in`/`power_set_out`, `union_in`/`union_out`, `s_union_in`/`s_union_out`,
`pair_in`/`pair_out` and `empty_elim` in that file, cited like any lemma. `z_in` reaches the power set of a set
constant and no other: a member of a member is the family union's member, so the empty family holds
none and a family of one holds that member, both by `set_ext` and neither by a case of the term.

## 9. Checks

`cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D warnings`,
`cargo nextest run --test-threads 50`, then `ax comments .` and `ax gate`.

`ax` holds the comment budget at three lines per element. The budget is why no rule is explained in
prose: a rule is carried by the closed `Rule` enum (the compiler refuses an unnamed one), by
`well_sorted` (the type refuses an ill-sorted statement), and by the tests below. The one exception
is the external facts — winnow's and clap's behaviour — which carry a citation line.

Tests are classes, in files named after the question they answer:

| file | what it holds | expected |
| --- | --- | --- |
| `crates/cli/tests/notes.rs` | one fixture per subsection of the two notes, under `tests/notes/` | every fixture exits `0`, and `the_logic_notes_state_the_rules_of_inference` pins the five logic fixtures |
| `crates/cli/tests/machinery.rs` | names, scoping, order, and definitions, under `tests/machinery/` | every fixture exits `0` |
| `crates/cli/tests/audit.rs` | what `check --audit` prints: the primitives a lemma stands on, its `given` premises, its imports by system, and the sorts the elaboration resolved for its parameters, over `tests/machinery/`, `tests/structure/` and the library | every accepted lemma names what it stands on, `Cancel`'s three parameters print `Int`, a predicate parameter prints the sorts it was applied at, once per distinct application and none of another parameter's, `?` where the lemma applied it nowhere, a sort a later use pinned prints the pinned one, a refused lemma prints no sort, a `Set` or `Seq` parameter prints the element sort the body pinned, and the same signature retargeted at `Rat` in a scratch copy of the library prints `Rat` |
| `crates/cli/tests/instantiation.rs` | one declaration written over `carrier A` and cited at two sorts, under `tests/generic/instantiations.ledger`; two carriers (free `carrier C`/`carrier D` and `data Pair2(A, B)`'s parameters) cited at swapped pairs under `tests/generic/two_carriers.ledger`; and the library's own `Length_append` cited at `Seq (Set Int)` and `Seq (Set (Set Int))` under `tests/generic/length_two_sorts.ledger` | both citations check, the reachable refusals are pinned in `tests/refusals/` (including an undetermined and a contradictory second carrier), `certify --emit-lean` writes the callee once over `{α : Type}` and once over `{α0 α1 : Type}`, and the length law is one `data/seq.lean` theorem applied at each caller's element sort |
| `crates/cli/tests/refusals.rs` | one file per refusal, under `tests/refusals/` | every fixture exits `1`, and `each_refusal_names_its_reason` pins the message |
| `crates/cli/tests/certify.rs` | one accepted use and one false shape per rule in the §2.4 shape table and per rule-less primitive, plus the one-sort gate, under `tests/shape/` | the accepted file certifies under the pin, `every_shape_rule_refuses_a_false_shape` pins the kernel's refusal, and a predicate parameter applied at two sorts audits both tuples under `backend: check` while `certify` refuses the file |
| `crates/cli/tests/primitives.rs` | the trusted base as data: the enum, and the two design tables | the enum is five ids with no symbol among them, a file's symbols, predicates and carriers are printed beside it, and §2.5 and §10 are the enum |
| `crates/cli/tests/sorts.rs` | §2.1's sort table, against `ast::sort::ROWS` | the table's sorts are the rows and the four derived ones, and its ordering wording is the row's `ordered` |
| `crates/cli/tests/structure.rs` | a module tree, a dangling `mod`, an orphan file, a root named without a directory | exit `0`, then `1`, then `1`, then `0` |
| `crates/modules/src/tests.rs` | the tree as data: paths and names, no files | eleven cases |
| `crates/parse/tests/keywords.rs` | `i` as a literal and not as a name | a declaration binding `i` does not parse, `i` prints as `1/1 i`, and no row's constant word is a name |
| `crates/parse/tests/roundtrip.rs` | every `.ledger` the tree holds | the printed form is stable and parses |
| `crates/parse/tests/sort_constant.rs` | each sort's set constant, as a quantifier's domain | every row's constant parses to that row's term, `Z` is `Int`'s constant and the sort's own name is none, and the three forms take the constant they derive |

The three directory tests walk their tree instead of listing it, so a new fixture is covered by
putting it in the right directory.
## 10. Soundness

The claim the build supports is narrow and checkable: **a rule's function takes premises and a
statement and accepts only what follows from them**, and the replay hands it nothing else. That is
what `kernel/rules/` makes true by construction — no context of the replay, no mutable state — and
what the refusals fixtures keep true in practice.

Soundness rests on four things, each of which can be argued but none of which is proved here:

- each rule accepts only its inference, which `kernel/rules/*` makes true by construction, one
  function per rule;
- a rule that decides a declared sort reads the declaration and the citation as written
  (§2.4): `data_inj`, `data_disjoint` and `data_induction` rest on the one statement *a
  declared inductive sort is its initial algebra*, and on nothing about an encoding of it;
- `well_sorted` refuses an ill-sorted statement, so no rule is ever asked about a set as if it were
  an integer (`kernel/sort.rs`, `kernel/env.rs`);
- a rule that reads a term's or a formula's shape relies only on the sort `well_sorted` fixed for
  it, as the §2.4 shape table states one row at a time;
- every primitive id below is trusted, and a proof that cites one is worth exactly that much.

A declared carrier is the one place a structural fact enters, and the contract is one sentence: Lean
supplies the type and the laws, ledger proves their first-order consequences. The laws are
`source:`-attributed (§2.5), the carrier's `from:` names the Lean type, and the kernel replays only
the first-order steps. Nothing makes `∀ α`, a quotient, `funext` or a typeclass statable: a carrier
is one unanalysed sort, not a type theory.

The primitive table is the audit's built-in primitives, and it is the enum of §2.5 with one row per
id and no others. A test pins the two together — a row without an id and an id without a row both
fail — so the correspondence is a test, not care on the next edit.

| id | kind | what is trusted, and where |
| --- | --- | --- |
| `arith` | `decision` | a constraint on one integer is decided exactly: the interval is an over-approximation never a clamp, every coefficient is checked so a step that would overflow is refused rather than wrapped, and a constraint naming another variable is refused (`kernel/linear.rs`, `kernel/arith.rs`, `kernel/rules/arithmetic.rs`) |
| `rat_arith` | `decision` | the same solver over one rational, and over `Complex` an equation on each coordinate and nothing else (`kernel/rational.rs`, `kernel/rules/arithmetic.rs`) |
| `ring` | `decision` | normalization over monomials, the products of the premises' nonnegative halves, and Fourier–Motzkin over exact rationals at `Int`, `Rat`, `Real` and at `Complex` for equalities, with every cap and every overflow refusing rather than clamping (`kernel/src/ring.rs`, `kernel/src/rules/arithmetic.rs`); a step whose goal compares at `Complex` is emitted as `Complex.ext`'s two coordinates, each decided by `linarith`, because `nlinarith` has no `ℂ` instance (`crates/certify/src/emit/arith.rs`) |
| `nlinarith` | `decision` | a Rust fragment over two shapes at `Int`, `Rat`, `Real` and `Complex` — a product equal to zero with a factor stated not zero, and a product whose sign its factors fix — which pre-filters and never decides alone (`kernel/src/nlinarith.rs`, `kernel/src/check.rs`); it reads one sort and a shape that sort can state, so a step whose formulas compare at two sorts, or states a sign at `Complex`, is refused (`kernel::nlinarith::gate`); the authority is the certificate `certify` writes from the derivation the fragment read, one sign lemma per factor or the product law at the premise's own product, with the elaboration's casts and the ledger's `0/1` pushed down to the literal `0` the lemmas read, which Lean's kernel checks at the release gate (`crates/certify/src/emit/arith.rs`) |
| `well_ordering` | `axiom` | a subset of `Z>=0` with an element has a least one; taken as true, not derived (`kernel/rules/order.rs`) |

`ledger primitives <files...>` prints more than that table, and the difference is the point: a
`symbol`, a `predicate`, a carrier, an `imported` and an `axiom` are kinds a file supplies and not
ids of the built-in list, so the verb prints them only when a file supplies them, and the table keeps
its five rows. An audit line names an import, because a citation reaches it exactly as it reaches a
lemma: `stood_on` walks the chain and the import's id is the name it was declared under. It names an
`axiom` the same way, under the name it was declared with, and prints that axiom's own line as
`audit axiom <name>: unbacked`. It names a carrier too, since a declared sort rests on the Lean type
its `from:` names: `audit opaque Group: backed: lean:Algebra.Group`, or `unbacked` for one that
names no type. An audit line never names a symbol or
a predicate, because no rule reads either: what a lemma that applies `zeta` assumes is that
`zeta` denotes a function of its signature, and what one that states `Short(s)` assumes is that
`Short` denotes a relation — both checked as a sort (§2.2, §2.3), and trusted by their kind (§2.5).

An import's shape is settled, its fidelity is not. The kernel checks the shape: the source is one
`<system>:<identifier>` token, the lemma's kind is `imported`, and the statement is well sorted.
The kernel never reads the cited declaration. `ledger verify <root> --lean <src>` checks resolution:
every `source: lean:<Module>.<decl>` must name a module file that exists and a declaration of that
name in it, and its line `cited N, resolved M, unresolved K, not-checkable J` counts what did, exit
1 when `K > 0`, a source naming another system being `not-checkable` rather than resolved. `verify`
proves an entry resolves; it never proves the index complete: a declaration the scanner does not see
is neither emitted nor skipped, so a scanner that under-counts is invisible to `verify` and is caught
only by a counted fixture. What makes the index complete in practice is that `emitted + skipped`
reconciles with an independent count of declaration heads — the fixture's figures rather than a
guarantee. It does not check fidelity: that the ledger formula means what the Lean declaration
states, a predicate's application such as `Short(i)` included, is the author's claim and the one
thing in this design a reader must verify outside the tree. A generated citation is a fact about
two things the generator read, the file's path and the declaration line, and about nothing else:
`verify` catches the module path that does not exist and the name taken from another line, and no
verb compares the two statements, so a `ledger gen` tree is a claim to be read against the Lean
tree, not a proof about it.

Six defects found by asking this question, each fixed with a fixture to keep it fixed:

- a `let` named like the variable an `intro` line introduced, so the generalization was of a constant
  (`x names a definition and cannot also be bound`);
- arithmetic overflow, and the negation of `i64::MIN`, which panicked in a debug build and would have
  wrapped in a release one (`arith does not decide`); a zero coefficient, which divided by zero and
  panicked, now decides (`A_zero_product_is_zero`);
- a zero-argument predicate instantiated with an open formula, which required renaming to stay
  sound; it is now refused (`must be a statement with no free variables`).
- the linear solver discarded the name of the one variable it decides about, so `x = 0` proved
  `y = 0`; the axis is the goal's, and a constraint on another variable is refused
  (`arith does not decide`).
- the complex reading gave a variable's two coordinates one name, so the false `z = 1/1 i` followed
  from `z * i = 1/1 i`; each coordinate is its own unknown, and that step is refused
  (`rat_arith does not decide`).
- `Formula::rename` renamed the binders and left the terms under them alone, so the instance it
  built named `v` under a binder now called `v?0`; every term occurrence is walked, and a
  comprehension's binder by the same two rules (`tests/refusals/capture.ledger`).

What is *not* here: a formal semantics and a soundness proof, an independent checker, any
argument that the semantics matches the mathematics one has in mind, and any proof of a primitive:
a `decision` is trusted to accept only what follows from the premises it reads, and to refuse rather
than guess, while `well_ordering` is trusted without argument at all. `ledger` says "this follows
from these by these rules and these primitives", which is a smaller claim than "this is true", and
`ledger check --audit` prints that second list. A lemma whose audit names no primitive is not thereby
unassuming: the line lists the `given` premises it rests on, and a citation carries the cited lemma's
primitives with it, so only a lemma with no primitive anywhere in its citation chain and no premise of
its own prints `nothing`.

### 10.1 Direction

A proof runs one way, and the shape says so rather than a rule:

| what would read backwards | why it cannot happen |
| --- | --- |
| a step citing a later step, or itself | references resolve in a map written only after a step is checked (`Frame::visible`), so `1. Q by hypothesis(2)` and `1. Q by hypothesis(1)` are `not in scope` |
| a step citing a sibling block | each block gets a copy of its parent's map, so one `or_elim` branch cannot see the other (`step 4 is not in scope`) |
| a rule granting a fact | every rule takes `frame: &Frame`; the only writer is the replay, and it writes after the justification checks out |
| a block assuming what it concludes | the enclosing rule fixes the assumption from its own statement and refuses any other (`what the block assumes is `P`, and the step says `Q``) |
| a statement named into existence | a `def` is a macro, unfolded before comparison: `let H = 0 = 1` then `1. H by eq_refl` is `eq_refl states `t = t` for one term `t`` |
| a declaration reaching itself, directly or through others | the schedule refuses every declaration on a cycle, and everything that depends on one |

A block is the one place a line states something unproved — its opening — and that line is not free:
it must state exactly the assumption the enclosing rule expects, and the block must end at exactly
the line that rule concludes. Nesting therefore reads as scoping, not as reasoning backwards. The
fixtures that try each row are `tests/refusals/{forward_ref,self_ref,sibling,wrong_assumption,named_fact,cycle}.ledger`.
