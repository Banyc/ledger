# Product sorts: relations across two sorts

`Pair(A, a, b)` requires both components in one set `A`, so no relation crosses a sort
boundary. The ring homomorphism `Z -> Rat` that sends `n` to `n/1`, a homomorphism
between two declared carriers, and the class map `Int -> Set Int` are all unstatable,
and `std/set/function.ledger` records the gap: a mixed-sort pair would need a sum sort,
and the language has none.

A product sort is the third sort constructor beside `Set` and `Seq`. `A * B` is one
sort whose elements are pairs, `pair(a, b)` builds one, and `pair_set(A, B)` is the set
of them. A relation over two sorts is then `R : Set (A * B)`: homogeneous in the
product, mixed in its components, so a set still has exactly one element sort — the
invariant `well_sorted` unifies an oracle's operands against, and the reason `arith`
cannot be turned into a set-theoretic fallacy.

The cost is two rules, one to enter the product set and one to leave it, which is the
pair every set former in `kernel/src/rules/sets.rs` already carries: `power_set_in` and
`power_set_out`, `union_in` and `union_out`, `s_union_in` and `s_union_out`,
`comprehend_in` and `comprehend_out`. The count goes from fifty-seven to fifty-nine.

## Decisions

- `A * B` is a sort, nesting to the right and parenthesized where a right operand is a
  product. It is not a number, so `<` refuses it and the three oracles refuse it
  through the `is_number` check they already ask; no refusal is spelled for it.
- `pair(a, b)` is the term of sort `A * B`. `pair_set(A, B)` is the set of pairs, of
  sort `Set (A * B)`, and it takes two sets of any element sorts as `power_set` takes
  any set, so `pair_set(D, C)` is the relation a functional-on statement reads.
- `2 * 3` in term position stays multiplication: a sort is written only in a parameter
  declaration, a signature, and inside `Seq(...)` and `Set(...)`, so the two readings
  never meet.
- `pair_in`: `a in A`, `b in B` gives `pair(a, b) in pair_set(A, B)`.
- `pair_out`: `t in pair_set(A, B)` gives `some a in A: some b in B: t = pair(a, b)`.
  The two read the term's shape and rely only on the sort `well_sorted` fixed for it,
  as the shape table of `docs/shape.md` §2.4 states one row at a time.
- `z_in` reaches the product's constant by the arm it already has, because
  `ast::sort::constant` derives `pair_set` from the sort's own form as it derives
  `power_set` from `Set T`: `t in pair_set(Z, Rat)` for a term of sort `Int * Rat`
  follows from the sort alone, with no premise. It reaches a product constant and not
  an arbitrary `pair_set(D, C)`, exactly as it reaches `power_set(Z)` and not
  `power_set(D)`; a subset is `pair_in`'s and `pair_out`'s.
- No projection terms. A component is read through `pair_out`'s `some` elimination,
  which is how `std/set` reads a component of a relation today. A `first`/`second`
  former would need two more rules: a reduction that fired at `pair(a, b)` deletes the
  occurrence `eq_subst` needs, and `nth_cons_zero` is the same shape in the sequence
  base — the reducer reads the literal, and the symbolic read is a rule.
- Nothing reduces. `pair(a, b)`'s whole reading is `pair_in`, `pair_out` and `z_in`.
- `inhabited(A * B)` is "both are", so `nth(nil, i)` at `Seq (Int * Rat)` reads the
  pair of the defaults and `Seq (Any * Int)` refuses for the reason `Any` refuses
  today. `rank` is none and `has_real` is either side.
- A pair binds nothing, so `rename`, substitution and `eq_subst` gain a structural arm
  and no capture rule.
- `certify` writes the sort as `α × β`, `pair(a, b)` as `Prod.mk a b`, `pair_set(A, B)`
  as `A ×ˢ B`, and `pair_in` as `Set.mk_mem_prod` over the two membership premises.
  The pin imports Mathlib, so no definition stands beside them.

## 1. The sort

```
sort := ... | sort "*" sort
```

`SortName::Product(Box<SortName>, Box<SortName>)` in `crates/ast/src/decl.rs` and
`Sort::Product` in `crates/kernel/src/sort.rs`, each with the arm every walk needs:
`Display` (`Int * Rat`, parenthesizing a product right operand), `sort_of_name`,
`Sorts::find`, `Sorts::settle`, `Sorts::unify` (`(Product(a, b), Product(c, d))` unifies
the pairs in order), `Sort::has_real`, `Sort::rank` (none), `Sort::inhabited` (both),
`Sort::row` (none) and `ast::sort::constant`.

`Sorts::unify` binds a variable to a sort that may hold one, so a variable that reaches
itself through a constructor — `?n` against `Set ?n` or `?n * Int` — must be refused
rather than bound: `find` and `Display` do not survive the cycle. The occurs check lands
with this construct, in `Sorts::unify`, and its refusal is a message rather than a
stack overflow.

## 2. The terms

`Term::Pair(Box<Term>, Box<Term>)` and `Term::PairSet(Box<Term>, Box<Term>)` in
`crates/ast/src/term.rs`. `Term::Product` is `product(xs)`, the integer fold, and it
keeps the name: the product set is `PairSet`.

Surface atoms in `crates/parse/src/formula.rs` and their reserved words in
`crates/parse/src/lexeme.rs`:

```
atom := ... | "pair(" term "," term ")" | "pair_set(" term "," term ")"
```

`pair_set` is spelled as a call because `power_set` is: `Seq T`'s constant is the sort
word, and a set former with arguments is a call. Both names are reserved, so a `def`
cannot take one, and `pair` is free — `std/set`'s `Pair` is capital and goes away.

The walks gain an arm each and nothing else: `Term::rename`, substitution,
`own_vars_term`, the sort that `env.rs` gives a term (`Pair` takes its two operands'
sorts and unifies them into `Product`, `PairSet` takes two sets and gives
`Set (Product)`), and `Term::reduce`, which leaves both as written.

## 3. The rules

`pair_in` and `pair_out` in `crates/kernel/src/rules/sets.rs`, beside `s_union_in` and
`s_union_out`, with `Rule::PairIn`/`Rule::PairOut` appended to `Rule::ALL` and their
spellings to `Rule::spelling`. Neither takes a block, so the schedule is untouched.

`pair_in` reads the two membership premises and the statement's pair, and concludes the
membership in the `pair_set` those two sets spell. `pair_out` reads the membership in a
`pair_set` and concludes the `some` over the same two sets with the pair on the right,
renaming the pair's two binders if they would capture the statement's own names — the
same capture rule `s_union_out` obeys.

`docs/shape.md` §2.4 gains the two rows in the rule table and two in the shape table,
and the sentence that counts the rules becomes fifty-nine.

## 4. The library

`std/set/relation.ledger` loses its encoding: `Singleton`, `Doubleton` and `Pair` and
the lemmas that unpack them are replaced by `pair(a, b)`, `Rel(A)` becomes
`pair_set(A, A)`, and `Pair_first`/`Pair_second` become two lemmas over `pair_out`.
`Functional_on`, `Bijection_on`, `Inverse_on` and `Has_inverse` lose the `A` they take
only because both sides had to live in one set.

`std/set/relation.ledger` (187 occurrences), `std/set/function.ledger` (168) and
`std/set/image.ledger` (1) are the 356 `Pair(` sites; `std/set/cardinality.ledger` and
`std/int/modular.ledger` follow the changed signatures through their `use` lines.

The proof that the construct paid for itself is the one the four instances of
`IntegralDomain_cancel_left` were written for: `Embed(Z, Rat, R)` stated once, the
cancellation proved once and transferred through the embedding, and the integer,
rational, real and complex instances collapsed to one and a transfer.

## Stages

- **P1 — the sort.** `Sort::Product` and every arm of §1, including the occurs check.
  Acceptance: a fixture declares `p : Int * Rat`, `check` accepts it, and `<`, `arith`
  and `ring` refuse it with the messages they already print.
- **P2 — the terms.** `pair`, `pair_set`, the six walks, the reserved words. Acceptance:
  `all p in pair_set(Z, Rat): p = p` checks; `pair_set` at a non-set operand refuses.
- **P3 — the rules.** `pair_in`, `pair_out`, the shape rows, the count. Acceptance:
  `t in pair_set(A, B)` and `some a in A: some b in B: t = pair(a, b)` convert in both
  directions; a pair that captures a bound name is refused.
- **P4 — certify.** The three emissions of §0's last decision. Acceptance: `certify` of
  the fixture passes against the pin, and its Lean file names `Prod` and `Set.prod`.
- **P5 — the library.** The migration of §4 and the embedding. Acceptance:
  `Embed(Z, Rat, R)` checked and certified, `IntegralDomain_cancel_left` cited through
  it, `std/main.ledger` green.
- **P6 — docs and gates.** `docs/shape.md` §2.1, §2.2 and §2.4 record the sort, the
  terms and the two rules; `docs/plan/expressiveness.md`'s out-of-scope line and
  `docs/analysis/algebra.md`'s product-ring entry name this plan. Gates: fmt, clippy,
  full nextest, `ax comments`, `ax gate`, `verify`, and `certify std/main.ledger` under
  the pin.

Order: P1 is the hub; P2 and P3 follow it, P3 after P2 because both write
`rules/sets.rs`; P4 is disjoint and runs beside P3; P5 needs P1 through P4; P6 last.

## Out of scope

- A set whose elements have several sorts. A set has one element sort, and
  `Set (A * B)` is the form a mixed relation takes.
- A sum sort `A + B`, which needs two injections, a case eliminator and a rule for
  each, and which no statement in the library asks for.
- `first` and `second`, and any reduction that fires at `pair(a, b)`.
- n-ary products; `A * B * C` nests to the right.
- A first-class function sort with lambdas and `funext`; a function stays a functional
  relation, as `docs/plan/expressiveness.md` §3 has it.
