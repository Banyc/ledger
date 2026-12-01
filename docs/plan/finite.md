# Finite sequences

This plan adds the minimum a finite product needs, then states the fundamental
theorem of arithmetic and the size of `Z/nZ`. The surface has no finite product,
no sequence, and no cardinality; FTA and `|Z/nZ| = n` are unstatable without one.

## 1. Surface

One sort family and its terms.

```
sort    := ... | "Seq" sort
term    := ... | "nil" | "cons" term "," term
               | "product" "(" term ")"
               | "length" "(" term ")"
               | "nth" "(" term "," term ")"
               | "append" "(" term "," term ")"
```

- `Seq T` is the sort of finite sequences of `T`; `Seq T` is also the set constant
  a quantifier ranges over: `all xs in Seq Int: ...` ranges over every finite
  sequence of integers, including `nil`.
- `nil` is `Seq ?T`; `cons(t, xs)` is `Seq T` when `t : T` and `xs : Seq T`.
- `product(xs)` is `Int` only for `xs : Seq Int`.
- `length(xs)` is `Int`.
- `nth(xs, i)` is `T` for `xs : Seq T`; it is a term only when `i` is in
  `Range(length(xs))`, which the checker enforces as a side condition, not a
  definedness claim.
- `append(xs, ys)` is `Seq T` for `xs, ys : Seq T`.
- `[t1, ..., tn]` is sugar for `cons(t1, cons(... nil))`.

No new inference rule is added. `Seq` is a sort family, not a rule; the rule count
stays 32 and the four primitives stay four.

## 2. Kernel

- `ast::Term` gains `Nil`, `Cons`, `Product`, `Length`, `Nth`, and `Seq(Box<Sort>)`;
  `kernel::sort` gains the `Seq` constructor and its unification with `?n`.
- `z_in` supplies `xs in Seq T` for `xs : Seq T`, exactly as it supplies `n in Z`.
- Substitution and renaming walk sequences elementwise; capture of a sequence
  variable is the same capture class as a number variable.
- The well-sortedness check refuses `product` on a non-`Int` sequence, `nth` at a
  non-`Int` index, and `cons` of mixed element sorts.
- The printer emits the surface forms, including `[t1, ..., tn]` for a cons
  spine ending in `nil`.

## 3. Certify and Lean

- `Seq T` translates to `List T`.
- `nil` and `cons` translate to `[]` and `List.cons`; `length` to the prelude's
  `Ledger.length`, which is the `Int` the ledger's `length` is and reduces on `nil`
  and `cons` as the kernel's rule does; `nth` to the prelude's `Ledger.nth`, which
  is total at every `Int` index and is the element at an index inside the list, so
  no `Fin` and no partial `List.get`.
- `product` translates to `List.prod` at `Int`.
- A quantified `all xs in Seq T: F` translates to `forall xs : List T, F`; the
  membership is `True` and is discharged by the emitter, as `z_in` is today.
- `check` remains the pre-filter; `certify` remains the release authority.

## 4. FTA statement

With sequences, existence is statable:

```
def All_positive(xs) = all j in Range(length(xs)): 0 < nth(xs, j)
def All_irreducible(xs) = all j in Range(length(xs)): Irreducible(nth(xs, j))
def Factorable(n, xs) = product(xs) = n && All_irreducible(xs)

theorem FTA_existence:
  all n in Z: (1 < n || n < 0 - 1) => some xs in Seq Int: Factorable(n, xs)
```

The binder is `j`, not `i`: `i` is the imaginary literal on this surface, and the
set constant is `Seq Int`, not `Seq Z`, because a sort name is `Int` there.

The proof is the book's well-ordering argument: the least counterexample is not
irreducible, so it has a proper positive divisor; the two factors are smaller and
therefore factorable, and the two sequences concatenate. `Z` is not well-sorted
for `well_ordering` once a set mentions `Seq`, so the induction is `Strong_induction`
over a predicate parameter, which is stated and proved in the file.

Uniqueness needs a way to say "the same multiset of factors". A sequence alone
cannot: two sequences with the same product can differ by order and by units.
The chosen design is a builtin `Perm` relation with four laws:

```
Perm(xs, xs)
Perm(xs, ys) => Perm(ys, xs)
Perm(xs, ys) && Perm(ys, zs) => Perm(xs, zs)
Perm(xs, ys) => product(xs) = product(ys)
```

`Perm` is a statement, not a term, so it joins `predicate` in §2.3:
`predicate Perm : Seq Int -> Seq Int`.

The four laws enter through a new `axiom` declaration kind:

```
axiom Perm_refl : all xs in Seq Int: Perm(xs, xs)
axiom Perm_symm : all xs in Seq Int: all ys in Seq Int: Perm(xs, ys) => Perm(ys, xs)
axiom Perm_trans : all xs in Seq Int: all ys in Seq Int: all zs in Seq Int:
  Perm(xs, ys) && Perm(ys, zs) => Perm(xs, zs)
axiom Perm_product : all xs in Seq Int: all ys in Seq Int:
  Perm(xs, ys) => product(xs) = product(ys)
```

An `axiom` reuses `Kind::Axiom`, adds no inference rule (the rule count stays 32),
and `certify` emits it as a Lean `axiom`. These four are the first of the eleven `axiom`
declarations `std/` carries, recorded in `docs/shape.md` §2.5. They are not derivable from the
sequence terms without a recursive count. The statement is:

```
theorem FTA_uniqueness:
  all xs in Seq Int: all ys in Seq Int:
    All_positive(xs) && All_positive(ys) &&
    All_irreducible(xs) && All_irreducible(ys) && product(xs) = product(ys)
      => Perm(xs, ys)
```

`All_positive(xs)` is `all i in Range(length(xs)): 0 < nth(xs, i)`. The positivity
hypothesis is part of the theorem: `[2, -3]` and `[-2, 3]` are irreducible
factorizations of `-6` that are not `Perm`, so the sign-agnostic form is false and
the statement is made for the positive factors the existence proof builds.

The proof follows the book: a common irreducible factor is cancelled from both
sequences, the remaining sequences permute, and the least counterexample closes
the argument. `append` supplies the concatenation in the existence proof and the
reassembly in uniqueness. Up to signs, the same statement holds for negative `n`
by moving one sign into one factor.

`std/int/factorization.ledger` trusts six `axiom` declarations, recorded in
`docs/shape.md` §2.5: one structural induction principle, `Seq_induction`, stated
over a predicate parameter; one sequence head law, `All_irreducible_cons`; and
the four further `Perm` laws `Perm_cons`, `Perm_split`, `Perm_eq` and
`Perm_preserves`, past the four above.

`std/seq/mod.ledger` declares the eleventh `axiom` in `std/`, the guarded successor
law `Nth_succ`: `k in Range(length(xs))` gives `nth(cons(t, xs), k + 1) =
nth(xs, k)`. The guard is not decoration. The unguarded form is false at `k = -1`, where it
forces every head `t` to equal `nth(xs, -1)`, and no law of a total `nth` states
that; the kernel therefore reduces `nth` at a literal nonnegative index alone,
`nth(cons(t, xs), 2)` to `nth(xs, 1)` and a symbolic index unchanged. That is
also why the factorization tails cite the law through `Nth_succ_use` with the
guard their binder or witness gives, instead of rewriting the index away; `Range_step`
supplies the successor membership the `cons` instantiation needs.

`Seq_induction` is the one structural principle the sequence sort has. `Seq_cases`
and the nonnegativity of `length` are derived from it, and so are `Product_append`,
`All_irreducible_append`, `All_irreducible_tail`, `All_positive_tail`,
`Nonempty_range_of_product`, `Product_of_irreducibles` and
`Irreducible_divides_product` — Euclid for a list of irreducibles, which is the
matching-factor step uniqueness turns on. The four `Perm` laws stay axioms because
`Perm` is uninterpreted: its four laws name no constructor, so nothing adds a head
to a permutation, splits one at an element, carries a `Range` predicate across it,
or moves an equality into it, and no sequence induction builds a `Perm` fact.
`All_irreducible_cons` stays an axiom because `nth(cons(a, xs), j)` does not reduce
for the generic index `j` a `Range` quantifier binds, so the head law is not
reachable from `Irreducible(a)` and `All_irreducible(xs)` by a checked step; the
head itself is, at `nth(…, 0)`. The tails reach `nth(xs, j)` through `Nth_succ`,
whose premise `j in Range(length(xs))` is the one the tail's binder gives.

The replay reduces a rule's instance by the same sequence laws it applies to a
statement (`kernel/src/reduce.rs`), so a constructor under `length`, `nth`,
`product` or `append` meets the statement it should; that is why the laws above are
lemmas rather than assumptions. `nth` reduces at a literal index alone, so a rule's
instance keeps a symbolic index and the guarded law supplies the step.

## 5. Size of `Z/nZ`

A literal bijection needs ordered pairs of two different sorts: `Int` on the
domain and `Set Int` on the codomain. A Kuratowski pair needs both coordinates of
one sort, so it cannot pair them without a sum/pair sort. The surface-compatible
statement is the map itself:

```
def Classes_are_indexed(n) =
  all a in Z: some k in Range(n): Class(a, n) = Class(k, n)
  && all k in Range(n): all j in Range(n):
       Class(k, n) = Class(j, n) => k = j
```

This is exactly a bijection between `Range(n)` and the classes, read as a relation
`Class(k, n) = C` rather than as a set of pairs. `Class_has_range_rep` and
`Range_classes_distinct` already prove both conjuncts; the only new work is the
definition and the `Classes_are_indexed` packaging. A literal `card` or pair sort
is not needed and is not part of this plan.

## 6. Stages

- **F1 — surface and kernel.** Add `Seq`, `nil`, `cons`, `product`, `length`,
  `nth`; parser, printer, sort check, substitution, `z_in`. Acceptance: parser
  round trips; ill-sorted programs are refused with a named reason; existing 32
  rules and four primitives unchanged.
- **F2 — certification.** Lean emitter for the new terms and quantifier.
  Acceptance: an emitted file with a sequence product is accepted by Lean's
  kernel.
- **F3 — sequence library.** `Seq` lemmas: `length_cons`, `product_cons`,
  `product_nil`, `nth_range`, and concatenation. Acceptance: each checked, and
  each has an `example:` if it has a concrete instance.
- **F4 — FTA.** `All_irreducible`, `Factorable`, existence, uniqueness under the
  chosen uniqueness design. Acceptance: `std/main.ledger` checks the full
  statement; the proof cites only checked lemmas.
- **F5 — classes.** `Classes_are_indexed` and its two conjuncts. Acceptance:
  `std/int/modular.ledger` checks it and `docs/analysis/algebra.md` records that
  "exactly n" is the indexed-map statement.

## 7. Trusted base

- F1 adds terms, not rules. It adds no assumption.
- `axiom` is a declaration kind, not a rule; the 32 inference rules are unchanged.
- The four `Perm` axiom declarations of §4 are the first of the eleven `axiom`
  declarations `std/` carries, all recorded in `docs/shape.md` §2.5.
- `std/int/factorization.ledger` trusts one structural induction principle, one
  sequence head law and four `Perm` laws, recorded in `docs/shape.md` §2.5; the
  other sequence laws it states are checked lemmas, and the kernel reduces a rule's
  substitution instance so that a constructor meets the statement it should.
- `std/seq/mod.ledger` declares the guarded successor law `Nth_succ`, the eleventh
  `axiom` in `std/`, recorded in `docs/shape.md` §2.5. The unguarded form
  is false at `k = -1`, so the law carries `k in Range(length(xs))` and every use
  discharges it; the kernel reduces `nth` at a literal index alone.
- `product` is a term constructor; `Product_append` and `Product_of_irreducibles`
  are checked lemmas.

## 8. Gates

For each stage: `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`.
Before landing F2 and later: provision the Lean pin and run `certify` over `std/`.
