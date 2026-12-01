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
```

- `Seq T` is the sort of finite sequences of `T`; `Seq T` is also the set constant
  a quantifier ranges over: `all xs in Seq Z: ...` ranges over every finite
  sequence of integers, including `nil`.
- `nil` is `Seq ?T`; `cons(t, xs)` is `Seq T` when `t : T` and `xs : Seq T`.
- `product(xs)` is `Int` only for `xs : Seq Int`.
- `length(xs)` is `Int`.
- `nth(xs, i)` is `T` for `xs : Seq T`; it is a term only when `i` is in
  `Range(length(xs))`, which the checker enforces as a side condition, not a
  definedness claim.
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
- `nil`, `cons`, `length`, `nth` translate to `[]`, `List.cons`, `List.length`,
  `List.get`.
- `product` translates to `List.prod` at `Int`.
- A quantified `all xs in Seq T: F` translates to `forall xs : List T, F`; the
  membership is `True` and is discharged by the emitter, as `z_in` is today.
- `check` remains the pre-filter; `certify` remains the release authority.

## 4. FTA statement

With sequences, existence is statable:

```
def All_irreducible(xs) = all i in Range(length(xs)): Irreducible(nth(xs, i))
def Factorable(n, xs) = product(xs) = n && All_irreducible(xs)

theorem FTA_existence:
  all n in Z: (1 < n || n < 0 - 1) => some xs in Seq Z: Factorable(n, xs)
```

The proof is the book's well-ordering argument: the least counterexample is not
irreducible, so it has a proper positive divisor; the two factors are smaller and
therefore factorable, and the two sequences concatenate.

Uniqueness needs a way to say "the same multiset of factors". A sequence alone
cannot: `cons(2, cons(2, nil))` and `cons(2, cons(2, cons(1, nil)))` have different
lengths, but two sequences with the same product can differ by order and by units.
The plan offers one of:

- **U1 (preferred): add a builtin `Perm(xs, ys)` relation with two laws**:
  `Perm` is an equivalence, and `product` is invariant under `Perm`. This adds a
  predicate to the trusted base; it is not derivable from the terms above
  without a recursive `count`.
- **U2: add `count(xs, p) : Int` with the two defining equations**
  `count(nil, p) = 0` and `count(cons(x, xs), p) = (1 if x = p else 0) + count(xs, p)`.
  This requires a conditional term or a definitional unfolding in the kernel; it
  is a larger change than the sequence sort.
- **U3: state uniqueness only up to a fixed finite set of irreducibles**, which
  avoids `Perm` but does not state FTA.

The statement under U1/U2 is:

```
theorem FTA_uniqueness:
  all xs in Seq Z: all ys in Seq Z:
    All_irreducible(xs) && All_irreducible(ys) && product(xs) = product(ys)
      => Perm(xs, ys)
```

The proof is the book's: cancel a common irreducible head, then appeal to the
least counterexample. Up to signs, the same statement holds for negative `n` by
moving one sign into one factor.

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
- U1 adds `Perm` as a predicate with two laws; that is a trusted addition and
  must be recorded in `docs/shape.md` §2.5.
- U2 adds recursive definitions; it changes the kernel's notion of definitional
  equality and is a separate plan.
- `product` itself has no laws until F3 proves them from `cons`; it is a term
  constructor, not an axiom.

## 8. Gates

For each stage: `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`.
Before landing F2 and later: provision the Lean pin and run `certify` over `std/`.
