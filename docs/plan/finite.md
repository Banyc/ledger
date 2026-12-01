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
- `nil`, `cons`, `length`, `nth` translate to `[]`, `List.cons`, `List.length`,
  `List.get`.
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
and `certify` emits it as a Lean `axiom`. The four declarations are the trusted
addition recorded in `docs/shape.md` §2.5. They are not derivable from the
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

`std/int/factorization.ledger` trusts thirteen further `axiom` declarations, recorded
in `docs/shape.md` §2.5: eight sequence and `Range` laws — `Product_append`,
`Seq_cases`, `Nonempty_range_of_product`, `Product_of_irreducibles`,
`All_irreducible_cons`, `All_irreducible_tail`, `All_positive_tail`,
`All_irreducible_append`; the four further `Perm` laws `Perm_cons`, `Perm_split`,
`Perm_eq` and `Perm_preserves`, past the four above; and
`Irreducible_divides_product`, Euclid for a list of irreducibles, which is the
matching-factor step uniqueness turns on. The kernel substitutes a term into a
normalized statement without normalizing the result, so a constructor under
`length`, `nth` or `product` never meets the statement it should; the sequence
laws above are where that gap is closed, and reducing any of the thirteen to a
checked lemma needs the kernel to normalize a rule's substitution instance.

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
- The four `Perm` axiom declarations of §4 are the trusted addition and are
  recorded in `docs/shape.md` §2.5.
- `std/int/factorization.ledger` trusts four further `Perm` laws, eight sequence
  laws and `Irreducible_divides_product`, recorded in `docs/shape.md` §2.5: an
  expansion past the four `Perm` laws of §4, whose reduction to checked lemmas
  needs the kernel to normalize a rule's substitution instance.
- `product` is a term constructor; `Product_append` and `Product_of_irreducibles`
  are its two trusted laws.

## 8. Gates

For each stage: `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`.
Before landing F2 and later: provision the Lean pin and run `certify` over `std/`.
