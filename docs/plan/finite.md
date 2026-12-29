# Finite sequences

This is the plan as written, before its stages ran; the tree is the record of what
landed. The tree holds 38 rules, 5 primitives and 1404 declarations. `Perm` is a `def`
over `Count` (`std/seq/perm.ledger`) with its laws proved, and `Perm_sign` is a `def`,
so `FTA_uniqueness` and `Exponent_formula` are ledger proofs. `std/` carries no
`source: lean:` law and no `from:` name, so `Card_partition` and `Card_subsets` in
`std/set/cardinality.ledger` are ledger proofs too (`docs/analysis/lean-minimality.md`). A relation
across two sorts is the product sort (`docs/plan/product-sort.md`), so §5's map is one
statement of the bijection and not the only one.

This plan adds the minimum a finite product needs, then states the fundamental
theorem of arithmetic and the size of `Z/nZ`. The surface had no finite product, no
sequence, and no cardinality when this plan was written; FTA and `|Z/nZ| = n` were
unstatable without one.

## 1. Surface

One sort family and its terms.

```
sort    := ... | "Seq" sort
term    := ... | "nil" | "cons" term "," term
               | "product" "(" term ")"
               | "length" "(" term ")"
               | "nth" "(" term "," term "," term ")"
               | "append" "(" term "," term ")"
```

- `Seq T` is the sort of finite sequences of `T`; `Seq T` is also the set constant
  a quantifier ranges over: `all xs in Seq Int: ...` ranges over every finite
  sequence of integers, including `nil`.
- `nil` is `Seq ?T`; `cons(t, xs)` is `Seq T` when `t : T` and `xs : Seq T`.
- `product(xs)` is `Int` only for `xs : Seq Int`.
- `length(xs)` is `Int`.
- `nth(xs, i, d)` is the element sort of `xs` at every index, with the caller's explicit
  fallback `d`: `nth(nil, i, d) = d`, and a `cons` at a symbolic or negative index stays as written.
- `append(xs, ys)` is `Seq T` for `xs, ys : Seq T`.
- `[t1, ..., tn]` is sugar for `cons(t1, cons(... nil))`.

One new inference rule was added at the time: `seq_induction`, the 28th of the 65. It is retired:
the built-in sequence is a declared sort, so `data_induction` is its principle. `Seq` itself is a
sort family, not a rule, and the five primitives stay five.

## 2. Kernel

- `ast::Term` gains `Nil`, `Cons`, `Product`, `Length`, `Nth`, and `Seq(Box<Sort>)`;
  `kernel::sort` gains the `Seq` constructor and its unification with `?n`.
- `z_in` supplies `xs in Seq T` for `xs : Seq T`, exactly as it supplies `n in Z`.
- Substitution and renaming walk sequences elementwise; capture of a sequence
  variable is the same capture class as a number variable.
- The well-sortedness check refuses `product` on a non-`Int` sequence, `nth` at a
  non-`Int` index, `nth` with a fallback at another element sort, and `cons` of mixed
  element sorts; `nth(xs, i, d)` reads any first-order element sort.
- The printer emits the surface forms, including `[t1, ..., tn]` for a cons
  spine ending in `nil`.

## 3. Certify and Lean

- `Seq T` translates to `List T`.
- `nil` and `cons` translate to `[]` and `List.cons`; `length` to the pin's
  `Ledger.length`, which is the `Int` the ledger's `length` is and reduces on `nil`
  and `cons` as the kernel's rule does; `nth(xs, i, d)` to the pin's `Ledger.seq_nth`, which
  is total at every `Int` index through the caller's explicit fallback `d` and is the
  element at an index inside the list, so no `Fin` and no partial `List.get`. It stands
  in `crates/certify/lean/Ledger.lean` with `length` and `Any`, and the emitted
  prelude, module `Prelude`, imports that module.
- `product` translates to `List.prod` at `Int`.
- A quantified `all xs in Seq T: F` translates to `forall xs : List T, F`; the
  membership is `True` and is discharged by the emitter, as `z_in` is today.
- `check` remains the pre-filter; `certify` remains the release authority.

## 4. FTA statement

With sequences, existence is statable:

```
def All_positive(xs) = all j in Range(length(xs)): 0 < nth(xs, j, 0)
def All_irreducible(xs) = all j in Range(length(xs)): Irreducible(nth(xs, j, 0))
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

`Perm` is a statement, not a term, so it joins `predicate` in §2.3. The tree writes it
as a `def` over `Count`: `def Perm(xs, ys) = Same_multiplicity(xs, ys) &&
Same_multiplicity(ys, xs)` in `std/seq/perm.ledger`.

The four laws are statements over `List.Perm`:

```
theorem Perm_refl: all xs in Seq Int: Perm(xs, xs)
theorem Perm_symm: all xs in Seq Int: all ys in Seq Int: Perm(xs, ys) => Perm(ys, xs)
theorem Perm_trans: all xs in Seq Int: all ys in Seq Int: all zs in Seq Int:
  Perm(xs, ys) && Perm(ys, zs) => Perm(xs, zs)
theorem Perm_product: all xs in Seq Int: all ys in Seq Int:
  Perm(xs, ys) => product(xs) = product(ys)
```

A lemma attributed this way carries `source: lean:<Module>.<Name>`, and `certify` emits
`theorem Name: <statement> := by exact <Module>.Name`, so the emitted statement is
the cited theorem's own type and no `axiom` remains. The only new inference rule was
`seq_induction`, the twenty-eighth of the 65 in `Rule::ALL`; it is retired, and `data_induction` is
the declaration's principle at the sequence as at `Tree(A)`. The sequence laws of
`std/`'s base are ledger proofs: `Perm_refl`, `Perm_symm`, `Perm_trans` and
`Perm_eq` in `std/seq/perm.ledger`, and `Nth_succ` and `All_irreducible_cons` from
the guarded `nth` rules. `Perm_cons`, `Perm_split`, `Perm_preserves` and
`Perm_product` are stated nowhere. The statement is:

```
theorem FTA_uniqueness:
  all xs in Seq Int: all ys in Seq Int:
    All_irreducible(xs) && All_irreducible(ys) && product(xs) = product(ys)
      => Perm_sign(xs, ys)
```

`Perm_sign` is the absolute-value multiset equality together with one product, a
`def` in `std/int/factorization.ledger`:
`Perm_sign(xs, ys) = Perm(Map(xs), Map(ys)) && product(xs) = product(ys)`. The
`def` is `std/int/factorization.ledger:3007`'s, and the tree proves the statement
itself: `Count_map_val` reads a count at a positive irreducible as the exponent of `p`
in the product, `Count_map_transfer` carries a count between two factorisations of one
product, and `Count_map_not_prime` gives count `0` off the positive irreducibles.
`[2, -3]` and `[-2, 3]` are related, and both factor `-6`. No positivity hypothesis
remains.

The twenty-eighth rule was `seq_induction`, retired: `data_induction` at `Seq Int` reads
`P(nil)` and `all a in Z: all xs in Seq Int: P(xs) => P(cons(a, xs))` and concludes
`all xs in Seq Int: P(xs)`. `Seq_cases`, `Length_nonneg`, `Product_append`,
`All_irreducible_append`, `All_irreducible_tail`, `All_positive_tail`,
`Nonempty_range_of_product`, `Product_of_irreducibles` and
`Irreducible_divides_product` are lemmas proved from it. `Nth_succ` and
`All_irreducible_cons` are lemmas the guarded `nth` rules prove, `Perm_eq` a lemma
over the ledger `Perm`, and `Perm_cons`, `Perm_split` and `Perm_preserves` are
stated nowhere: `Perm` is a definition, and no count law under a constructor
exists.

`nth` is total on `Seq Int` through the explicit fallback: `nth(nil, i, d) = d`,
`nth(cons(t, xs), 0, d) = t`, and `nth(cons(t, xs), n, d) = nth(xs, n - 1, d)` for a literal `n > 0`. The guarded successor
law is the guarded `nth_cons_succ`, whose emitted proof is induction on the list, not an assumption.
A `cons` sheds its head only at a literal nonnegative index; any other index keeps
the operator on the list.

The replay reduces a rule's instance by the same sequence laws it applies to a
statement (`kernel/src/reduce.rs`), so a constructor under `length`, `nth`,
`product` or `append` meets the statement it should; that is why the laws above are
lemmas rather than assumptions.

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
  round trips; ill-sorted programs are refused with a named reason; the rules and the
  five primitives outside the sequence base unchanged.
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
- `seq_induction` was one rule in `Rule::ALL` and is retired; `data_induction` is the declaration's
  principle, a rule and not an axiom.
- `std/` declares no `axiom`. `std/` carries no `source: lean:` law and no `from:` name:
  `Card_partition` and `Card_subsets` of `docs/analysis/lean-minimality.md` §0 are ledger
  proofs; `well_ordering` is the only axiom of the built-in primitive
  table.
- `nth` is total on `Seq Int`, and a `cons` sheds its head at a literal index alone;
  `Nth_succ` and `All_irreducible_cons` are ledger proofs of the rules
  `nth_cons_succ` and `nth_cons_zero`.
- `product` is a term constructor; `Product_append` and `Product_of_irreducibles`
  are checked lemmas.

## 8. Gates

For each stage: `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`.
Before landing F2 and later: provision the Lean pin and run `certify` over `std/`.
