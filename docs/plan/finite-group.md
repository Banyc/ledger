# Finite groups, Lagrange, FLT, and RSA

This plan finishes the abstract-algebra layer far enough to prove the two number-theory
statements the note states but `std/` does not: Fermat's little theorem and the RSA
recovery theorem. This plan is landed; `docs/inventory/finite-group.md` records the evidence and the review
amendments.

## 0. What is already in `std/`

- `std/algebra/group.ledger`: sort-polymorphic `Group_on(A, O, e)`, with
  `Magma_on`/`Semigroup_on`/`Monoid_on`/`CommutativeMonoid_on`, `AbelianGroup_on`,
  `Subgroup_on`, and the operation primitives `Is_op`/`Op_total`/`Op_assoc`/
  `Op_identity`/`Op_inverse`/`Op_commutative`. A carrier is a set `A`; the operation is
  a set `O` of triples `[x, y, z]`, read `x * y = z`.
- `std/algebra/ring.ledger`: `Ring_on`, `CommutativeRing_on`, `ZeroDivisor_on`,
  `IntegralDomain_on`, `Unit_on`, `Field_on`, `Subring_on`, `Ideal_on`.
- `std/algebra/finite.ledger`: `Finite_group_on(A,O,e,n,S) = Group_on(A,O,e) &&
  Card(S,A,n)`, `Group_order`, `Coset`, `Normal_subgroup_on`, `Right_coset`,
  `Subgroup_order` (a def), `Coset_order` (a lemma), and `Subgroup_of_abelian_normal`.
- `std/algebra/coset.ledger`: group cancellation, inverse elements, coset
  membership, `Coset_eq_of_in_coset`, `Coset_disjoint_or_equal`, and the disjoint-or-equal
  half of the partition; the partition and cover statements themselves are in
  `std/algebra/finite.ledger`.
- `std/algebra/cyclic.ledger`: `Subgroups_with`, `Cyclic_generated(A,O,e,g)`, and
  `Cyclic_generated_subgroup`/`Cyclic_in_subgroup` (the intersection of all
  subgroups containing `g` is a subgroup and is least).
- `std/int/residue.ledger`: `Is_unit`/`Is_domain`/`Is_field`, `Unit_iff_coprime`,
  `Is_gcd_symm`, `Prime_imp_field`.

The certificate emitter is green again after `certify: emit an unresolved nil without
a sort annotation` (`1d6291a0`): a `nil` whose element sort is still unsolved is
emitted as bare `[]`, and a solved one keeps its annotation.

## 1. Objective

In decreasing order of dependence:

1. A structural, sort-generic **sequence image** primitive, so a finite enumeration
   can be mapped through a relation.
2. Finite-cardinality transport: image under a bijection, disjoint union, and finite
   partition counting.
3. `Order_of_element`, `Cyclic_subgroup` with order, and `Lagrange`.
4. A finite group of nonzero residue classes modulo a prime, then Fermat's little
   theorem.
5. RSA, using FLT modulo `p` and `q` plus the CRT coprimality step.
6. Review, certification, documentation, and landing.

## 2. Non-negotiable constraints

- **No `axiom`.** `std/` stays at zero `^axiom`.
- **No `source: lean` theorem for a group, Lagrange, FLT, or RSA statement.** The pin
  may supply a structural sequence/finite-set law, including the recursion and membership
  clauses of its own structural symbol (`PowG` necessarily names `O` and `e`). It may not
  assert a group, subgroup, coset, order, Lagrange, FLT, or RSA theorem.
- Every structural addition must pass the shape-rule gate in `docs/shape.md` §2.4:
  a positive and a negative `certify` test, and a Lean translation for the negative
  witness where the rule reads shape.
- A new inference rule is a real inference, not a convenience. `Rule::ALL` holds 54;
  any addition updates `Rule::ALL`, `docs/shape.md`, `tree.rs`, and the
  rule-count assertions in one change.
- `Card` remains the only counting authority. A new primitive may transport a
  `Card` fact; it must not introduce a second notion of “same size”.
- The release gate is `certify std/main.ledger`, not `check`.

## 3. Stage G1 — sequence image

**Problem.** `Card(S, C, n)` is `some ys in S: Card_of(C, ys, n)`. Given
`Card_of(D, xs, n)` and a bijection `D -> C`, nothing in the language produces `ys`.
`Perm` is `Seq Int` only, and the sequence's induction is `data_induction` at that element sort.

**Decision.** Implement one of these, in this order of preference:

1. A kernel rule `image` whose premises are an enumeration `Card_of(D, xs, n)` and a
   relation that is total, functional and injective on `D`, and whose conclusion
   binds `ys`:
   ```
   Card_of(C, ys, n) &&
   all k in Range(n): [nth(xs,k), nth(ys,k)] in R
   ```
   Binding a sequence witness is the `data_induction`/`some_elim` pattern; it does not
   need a default element.
2. A term former `Image(R, xs)` of sort `Seq T`, with a conditional successor law
   ```
   k in Range(length(xs)) =>
     some y in T: [nth(xs,k), y] in R && nth(Image(R,xs),k) = y
   ```
   The term stays written when the relation has no value at an index; no carrier
   needs a default. This is a new surface production and must be added to the grammar,
   printer, substitution, and shape table.

The rule is preferred for a first landing because it binds an enumeration without
inventing a default value for an arbitrary carrier.

**Acceptance**
- The relation shape is the existing two-element-sequence pair, not a new pair sort.
- The primitive works for `Set (Set Int)` first (residue classes); a sort-generic
  term is a stretch and must not delay G2.
- Positive test: an enumeration of a set and its image under a total bijection.
- Negative test: a non-total or non-injective relation is refused by the primitive
  layer, and `certify` names the refusing layer.
- `docs/shape.md` §2.4, the rule count (if a rule), and `tree.rs` are updated.

## 4. Stage G2 — finite cardinality arithmetic

Add, in `std/set/cardinality.ledger` or `std/set/function.ledger`:

- `Card_bijection(A, S, D, C, R, n)`:
  `Bijection_on(A,D,C,R) => Card(S,D,n) => Card(S,C,n)`.
- `Card_append(A, D, C, xs, ys, m, k)`:
  disjoint `D`,`C` with `Card_of(D,xs,m)` and `Card_of(C,ys,k)` gives
  `Card_of(D || C, append(xs,ys), m+k)`.
- `Card_partition`: a finite set partitioned into `q` blocks of size `m` has
  cardinality `m*q`. This is the counting law Lagrange needs; state it over an
  enumeration of the block set, not over a new set-of-sets sort.
- `Card_product`: if `D` and `C` are finite, their Cartesian product has
  `|D| * |C|` elements, if the orbit-stabilizer route is chosen instead of the
  block-enumeration route.

The second and third items decide the shape of the Lagrange proof. If
`Card_partition` is hard to state without dependent choice, add the smallest
structural **block-family** primitive instead of encoding the quotient count in the
group layer.

## 5. Stage G3 — finite group order and Lagrange

- `Order_of_element(A,O,e,a,m)`: least positive `m` with `a^m = e`. If powers of an
  arbitrary carrier element are unstatable with `product`, add a structural
  **fold over the operation** (`Fold(O,e,xs)`) first; this is the same class of
  primitive as G1 and must not mention groups.
- `Cyclic_generated(A,O,e,g)` already exists as an intersection. Add its order:
  `Card(S, Cyclic_generated(A,O,e,g), m)`.
- `Lagrange`: for a finite group of order `n` and a subgroup of order `m`,
  `some q in Z: n = m*q` (or `Divides(m,n)`).
- `Group_pow_order`: in a finite group of order `n`, every element to the `n`-th
  power is the identity.
- `Coset_order` is the lemma that every left coset of `H` has `Card(S, gH, m)` when `H`
  does.

**Proof route.** Use the coset partition already proved, then G2's
partition/product counting. Do not reprove `Coset_disjoint_or_equal` or the cover;
`std/algebra/coset.ledger` owns the disjoint-or-equal half, and
`std/algebra/finite.ledger` owns the partition and cover statements.

## 6. Stage G4 — the residue class group and FLT

Carrier: `A = power_set(Z)` restricted to the classes of a prime modulus, or the
`Classes(p)` set already built. This sort is `Set (Set Int)`, so the structural
image/fold primitives can be concrete at `Set (Set Int)` without a generic symbol.

- Define the class multiplication relation on `Classes(p)` from `Congruent`:
  `[Class(a,p), Class(b,p), Class(a*b,p)]`.
- Prove it is a group on the nonzero classes, with identity `Class(1,p)`.
- Prove its order is `p-1` using `Classes_are_indexed_by_range` and
  `Card_classes`; exclude `Class(0,p)`.
- `Fermat_unit`: for `1 < p`, `Prime(p)`, `!Divides(p,a)`,
  `Congruent(Pow(a,p-1), 1, p)`.
- `Fermat`: for `1 < p`, `Prime(p)`, `Congruent(Pow(a,p), a, p)`; the `p | a` case
  gives both sides `0`; otherwise multiply the unit result by `a`.

No `source: lean` for `Fermat`.

## 7. Stage G5 — RSA

Keep the textbook hypotheses:
`p≠q`, `Prime(p)`, `Prime(q)`, `n=p*q`, `k=(p-1)*(q-1)`,
`Is_gcd(e,k,1)`, `Congruent(d*e,1,k)`, `0<e`, `0<d`,
`Congruent(b,Pow(a,e),n)`; conclude `Congruent(a,Pow(b,d),n)`.

Route:
- `de = 1 + k*t` from `Congruent(d*e,1,k)` and positivity.
- Modulo `p`: if `p | a`, both sides are `0`; otherwise FLT gives
  `Pow(a,p-1) = 1`, and `de = 1 + (p-1)((q-1)t)` gives
  `Pow(a,de) = a`.
- Repeat modulo `q`.
- `p` and `q` coprime, so `n=p*q` divides `a - Pow(a,de)`; then transport the
  known `b ≡ Pow(a,e)` through `Pow(·,d)`.
- The same congruence is the ledger statement; no Lean import.

## 8. Stage G6 — review and landing

- Append-only review; one writer at the train tip.
- Gates: `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D warnings`,
  `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`,
  `ledger check std/main.ledger`, `ledger verify`, `ledger certify
  std/main.ledger` under `LEDGER_LEAN`.
- Update `docs/shape.md` (sorts/rules/primitive table), `docs/analysis/algebra.md`,
  `std/algebra/mod.ledger`, `std/int/mod.ledger`, and `tree.rs` counts.
- Remove `next/*` workspaces and leave `default@` empty on `main`.

## 9. Files likely touched

| area | files |
| --- | --- |
| structural primitive | `crates/ast`, `crates/parse`, `crates/kernel/src/rules`, `crates/certify/src/emit`, `crates/certify/lean/Ledger.lean`, `docs/shape.md` |
| cardinality | `std/set/cardinality.ledger`, `std/set/function.ledger` |
| finite groups | `std/algebra/finite.ledger`, `std/algebra/coset.ledger`, `std/algebra/cyclic.ledger` |
| residues/FLT | `std/int/residue.ledger`, `std/int/fermat.ledger`, `std/int/modular.ledger` |
| RSA | `std/int/rsa.ledger` |
| counts/docs | `crates/cli/tests/tree.rs`, `docs/analysis/algebra.md`, `docs/shape.md` |

## 10. Blockers and decision points

- **G1 primitive shape.** A rule binding `ys` is preferred; a term with a default is
  rejected because an arbitrary carrier has no default.
- **G2 partition counting.** If a block family cannot be stated without dependent
  choice, add a structural block-family primitive rather than a group-specific
  counting axiom.
- **G3 powers.** If a generic fold over `O` is unstatable, add `Fold(O,e,xs)` as a
  structural primitive before `Order_of_element`.
- **No fallback to `axiom` or Lean theorem imports.** If an item cannot be reached,
  stop and report the exact structural lemma; do not encode it in the group layer.
