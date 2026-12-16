# Aluffi, *Algebra: Notes from the Underground*, Chapter 1, §2.1–2.5, and the formalized Chapter 3 structures

The note `notes/math/algebra/abstract/books/underground/underground.1.md` follows
Aluffi's §1.1–1.4, §2.1–2.5, and the Chapter 3 structures that are formalized. This
file records which of its statements have a checked ledger proof, and which do not.

| note statement | ledger |
| --- | --- |
| well-ordering of `Z>=0` | the `well_ordering` axiom |
| induction from well-ordering | `std/int/induction.ledger` |
| division with remainder, unique | `std/int/division.ledger` |
| every integer divides `0`; `0` divides only `0` | `std/int/divisibility.ledger`, `Divides_zero`, `Divides_zero_iff` |
| `gcd(a,b)` is a linear combination | `std/int/gcd.ledger`, `Gcd_is_a_combination` |
| `gcd(a,b)` is the least positive linear combination | `std/int/divisibility.ledger`, `Gcd_le_positive_combination` |
| `gcd(a,b)=1` iff `1` is a combination | `std/int/euclid.ledger`, `Combination_of_coprime`, `Coprime_of_combination` |
| Euclid's lemma: `a|bc` and `gcd(a,b)=1` imply `a|c` | `std/int/euclid.ledger`, `Euclid` |
| Euclidean step: `gcd(a,b)=gcd(b,r)` when `a=bq+r` | `std/int/euclid.ledger`, `Is_gcd_shift`, `Is_gcd_unshift` |
| Lemma 1.18: an irreducible `p` not dividing `b` is coprime to `b` | `std/int/prime.ledger`, `Irreducible_coprime` |
| Theorem 1.21: `p != 0` prime iff irreducible | `std/int/prime.ledger`, `Prime_iff_irreducible` |
| `0` is prime and not irreducible | `std/int/prime.ledger`, `Zero_is_prime`, `Zero_not_irreducible` |
| Lemma 1.2: `b|a` and `a != 0` imply `|b| <= |a|` | `std/int/absolute.ledger`, `Divisor_le_abs` |
| products: nonnegative, signs, units, zero | `std/int/order.ledger`, `Product_nonneg` through `Product_one`, and `Product_zero`; the sign series stands on primitives that read every ordered sort |
| cancellation of a nonzero integer factor | `std/int/ring.ledger`, `Cancel`: `std/algebra/ring_basic.ledger`'s `IntegralDomain_cancel_left` at `(Z, Int_add, Int_mul, 0, 1)`, through `Int_mul_mem`/`Int_mul_pre`, so `std/` proves cancellation once, at the domain |
| cancellation of a nonzero rational factor | `std/rational/ring.ledger`, `Rat_cancel`: the same `IntegralDomain_cancel_left` at `(Rat, Rat_add, Rat_mul, 0/1, 1/1)`, through `Rat_mul_mem`/`Rat_mul_pre`, so one proof serves both carriers |
| cancellation of a nonzero real factor | `std/real/ring.ledger`, `Real_cancel`: the same `IntegralDomain_cancel_left` at `(Real, Real_add, Real_mul, q - q, q - q + 1/1)` for a real `q`, through `Real_mul_mem`/`Real_mul_pre`, so one proof serves four carriers |
| cancellation of a nonzero complex factor | `std/complex/ring.ledger`, `Complex_cancel`: the fourth instance of the same `IntegralDomain_cancel_left`, at `(Complex, Complex_add, Complex_mul, 0/1 i, i - i + 1/1)`, through `Complex_mul_mem`/`Complex_mul_pre` |
| congruence mod `n` is reflexive, symmetric, transitive | `std/int/modular.ledger`, `Congruent_refl`, `_symm`, `_trans` |
| `+` and `*` are well defined on classes | `std/int/modular.ledger`, `Congruent_add`, `Congruent_mul` |
| equal classes iff congruent; `[a]_n=[r]_n` | `Class_eq_iff`, `Class_remainder` |
| `Z/0Z = Z` | `Congruent_zero` |
| every class has a representative below `n` | `Class_has_range_rep` |
| the representatives `0..n-1` are distinct | `Range_classes_distinct` |
| classes are equal or disjoint | `Classes_disjoint_or_equal` |
| exactly `n` classes, read as the indexed map | `Classes_are_indexed_by_range` |
| FTA existence | `std/int/factorization.ledger`, `FTA_existence` |
| FTA uniqueness for all signs | `std/int/factorization.ledger`, `FTA_uniqueness`; `Perm_sign` is absolute-value multiset equality plus product, a `def` |
| a literal cardinality, read as `Card(S, A, n)` | `std/set/cardinality.ledger`, `Card_classes`: `Card(Seq (Set Int), Classes(n), n)` for `0 < n` |
| classes cover the set, overlap implies equal, the quotient is a partition | `std/set/relation.ledger`, `Quotient_covers`, `Quotient_overlap`, `Quotient_is_partition` |
| a function as a functional relation, and an index map as a bijection | `std/set/function.ledger`, `Functional_on_exists`, `Functional_on_unique`, `Class_index_bijection` |
| `n = 2^v2 * 3^v3 * ...` in finite-support form, `gcd` by `min`, `lcm` by `max` | `std/int/factorization.ledger`, `Exponent_formula`; `std/int/valuation.ledger`, `Gcd_exponents`, `Lcm_exponents` |
| a class is invertible iff its representative is coprime to the modulus | `std/int/residue.ledger`, `Unit_iff_coprime` |
| a prime modulus is a field | `std/int/residue.ledger`, `Prime_imp_field` |
| the abstract algebra hierarchy: magma, semigroup, monoid, commutative monoid, group, abelian group, subgroup | `std/algebra/group.ledger`, `Magma_on` through `Subgroup_on` |
| rings, commutative rings, zero-divisors, integral domains, units, fields, subrings, ideals | `std/algebra/ring.ledger`, `Ring_on` through `Ideal_on` |
| normal subgroups; abelian implies normal | `std/algebra/finite.ledger`, `Normal_subgroup_on`, `Subgroup_of_abelian_normal` |
| subgroup order, Lagrange, and the finite-group exponent law | `std/algebra/power.ledger`, `Powers_subgroup`, `Cyclic_order_divides`, `Group_pow_order`; `std/algebra/finite.ledger`, `Lagrange` |
| Fermat's little theorem, both formulations | `std/int/fermat.ledger`, `Fermat_unit`, `Fermat` |
| RSA recovery | `std/int/rsa.ledger`, `RSA` |

## One proof per fact, one sort per proof

- A fact of a commutative ring or an ordered field is proved once and cited at each sort, which is
  what `check` takes: a citation substitutes terms and compares formulas that carry no sort. `certify`
  writes one declaration at the sort the proof resolved, so a fact cited at two sorts in the release
  set needs a declaration at each.
- The five sign and `Abs` proofs stand only on primitives that read every ordered sort: `nlinarith`'s
  product sign law, and `ring` in place of `arith`, which reads `Int` alone. Their declarations still
  resolve to `Int`, because `<` and `*` pin it.
- `<` in the statement is what keeps a sign fact off `Complex`, which has no order.
- A fact whose *statement* names `Z` is written at `Int`: `Nonneg` (`Product_nonneg`, `Abs_nonneg`),
  integrality (`Product_one`, `Positive_product_one`, `Abs_le_mul`), division with remainder, `gcd`
  and the Euclidean step, irreducibility, primality, `Abs_exists` and `Divides`.
- Trichotomy is not one of those: `Nonzero_sign`'s statement holds at every ordered sort, and its
  *proof* is what reads `Int`, through `arith`.
- `Mul_cong_left` and `Mul_cong_right` are `Int`-only: the proof reads `Int`, quantifying over `Z`
  and instantiating at `a`, and `std/rational/ring.ledger`'s pair is that proof at `Rat`,
  `std/real/ring.ledger`'s the third at `Real` and `std/complex/ring.ledger`'s the fourth at
  `Complex`; all four pairs are `docs/inventory/duplicates.md`'s.
- `Cancel`, `Rat_cancel`, `Real_cancel` and `Complex_cancel` are not copies: each is
  `IntegralDomain_cancel_left` at its own relation pair, so cancellation is proved once, at the
  domain.
- `Product_zero(a, b)`, `Rat_zero_product`, `Real_zero_product` and `Complex_zero_product` state
  one fact four ways — `a * b = 0`, `Is_op(Rat_mul, x, y, 0/1)` with `x = 0/1 || y = 0/1`, the
  same at the real zero `q - q`, and the same at the complex zero `0/1 i` — so no one of them is a
  citation of another.

## Not in `std/`

- **A cardinality term.** There is no `|A|`; `Card(S, A, n)` is a
  four-conjunct definition over a sequence whose sort the caller names, so
  `|Z/nZ| = n` is `Card_classes` and not a term.
- **A quotient sort as a term former.** A `quotient` declaration introduces a first-order quotient
  `Q` of a declared sort by a checked equivalence relation, with its class map and elimination law
  (`quotient_lift`); `std/int/modular.ledger` restates the residue classes as `Class_q(k, n)` over
  the quotient `Residue` by `ModPoint`, and proves `Classes_are_indexed_q_by_range`. The existing
  set-of-classes `Class` and `Classes_are_indexed` stay, because downstream files state them as
  sets of integers; the quotient forms are added beside them.
- **A first-class function sort.** There are no lambdas, no function equality,
  and no `funext`; a function is a functional relation over one `A` and one
  `B`.
- **An infinite product.** The exponent formula is stated over a finite
  sequence's support, not as an infinite product indexed by the irreducibles.
- **The Euclidean algorithm's terminating remainder chain.** The step
  `gcd(a,b)=gcd(b,r)` is `Is_gcd_shift`, but the finite iteration to the last
  nonzero remainder is not formalized as an algorithm.
- **A real numeral.** `Real` has no literal and no closed term: a numeral is written only where
  `+ - * = <` widen, relative to a real name. `std/real/ring.ledger` therefore writes the ring's
  identity as `q - q` and its unit as `q - q + 1/1` at a real `q`.
  `Ring_on(Real, Real_add, Real_mul, 0/1, 1/1)` itself is not statable: `In` and a `Seq` element
  unify instead of embedding, so `0/1` is refused in a triple as `cons takes a tail of sequence Rat`,
  and `nth(nil, 0)` — the only other closed candidate — is written as the integer `0` by the
  elaboration's first pass and refused the same way in the second.
- **A sign fact at `Complex`.** `nlinarith` reads `Complex` for the zero-product shape and not for
  the sign shape: the product law is every integral domain's, and the sign lemmas are an ordered
  ring's, so a step stating a sign at `Complex` is refused with `Complex is not ordered`. Nothing
  at `Complex` states `<`, so no sign fact — `Product_pos`, `Nonzero_sign`, `Abs_le_mul` — is stated
  there. Its ring, integral domain and cancellation are, in `std/complex/ring.ledger`.
- **A ring instance for a numeric carrier other than `Z`, `Rat`, `Real` and `Complex`, a field
  instance, and the unit witness.** `IntegralDomain_on` is stated over a `Ring_on` instance, so a
  further carrier needs `Add` and `Mul` triple relations to state the ring, and the totality,
  associativity, identity, inverse, commutativity and distributivity lemmas a `<_>_ring` cites to
  prove it: `Int_add` and `Int_mul` are `Z`'s, `Rat_add` and `Rat_mul` `Rat`'s, `Real_add` and
  `Real_mul` `Real`'s, `Complex_add` and `Complex_mul` `Complex`'s.
  `Field_on(Rat, Rat_add, Rat_mul, 0/1, 1/1)` is statable, but its unit conjunct has no proof: its
  witness `y` with `x * y = 1/1` is the reciprocal, `/` is the literal separator of `0/1` and `1/2`
  rather than an operator, so no term denotes the inverse of `x`, and no lemma supplies one. `Real`
  reaches `IntegralDomain_on` and stops at the same missing reciprocal, as `Complex` does.

## Chapter 3: `Ring`

`Ring_on(A,Add,Mul,zero,one)` encodes the textbook axioms as a predicate; the
lemmas below are the checked consequences. The `one in A` premise appears where
the note uses the multiplicative identity as an element: `Ring_on` asserts the
identity law on `A` but does not assert that the chosen `one` is itself in `A`.

| note statement | ledger |
| --- | --- |
| additive associativity, identity, inverse, commutativity | `std/algebra/ring.ledger`, `Ring_on`; `std/algebra/ring_basic.ledger`, projections `Ring_add_group`, `Ring_add_commutative` |
| multiplicative associativity and identity | `Ring_on`; `Ring_mul_assoc`, `Ring_mul_identity` |
| left and right distributivity | `Ring_on`; `Ring_distributive_left/right` |
| both identities are unique | `std/algebra/ring_basic.ledger`, `Ring_zero_unique`, `Ring_one_unique` (`one in A` for the multiplicative one) |
| additive inverse is unique | `Ring_add_inverse_unique` |
| `-(-a) = a` | `Ring_neg_neg` (relation form) |
| additive cancellation `a+b=a+c => b=c` | `Ring_cancel_left/right` |
| `0 * a = a * 0 = 0` | `Ring_zero_mul_left/right` |
| commutative ring, zero-divisor, integral domain, unit, field definitions | `std/algebra/ring.ledger`, `CommutativeRing_on`, `ZeroDivisor_on`, `IntegralDomain_on`, `Unit_on`, `Field_on` |
| fields are integral domains | `std/algebra/ring_basic.ledger`, `Field_imp_IntegralDomain` |
| integral-domain multiplicative cancellation for a nonzero element | `IntegralDomain_cancel_left/right` |
| an integer product is zero only if a factor is | `std/int/order.ledger`, `Product_zero`; it is `Int_integral_domain`'s third conjunct |
| a unit is a non-zero-divisor | `Unit_not_zero_divisor` |
| the inverse of a unit is unique | `Unit_inverse_unique` |
| `0` is not invertible in a nontrivial ring | `Ring_zero_not_unit` |
| `Z` is a ring | `std/int/ring.ledger`, `Int_ring` |
| `Z` is an integral domain | `std/int/ring.ledger`, `Int_integral_domain`: `Int_ring` plus `Int_mul_commutative`, `!(0 = 1)`, and `Product_zero` read through `Int_mul_pre` |
| `Z/nZ` is a ring for every `n` | `std/algebra/ring_examples.ledger`, `Classes_ring(n)` |
| `(Z/nZ)^* = { [a]_n : gcd(a,n)=1 }` | `std/int/residue.ledger`, `Unit_iff_coprime` |
| a positive prime modulus is a field | `std/int/residue.ledger`, `Prime_imp_field` |

### Chapter 3 statements not formalized

- **Scalar multiples** `3a`, `0a`, `(-3)a`: these need an integer action on the
  additive group, not a single `Ring_on` identity.
- **Arbitrary finite products and parenthesizations**: a sequence fold over the
  operation; the generic ring layer has no fold term.
- **The trivial ring and `Z/1Z`**: the one-element ring is not stated as a
  separate theorem; `Classes_ring(1)` is a ring, but no lemma says it has one
  element or `zero = one`.
- **The counterexamples** `5Z`, `N`, `Z<=0`, the empty set, and a non-domain
  with multiplicative cancellation failure: no concrete non-ring or non-domain
  carrier instance is built.
- **Matrix rings** `M_k(R)`: no matrix carrier and no finite-sum/fold term.
- **Polynomial rings** `R[x]`, `R[x,y]`, `R[x_1,...,x_n]`: no finite-support
  polynomial carrier and no convolution sum.
- **Function rings** `R^X`, and linear-transformation rings: no first-class
  function sort; a pointwise product is not a finitely written triple relation
  over an arbitrary `X`.
- **The Cartesian product ring** `R x S`: no product sort yet;
  `docs/plan/product-sort.md` adds one, and the construction is not parameterized
  here.
- **The converse "integral domain => field"**: false in general (for example
  `Z`); only the finite case would hold, and that needs a cardinality argument
  not present for a generic `Ring_on`.
- **Any numeric carrier's ring beyond `Z`, `Rat`, `Real` and `Complex`.** The four are stated; a
  fifth carrier needs its own `Add` and `Mul` triple relations and the same ten axiom lemmas.
- **Ring homomorphisms, ideals and subrings as constructions**: the predicates
  `Ideal_on` and `Subring_on` are declared, but the category-of-rings section’s
  homomorphism/projection theorems are not formalized.
