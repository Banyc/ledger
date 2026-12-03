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
| products: nonnegative, signs, units, zero, cancellation | `std/int/order.ledger`, `Product_nonneg` through `Cancel` |
| congruence mod `n` is reflexive, symmetric, transitive | `std/int/modular.ledger`, `Congruent_refl`, `_symm`, `_trans` |
| `+` and `*` are well defined on classes | `std/int/modular.ledger`, `Congruent_add`, `Congruent_mul` |
| equal classes iff congruent; `[a]_n=[r]_n` | `Class_eq_iff`, `Class_remainder` |
| `Z/0Z = Z` | `Congruent_zero` |
| every class has a representative below `n` | `Class_has_range_rep` |
| the representatives `0..n-1` are distinct | `Range_classes_distinct` |
| classes are equal or disjoint | `Classes_disjoint_or_equal` |
| exactly `n` classes, read as the indexed map | `Classes_are_indexed_by_range` |
| FTA existence | `std/int/factorization.ledger`, `FTA_existence` |
| FTA uniqueness for all signs | `Test.Seq.FTA_uniqueness` via `source: lean:Test.Seq.FTA_uniqueness`; `Perm_sign` is absolute-value multiset equality plus product |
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

## Not in `std/`

- **A cardinality term.** There is no `|A|`; `Card(S, A, n)` is a
  four-conjunct definition over a sequence whose sort the caller names, so
  `|Z/nZ| = n` is `Card_classes` and not a term.
- **A quotient sort.** A relation is a set of Kuratowski pairs inside one `A`,
  so mixed-sort pairs and a quotient type are absent; the quotient is the set
  of classes.
- **A first-class function sort.** There are no lambdas, no function equality,
  and no `funext`; a function is a functional relation over one `A` and one
  `B`.
- **An infinite product.** The exponent formula is stated over a finite
  sequence's support, not as an infinite product indexed by the irreducibles.
- **The Euclidean algorithm's terminating remainder chain.** The step
  `gcd(a,b)=gcd(b,r)` is `Is_gcd_shift`, but the finite iteration to the last
  nonzero remainder is not formalized as an algorithm.
- **The Chapter 3 ring identities, as lemmas.** The abstract axioms are
  predicates (`Ring_on` through `Ideal_on`), but `std/` has no ring sort and no
  layer of derived identities such as `0 * a = 0` or `(-1) * (-1) = 1` for an
  arbitrary ring; only the concrete residue laws are proved.
