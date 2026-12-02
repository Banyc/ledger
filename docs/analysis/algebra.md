# Aluffi, *Algebra: Notes from the Underground*, Chapter 1 and §2.1–2.4

The note `notes/math/algebra/abstract/books/underground/underground.1.md` follows
Aluffi's §1.1–1.4 and §2.1–2.4. This file records which of its statements have a
checked ledger proof, and which do not.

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

## Not in `std/`

- **A literal cardinality `|Z/nZ| = n`.** There is no cardinality term; the
  indexed map `Classes_are_indexed_by_range` carries the content.
- **A general equivalence-relation theory.** The note's general statement that
  classes partition a set has no relation sort; the modular instance is checked
  in `std/int/modular.ledger`.
- **The Euclidean algorithm's terminating remainder chain.** The step
  `gcd(a,b)=gcd(b,r)` is `Is_gcd_shift`, but the finite iteration to the last
  nonzero remainder is not formalized as an algorithm.
- **The exponent formulas** `n = 2^v2 * 3^v3 * ...`, `gcd` by `min`, and `lcm`
  by `max`. These are infinite products indexed by the irreducibles, again
  outside the surface.
