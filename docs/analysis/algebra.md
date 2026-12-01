# Aluffi, *Algebra: Notes from the Underground*, Chapter 1 and §2.1–2.4

The note `notes/math/algebra/abstract/books/underground/underground.1.md` follows
Aluffi's §1.1–1.4 and §2.1–2.4. This file records which of its statements have a
checked ledger proof, and which do not.

| note statement | ledger |
| --- | --- |
| well-ordering of `Z>=0` | the `well_ordering` axiom |
| induction from well-ordering | `std/int/induction.ledger` |
| division with remainder, unique | `std/int/division.ledger` |
| `gcd(a,b)` is a linear combination | `std/int/gcd.ledger`, `Gcd_is_a_combination` |
| `gcd(a,b)=1` iff `1` is a combination | `std/int/euclid.ledger`, `Combination_of_coprime`, `Coprime_of_combination` |
| Euclid's lemma: `a|bc` and `gcd(a,b)=1` imply `a|c` | `std/int/euclid.ledger`, `Euclid` |
| Euclidean step: `gcd(a,b)=gcd(b,r)` when `a=bq+r` | `std/int/euclid.ledger`, `Is_gcd_shift`, `Is_gcd_unshift` |
| Lemma 1.18: an irreducible `p` not dividing `b` is coprime to `b` | `std/int/prime.ledger`, `Irreducible_coprime` |
| congruence mod `n` is reflexive, symmetric, transitive | `std/int/modular.ledger`, `Congruent_refl`, `_symm`, `_trans` |
| `+` and `*` are well defined on classes | `std/int/modular.ledger`, `Congruent_add`, `Congruent_mul` |
| equal classes iff congruent; `[a]_n=[r]_n` | `Class_eq_iff`, `Class_remainder` |
| `Z/0Z = Z` | `Congruent_zero` |
| every class has a representative below `n` | `Class_has_range_rep` |
| the representatives `0..n-1` are distinct | `Range_classes_distinct` |

## Not in `std/`

- **Lemma 1.2**, `b|a` and `a != 0` imply `|b| <= |a|`. The statement is
  expressible once absolute value is defined, but `std/` has no absolute-value
  lemmas yet.
- **Theorem 1.21**, `p != 0` prime iff irreducible. The statement is expressible
  (`std/int/prime.ledger` defines both); the missing step is that `x*y=1` forces
  `x=1` or `x=-1`. The three arithmetic oracles do not decide that, so it needs
  its own proof over the ordering.
- **The fundamental theorem of arithmetic.** Its finite product
  `n = q_1 * ... * q_r` and the uniqueness-up-to-reordering clause need a
  sequence or a finite-product term. The surface has neither, so the theorem
  cannot be stated in `std/` as the book states it.
- **`Z/nZ` has exactly `n` elements.** There is no cardinality term. The two
  facts that carry the content without cardinality are `Class_has_range_rep`
  and `Range_classes_distinct`.
- **The exponent formulas** `n = 2^v2 * 3^v3 * ...`, `gcd` by `min`, and `lcm`
  by `max`. These are infinite products indexed by the irreducibles, again
  outside the surface.
