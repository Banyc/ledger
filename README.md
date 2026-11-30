# ledger

A proof script checker. A proof is a numbered list of statements; each statement names the rule that
produced it and the rows it read. The rule list is closed, and every convenience — subsets, order,
induction, transitive closure — is a `.ledger` file proved by that list.

- `docs/shape.md` — the design: layers, primitives, the derivation policy, modules, the refusals
- `lib/order.ledger`, `lib/int/induction.ledger`, `lib/rational.ledger`, `lib/zeta.ledger`,
  `lib/int/division.ledger`, `lib/int/gcd.ledger` — the derived library
- `crates/` — `ast` (wire), `parse` (winnow), `modules` (where a file's module lives), `kernel`
  (sorts, substitution, rules, replay), `cli` (clap)
- `tests/notes`, `tests/machinery`, `tests/refusals` — fixtures by the question they answer

```console
$ cargo run -p cli -- check lib/order.ledger lib/int/induction.ledger lib/rational.ledger lib/zeta.ledger lib/int/division.ledger lib/int/gcd.ledger
lib/order.ledger: ok   def   Subset
lib/order.ledger: ok   def   Le
lib/order.ledger: ok   lemma Subset_refl
lib/order.ledger: ok   lemma Subset_id
lib/order.ledger: ok   lemma Zero_lt_one
lib/order.ledger: ok   lemma One_lt_two
lib/order.ledger: ok   lemma Le_zero_zero
lib/order.ledger: ok   lemma Subset_trans
lib/order.ledger: 8 checked, 0 refused
lib/int/induction.ledger: ok   def   Nonneg
lib/int/induction.ledger: ok   lemma Induction
lib/int/induction.ledger: ok   lemma Positive
lib/int/induction.ledger: ok   lemma Zero
lib/int/induction.ledger: ok   lemma Nonneg_of_subset
lib/int/induction.ledger: 5 checked, 0 refused
lib/rational.ledger: ok   lemma Zero_lt_half
lib/rational.ledger: ok   lemma Half_lt_one
lib/rational.ledger: ok   lemma Neg_one_lt_neg_half
lib/rational.ledger: ok   lemma Neg_half_lt_zero
lib/rational.ledger: ok   lemma Third_add_sixth
lib/rational.ledger: ok   lemma Half_squared
lib/rational.ledger: ok   lemma Half_shift
lib/rational.ledger: ok   lemma Half_shift_down
lib/rational.ledger: ok   lemma Half_between
lib/rational.ledger: 9 checked, 0 refused
lib/zeta.ledger: ok   lemma No_zero_with_real_part_above_one
lib/zeta.ledger: 1 checked, 0 refused
lib/int/division.ledger: ok   def   Nonneg
lib/int/division.ledger: ok   lemma Division
lib/int/division.ledger: ok   lemma No_small_multiple
lib/int/division.ledger: ok   lemma Division_unique
lib/int/division.ledger: ok   lemma Division_negative
lib/int/division.ledger: ok   lemma Division_negative_unique
lib/int/division.ledger: 6 checked, 0 refused
lib/int/gcd.ledger: ok   def   Divides
lib/int/gcd.ledger: ok   def   Combinations
lib/int/gcd.ledger: ok   def   Is_gcd
lib/int/gcd.ledger: ok   lemma Combinations_are_nonnegative
lib/int/gcd.ledger: ok   lemma Combinations_have_a_least
lib/int/gcd.ledger: ok   lemma A_remainder_is_a_combination
lib/int/gcd.ledger: ok   lemma A_small_combination_is_zero
lib/int/gcd.ledger: ok   lemma A_least_remainder
lib/int/gcd.ledger: ok   lemma Least_combination_divides
lib/int/gcd.ledger: ok   lemma Every_common_divisor_divides_the_least
lib/int/gcd.ledger: ok   lemma Combinations_are_not_empty
lib/int/gcd.ledger: ok   lemma Gcd_is_a_combination
lib/int/gcd.ledger: 12 checked, 0 refused

$ cargo run -p cli -- structure tests/machinery/tree/main.ledger
crate = main.ledger
  Nonneg = crate::order::Nonneg
  Ring = crate::ring::Ring
crate::order = order.ledger
  Root = crate::Root
crate::ring = ring.ledger
  Divides = crate::order::integer::Divides
crate::order::integer = order/integer.ledger
  Nonneg = crate::order::Nonneg
```

Exit `0` when every declaration checks, `1` for a refusal, `2` for a file that cannot be read or
parsed.
