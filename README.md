# ledger

A proof script checker. A proof is a numbered list of statements; each statement names the rule that
produced it and the rows it read. The rule list is closed, and every convenience — subsets, order,
induction, transitive closure — is a `.ledger` file proved by that list.

- `docs/shape.md` — the design: layers, primitives, the derivation policy, modules, the refusals
- `std/main.ledger` — the root of the derived library, and the files its `mod` lines reach:
  `std/logic/excluded_middle.ledger`, `std/order.ledger`, `std/rational.ledger`, `std/zeta.ledger`,
  `std/int/induction.ledger`, `std/int/division.ledger`, `std/int/gcd.ledger`
- `std/mathlib/mod.ledger` — the Mathlib trusted base: the one module of `std/` that may declare a
  `symbol`, a `predicate` or an `import`, so a name the library assumes is Mathlib's and not its own
- `ledger check std/main.ledger` — check every module the root's `mod` lines reach, each with the
  names its own `use` lines bind; `ledger check <other file>` checks that file alone
- `assumptions/` — the other trusted base: `assumptions/lean` and `assumptions/riemann.ledger`
- `crates/` — `ast` (wire), `parse` (winnow), `modules` (where a file's module lives), `kernel`
  (sorts, substitution, rules, replay), `cli` (clap)
- `tests/notes`, `tests/machinery`, `tests/refusals` — fixtures by the question they answer

```console
$ cargo run -p cli -- check std/main.ledger
std/main.ledger: 0 checked, 0 refused
std/logic/mod.ledger: 0 checked, 0 refused
std/order.ledger: ok   def   Subset
std/order.ledger: ok   def   Le
std/order.ledger: ok   lemma Subset_refl
std/order.ledger: ok   lemma Subset_id
std/order.ledger: ok   lemma Zero_lt_one
std/order.ledger: ok   lemma One_lt_two
std/order.ledger: ok   lemma Le_zero_zero
std/order.ledger: ok   lemma Subset_trans
std/order.ledger: 8 checked, 0 refused
std/rational.ledger: ok   lemma Zero_lt_half
std/rational.ledger: ok   lemma Half_lt_one
std/rational.ledger: ok   lemma Neg_one_lt_neg_half
std/rational.ledger: ok   lemma Neg_half_lt_zero
std/rational.ledger: ok   lemma Third_add_sixth
std/rational.ledger: ok   lemma Half_squared
std/rational.ledger: ok   lemma Half_shift
std/rational.ledger: ok   lemma Half_shift_down
std/rational.ledger: ok   lemma Half_between
std/rational.ledger: 9 checked, 0 refused
std/zeta.ledger: ok   lemma No_zero_with_real_part_above_one
std/zeta.ledger: 1 checked, 0 refused
std/int/mod.ledger: 0 checked, 0 refused
std/mathlib/mod.ledger: 0 checked, 0 refused
std/logic/excluded_middle.ledger: ok   lemma Excluded_middle
std/logic/excluded_middle.ledger: 1 checked, 0 refused
std/int/induction.ledger: ok   def   Nonneg
std/int/induction.ledger: ok   lemma Induction
std/int/induction.ledger: ok   lemma Positive
std/int/induction.ledger: ok   lemma Zero
std/int/induction.ledger: ok   lemma Nonneg_of_subset
std/int/induction.ledger: 5 checked, 0 refused
std/int/division.ledger: ok   def   Nonneg
std/int/division.ledger: ok   lemma Division
std/int/division.ledger: ok   lemma No_small_multiple
std/int/division.ledger: ok   lemma Division_unique
std/int/division.ledger: ok   lemma Division_negative
std/int/division.ledger: ok   lemma Division_negative_unique
std/int/division.ledger: 6 checked, 0 refused
std/int/gcd.ledger: ok   def   Divides
std/int/gcd.ledger: ok   def   Combinations
std/int/gcd.ledger: ok   def   Is_gcd
std/int/gcd.ledger: ok   lemma Combinations_are_nonnegative
std/int/gcd.ledger: ok   lemma Combinations_have_a_least
std/int/gcd.ledger: ok   lemma A_remainder_is_a_combination
std/int/gcd.ledger: ok   lemma A_small_combination_is_zero
std/int/gcd.ledger: ok   lemma A_least_remainder
std/int/gcd.ledger: ok   lemma Least_combination_divides
std/int/gcd.ledger: ok   lemma Every_common_divisor_divides_the_least
std/int/gcd.ledger: ok   lemma Combinations_are_not_empty
std/int/gcd.ledger: ok   lemma Gcd_is_a_combination
std/int/gcd.ledger: 12 checked, 0 refused

$ cargo run -p cli -- structure std/main.ledger
crate = main.ledger
crate::logic = logic/mod.ledger
crate::order = order.ledger
crate::rational = rational.ledger
crate::zeta = zeta.ledger
crate::int = int/mod.ledger
crate::mathlib = mathlib/mod.ledger
crate::logic::excluded_middle = logic/excluded_middle.ledger
crate::int::induction = int/induction.ledger
crate::int::division = int/division.ledger
  Excluded_middle = crate::logic::excluded_middle::Excluded_middle
crate::int::gcd = int/gcd.ledger
  Excluded_middle = crate::logic::excluded_middle::Excluded_middle
```

Exit `0` when every declaration checks, `1` for a refusal, `2` for a file that cannot be read or
parsed.
