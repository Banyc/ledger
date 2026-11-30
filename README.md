# ledger

A proof script checker. A proof is a numbered list of statements; each statement names the rule that
produced it and the rows it read. The rule list is closed, and every convenience — subsets, order,
induction, transitive closure — is a `.ledger` file proved by that list.

- `docs/shape.md` — the design: layers, primitives, the derivation policy, modules, the refusals
- `lib/order.ledger`, `lib/int/induction.ledger`, `lib/rational.ledger`, `lib/zeta.ledger`,
  `lib/int/division.ledger` — the derived library
- `crates/` — `ast` (wire), `parse` (winnow), `modules` (where a file's module lives), `kernel`
  (sorts, substitution, rules, replay), `cli` (clap)
- `tests/notes`, `tests/machinery`, `tests/refusals` — fixtures by the question they answer

```console
$ cargo run -p cli -- check lib/int/division.ledger
lib/int/division.ledger: ok   def   Nonneg
lib/int/division.ledger: ok   lemma Division
lib/int/division.ledger: ok   lemma No_small_multiple
lib/int/division.ledger: ok   lemma Division_unique
lib/int/division.ledger: ok   lemma Division_negative
lib/int/division.ledger: ok   lemma Division_negative_unique
lib/int/division.ledger: 6 checked, 0 refused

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
