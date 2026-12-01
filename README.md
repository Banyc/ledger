# ledger

A proof script checker. A proof is a numbered list of statements; each statement names the rule that
produced it and the rows it read. The rule list is closed, and every convenience — subsets, order,
induction, transitive closure — is a `.ledger` file proved by that list.

- `docs/shape.md` — the design: layers, primitives, the derivation policy, modules, the refusals
- `std/main.ledger` — the root of the derived library, and the files its `mod` lines reach:
  `std/logic/excluded_middle.ledger`, `std/order.ledger`, `std/rational.ledger`, `std/zeta.ledger`,
  `std/int/induction.ledger`, `std/int/division.ledger`, `std/int/gcd.ledger`
- `std/mathlib/mod.ledger` — the Mathlib trusted base: the one module of `std/` that may declare a
  `symbol`, a `predicate`, an `opaque` or an `import`, so a name the library assumes is Mathlib's and
  not its own
- `assumptions/` — the other trusted base: `assumptions/lean` and `assumptions/riemann.ledger`
- `crates/` — `ast` (wire), `parse` (winnow), `modules` (where a file's module lives), `kernel`
  (sorts, substitution, rules, replay), `cli` (clap)
- `tests/notes`, `tests/machinery`, `tests/refusals` — fixtures by the question they answer

`check` prints one line per declaration and the count that follows. A `main.ledger` is a crate root:
`check` of it reaches every module its `mod` lines reach, and each file's `use` lines bind the names
it may cite from another file. Any other file is checked alone.

```console
$ cargo run -p cli -- check std/main.ledger
std/main.ledger: 0 checked, 0 refused
std/order.ledger: ok   def   Subset
std/order.ledger: ok   def   Le
...
std/int/gcd.ledger: ok   lemma Gcd_is_a_combination
std/int/gcd.ledger: 12 checked, 0 refused

$ cargo run -p cli -- structure std/main.ledger
crate = main.ledger
crate::logic = logic/mod.ledger
crate::order = order.ledger
...
crate::int::gcd = int/gcd.ledger
  Excluded_middle = crate::logic::excluded_middle::Excluded_middle
```

`renumber` writes a file back with its steps numbered from one and the numbers its justifications
name rewritten to the step they name, so a proof that lost or gained a step numbers itself again.

Exit `0` when every declaration checks, `1` for a refusal, `2` for a file that cannot be read or
parsed.
