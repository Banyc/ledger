# ledger

A proof script checker. A proof is a numbered list of statements; each statement names the rule that
produced it and the rows it read. The rule list is closed, and every convenience — subsets, order,
induction, transitive closure — is a `.ledger` file proved by that list.

`docs/shape.md` is the design. `std/` is the derived library; the trusted declarations are those
whose kind is `symbol`, `predicate`, `opaque`, `imported` or `axiom`, and `ledger primitives` lists
them.

`check` prints one line per declaration and the count that follows. A `main.ledger` is a crate root:
`check` of it reaches every module its `mod` lines reach, and each file's `use` lines bind the names
it may cite from another file. Any other file is checked alone.

```console
$ cargo run -p cli -- check std/main.ledger
std/order/mod.ledger: ok   def   Subset
...
std/int/gcd.ledger: 12 checked, 0 refused
```

`renumber` writes a file back with its steps numbered from one and the numbers its justifications
name rewritten to the step they name, so a proof that lost or gained a step numbers itself again.

Exit `0` when every declaration checks, `1` for a refusal, `2` for a file that cannot be read or
parsed.
