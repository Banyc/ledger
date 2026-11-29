# ledger

A proof script checker. A proof is a numbered list of statements; each statement names the rule that
produced it and the rows it read. The rule list is closed, and every convenience — subsets, order,
induction, transitive closure — is a `.ledger` file proved by that list.

- `docs/shape.md` — the design: layers, primitives, the derivation policy, the refusals
- `lib/order.ledger`, `lib/induction.ledger` — the derived library
- `crates/` — `ast` (wire), `parse` (winnow), `kernel` (sorts, substitution, rules, replay), `cli` (clap)

```console
$ cargo run -p cli -- check lib/order.ledger lib/induction.ledger
lib/order.ledger: 7 checked, 0 refused
lib/induction.ledger: 2 checked, 0 refused
```

```text
def Subset(A, B) = all x in A: x in B

lemma Subset_refl(A):
  prove: Subset(A, A)
  proof:
    1. all x in A: x in A by all_intro
      intro x in A
      1. x in A by hypothesis(assumed 1)
      end
```

Exit `0` when every declaration checks, `1` for a refusal, `2` for a file that cannot be read or
parsed.
