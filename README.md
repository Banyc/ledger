# ledger

A proof checker you can read in an afternoon, and a library of mathematics it proves.

`ledger` replays a proof script: a numbered list of statements, each naming the rule that produced it
and the steps it read. The rule list is closed. Everything else — subsets, order, induction,
divisibility, groups, rings, cardinality, permutations — is a `.ledger` file proved by that list.

## The wager

A small trusted base, and a large library built on top of it.

- **38 rules, one function each**, in `crates/kernel/src/rules/`. A rule is handed premises and
  terms already elaborated and answers yes or no; it takes no context of the replay, so it can be
  read — and doubted — on its own.
- **The kernel cannot see the parser.** No rule can look at source text, so a `def` can never become a
  proof shortcut.
- **What is trusted without proof is printed**, not hidden: `ledger primitives` lists five, each a
  decision procedure or an axiom, with the sorts it reads.
- **Nothing is attributed**: `std/` carries no `source: lean:` clause and cites no `from:` name, so
  every declaration there is a ledger definition or a ledger proof. The Lean pin is definitions only —
  `Any`, `length`, `seq_nth`, `Range`, `length_eq`, `gfold`, `powSeq` — and a guarded rule proves its own
  step in the emitted file.
- **1404 declarations, 1168 proved, 0 attributed** in `std/`: order and induction on the integers,
  gcd and prime factorisation, congruences, groups, rings, integral domains, fields, cardinality,
  permutations, RSA.
- **A second, independent checker.** `ledger certify` writes the same proof out as Lean and has Lean
  check it. The kernel and Lean are not supposed to agree because one calls the other; they agree
  because both are looking at the same mathematics. When they disagree, one of them has a bug — and
  that disagreement is the most valuable bug this project can produce.

## A proof

```
lemma Length_cons(x, xs):
  prove: length(cons(x, xs)) = 1 + length(xs)
  proof:
    1. 1 + length(xs) = 1 + length(xs) by eq_refl
```

Every step is a statement plus the rule that produced it and the rows it read —
`by ring(14, 15, 13)`, `by all_elim(3, 4) [xs]`, `by suppose(5)`. A proof is checked in one pass, and
`ledger renumber` rewrites the numbers when steps move.

## Try it

```console
$ cargo build -p cli
$ target/debug/ledger check std/main.ledger
std/algebra/group.ledger: ok   def   Group_on
...
std/data/tree.ledger: 22 checked, 0 refused
std/data/list.ledger: 18 checked, 0 refused
std/data/nat.ledger: 21 checked, 0 refused
std/data/vec.ledger: 32 checked, 0 refused
std/data/id.ledger: 8 checked, 0 refused
std/data/eq.ledger: 10 checked, 0 refused
std/data/seq.ledger: 55 checked, 0 refused

$ target/debug/ledger rules           # the closed rule list
$ target/debug/ledger primitives      # what is trusted, and the sorts each reads
$ target/debug/ledger report std/main.ledger   # what is proved here, what is attributed elsewhere
```

Exit `0` means every declaration checked, `1` a refusal, `2` a file that cannot be read or parsed.

`ledger certify` needs Lean; the pin and its instructions are in `crates/certify/lean`.

## Map

| path | what it holds |
| --- | --- |
| `crates/ast` | the wire language: terms, formulas, declarations |
| `crates/parse` | the surface grammar |
| `crates/kernel` | sorts, substitution, the rule list, the replay |
| `crates/certify` | the Lean emitter, and the gate that has Lean check it |
| `crates/cli` | the verbs: `check`, `certify`, `verify`, `report`, `rules`, `primitives`, `renumber` |
| `std/` | the library, one module per subject |
| `docs/shape.md` | the design: layers, primitives, how each construct is derived |
| `tests/` | the shape gate, the refusals, and the machinery fixtures |

## Reading order

1. `docs/shape.md` §1–§2 — the layers, the sorts, and the five primitives. Short, and it is the whole
   of the trust argument.
2. One rule file, start to finish: `crates/kernel/src/rules/equality.rs`.
3. One module, then a hard one: `std/seq/mod.ledger`, then `std/int/factorization.ledger`.

The one rule for contributions: a convenience that could be a lemma is a lemma, not Rust.
