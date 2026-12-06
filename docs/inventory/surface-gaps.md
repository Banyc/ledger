# Language-wide gaps

Each gap is language-wide: the fix is a kernel rule, an emitter rule or a surface
production, so no one item carries it. Every row reproduces at `main` with the
input it names.

## Kernel and emitter

| gap | shape | consequence |
| --- | --- | --- |
| unused cited premise | `nth_append_left(1, 2)` accepts a premise the step never reads | a weaker statement than the line claims |
| a numeral inside a predicate argument | `Excluded_middle(P = x = 0/1, x = x)` at `x : Real` checks and emits `fun x => x = ((0 : ℚ) / 1)`, which Lean cannot read at a real: `Application type mismatch`. `P = 0 < x` emits `fun x => (0 : ℤ) < x` | the lambda's binder carries no sort, so a numeral in the argument keeps its own row instead of the hole's; `std/real/ring.ledger:493`'s split spends `Eq_or_not` at the zero term for this reason |
| a binder repeating a parameter | a premise `all x in A: some z in A: …` cited at a parameter named `z` builds an instance whose binder the substitution renames, and the step that would state it is refused: `z is in scope, and cannot also be bound`; `z?0` is not spellable | a lemma whose parameter is named `z` cannot consume that premise: `std/real/ring.ledger` spends `q` and `std/algebra/ring_basic.ledger:623` names its witness `j` |

## Symbols with no laws

`Min`, `Max` and `Perm_sign` are `from:`-backed and have no ledger laws at all.
Any lemma concluding at one costs a `source: lean:` pin for the law it needs, which
is why the exponent corollaries cannot be converted for less than they cost
(`docs/analysis/lean-minimality.md` §2.6).
