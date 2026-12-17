# Language-wide gaps

Each gap is language-wide: the fix is a kernel rule, an emitter rule or a surface
production, so no one item carries it. Every row reproduces at `main` with the
input it names.

## Kernel and emitter

| gap | shape | consequence |
| --- | --- | --- |
| unused cited premise | `comprehend_out(1, 2)` accepts a premise the step never reads (the measured example was `nth_append_left(1, 2)`, retired) | a weaker statement than the line claims |
| a binder repeating a parameter | a premise `all x in A: some z in A: …` cited at a parameter named `z` builds an instance whose binder the substitution renames, and the step that would state it is refused: `z is in scope, and cannot also be bound`; `z?0` is not spellable | a lemma whose parameter is named `z` cannot consume that premise: `std/real/ring.ledger` spends `q` and `std/algebra/ring_basic.ledger:623` names its witness `j` |
