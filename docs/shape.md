# Shape

`ledger` checks a proof script: a numbered list of statements, each naming the rule that produced it
and the rows it read. The rule list is closed and small. Everything a user thinks of as a *tool* —
`subset`, `le`, `induction`, `transitive closure` — is a `.ledger` file proved by those rules.

## 1. Layers

| crate | holds | may see | may not see |
| --- | --- | --- | --- |
| `ast` | the wire language: terms, formulas, declarations, steps | nothing | the parser, the kernel |
| `parse` | the surface grammar (winnow) | `ast` | the kernel |
| `kernel` | sorts, substitution, the rule list, the replay | `ast` | `parse` |
| `cli` | argument parsing (clap) and printing | all three | — |

The kernel cannot see the parser, so no rule can be checked by looking at source text: a rule reads
statements only. That is the property that keeps `def` from being a proof shortcut.

There is one AST, not two. A second "core" type would need a second printer and a second
substitution engine, and the two would drift; the validated layer is a *judgement* (`normalize` then
`well_sorted`), applied to every statement at the moment it enters the replay. The cost: an
ill-sorted node is representable in memory, so every kernel entry point that takes a formula calls
`well_sorted` first, and none forgets that call — `Checker::statement` is the single place that
does.

## 2. Primitives

### 2.1 Sorts

There are two sorts and one constructor:

| sort | denotes |
| --- | --- |
| `Int` | an integer |
| `Set T` | a set whose elements have sort `T` |
| `?n` | an unsolved sort, and only ever the starting sort of a parameter |

There is no sort of sorts, and nothing quantifies over the stack. `Set (Set Int)` is a sort; there is
no `Set^n` family. A parameter's sort is a `?n` that the first use pins (`sort.rs`, union-find), so a
`def` is polymorphic in the sorts of its parameters without a type language.

The sort check exists for one soundness reason: the arithmetic oracle decides facts about integers,
so it may only be asked about integers. `well_sorted` unifies `Int` with every term the oracle will
read, which is why `arith` cannot be turned into a set-theoretic fallacy.

### 2.2 Terms

| term | formed from | sort |
| --- | --- | --- |
| `n` | an integer literal | `Int` |
| `x` | a name in scope | as bound |
| `Z` | — | `Set Int` |
| `{}` | — | `Set ?n` |
| `a + b`, `a * b` | `Int` operands | `Int` |
| `a - b` | two operands of one sort | that sort |
| `a \| b`, `a & b` | sets of one element sort | that sort |
| `power_set(a)` | a set of element sort `T` | `Set (Set T)` |
| `{x in a: F}` | a set, and a formula well sorted under `x` | the sort of `a` |

`-` is one operator with one meaning per sort: integer subtraction on `Int`, difference on `Set T`.
The elaboration decides which by the sort it unified, so the surface needs no second spelling.

### 2.3 Formulas

`false`, `!F`, `F && G`, `F || G`, `F => G`, `all x in a: F`, `some x in a: F`, and the three
atoms `a = b`, `a < b`, `a in b`. A call `P(t, ...)` is a statement on its own — it is either a
`schema` parameter of the enclosing lemma or a `def` already unfolded.

`all x in a: F` is `∀x. x ∈ a ⇒ F`, so a block opened by `intro x in a` receives `x in a` as an
assumption, and `all_elim` asks for the instance's membership as a premise. Without the two, the
quantifier would range over the element sort instead of the set, and `all x in {}: F` would prove
`F`.

### 2.4 Rules

Twenty rules, and each one either reads statements or replays a nested proof.

| rule | premises | conclusion |
| --- | --- | --- |
| `hypothesis` | a fact in scope | that fact |
| `modus_ponens` | `P`, `P => Q` | `Q` |
| `imply_intro` | block `suppose P`, ending at `Q` | `P => Q` |
| `and_intro` | `P`, `Q` | `P && Q` |
| `and_elim_l`, `and_elim_r` | `P && Q` | `P`, `Q` |
| `or_intro_l`, `or_intro_r` | `P`, `Q` | `P \|\| Q` |
| `or_elim` | `P \|\| Q`, two blocks `suppose P` / `suppose Q`, each ending at `G` | `G` |
| `all_intro` | block `intro x in a` ending at `F(x)` | `all x in a: F(x)` |
| `all_elim` | `all x in a: F(x)`, `t in a`, instance `t` | `F(t)` |
| `some_intro` | `F(t)`, witness `t` | `some x in a: F(x)` |
| `some_elim` | `some x in a: F(x)`, block `witness x in a from n` ending at `G` | `G`, if `G` omits `x` |
| `not_intro` | block `suppose P` ending at `false` | `!P` |
| `not_elim` | `P`, `!P` | `false` |
| `ex_falso` | `false` | any statement |
| `eq_refl` | — | `t = t` |
| `set_ext` | `all x in a: x in b`, `all x in b: x in a` | `a = b` |
| `arith` | — | a linear fact that cancels to a constant |
| `well_ordering` | `!(a = {})`, the set `a` | `some m in a: all n in a: m < n \|\| m = n` |

`well_ordering` is the one axiom: it is the note's primitive, and induction is derived from it rather
than assumed. Every other entry is a rule of inference, so the trusted base is the rule list plus
this one axiom.

### 2.5 What the language cannot derive

Two kinds of justification are not theorems and so are not in the language:

- **Computation.** `arith` decides `a < b` and `a = b` by cancelling the difference to a constant.
  It is an oracle, not a lemma: no finite proof of "this difference is a negative constant" is
  shorter than the cancellation, and the cancellation is code. `arith` is therefore a primitive, and
  the statement it decides is written out by the user.
- **Syntax.** Parsing, printing, and the check that a script is a script. Reading is not a fact
  about numbers or sets, so no `.ledger` file can justify it.

Everything else must be derived. A rule whose justification is a theorem and whose statement is not
in the table above is a defect in this design, not a missing feature.

## 3. Deriving

| construct | cost | why it is safe |
| --- | --- | --- |
| `def f(x) = F` | none | a macro: unfolded by `normalize` before any comparison, so it adds no assumption; a body that mentions `f` is refused |
| `lemma L: give... prove... proof...` | one checked proof | checked against the rule list; declared only after it checks, so a lemma cannot cite itself |
| `by L(...)` | the citation's premises | the cited statement is substituted and compared; the parameters are erased by substitution |

Two parameters kinds. `Param::Value` is a set or integer the caller supplies as a term.
`Param::Predicate{name, arity}` is a formula the caller supplies, and the argument must have exactly
one free variable — that variable is the hole filled by the applied term. This is what makes
induction statable at all: `P` is a meta-level parameter, so `P(n)` is substitutable, while no rule
ever quantifies over a predicate as a value.

Order is the dependency graph: a declaration may cite only earlier declarations. Recursion in `def`
is refused rather than analysed, and a lemma cannot be used before it is proved.

## 4. The library

`lib/order.ledger`, checked by `ledger check lib/order.ledger`:

| item | kind | derived from |
| --- | --- | --- |
| `Subset(A, B)` | def | — |
| `Le(a, b)` | def | — |
| `Subset_refl(A)` | lemma | `all_intro`, `hypothesis` |
| `Subset_id(A)` | lemma | citation of `Subset_refl` |
| `Zero_lt_one`, `One_lt_two` | lemma | `arith` |
| `Le_zero_zero` | lemma | `eq_refl`, `or_intro_r` |

The next entry is `Induction`, and it needs two rules the table does not yet have, for reasons that
belong to the derivation and not to the build:

| needed | statement | why induction needs it |
| --- | --- | --- |
| duality | `!(all x in a: F) = (some x in a: !F)` | the proof's last move is `!some n in N: !P(n)`, and the goal is `all n in N: P(n)` |
| congruence | `a = b && F[a] => F[b]` | replacing `l` by `l - 1` inside `P`, and `0` by `l` inside `P(0)`, are the two substitutions the contradiction turns on |

Transitive closure is the second derivation, and it needs no new rule: `power_set` and `&` are
already terms, so `^R = &{S in power_set(X x X): R <= S && S.S <= S}` is writable, given a definition
of the product and of relation composition. Both are `.ledger` files, not Rust.

## 5. Surface

```text
file          := decl*
decl          := "def" name params? "=" formula
               | "lemma" name params? ":" premise* "prove" ":" formula "proof" ":" step*
params        := "(" (param ("," param)*)? ")"
param         := name | name "/" decimal
premise       := "given" decimal ":" formula
step          := decimal "." formula "by" justification block*
block         := ("intro" name "in" term
               | "suppose" formula
               | "witness" name "in" term "from" ref) step* "end"
justification := rule ("(" refs ")")? ("[" term "]")*
               | name "(" refs ")"
               | name "(" argument ("," argument)* ")"
argument      := name "=" formula | name "=" term
ref           := decimal | "given" decimal | "assumed" decimal
formula       := disjunction ("=>" formula)?
disjunction   := conjunction ("||" conjunction)*
conjunction   := unary ("&&" unary)*
unary         := "!" unary | "all" name "in" term ":" formula
               | "some" name "in" term ":" formula | relation
relation      := "false" | "(" formula ")" | call
               | term ("=" | "<" | "in") term
call          := name "(" (term ("," term)*)? ")"
term          := product (("|" | "&" | "+" | "-") product)*
product       := atom ("*" atom)*
atom          := "{}" | "{" name "in" term ":" formula "}"
               | "power_set(" term ")" | "(" term ")" | "Z" | integer | name
```

Three statements about the addressing, which is where a proof script is easy to get wrong:

- A step's number is written by the file and required to be `1..=n` in order. The checker refuses a
  gap, so the number a reference names and the number printed are one fact.
- `given n` is the n-th premise of the enclosed lemma: stable, because premises are fixed before the
  proof starts.
- `assumed n` is the n-th assumption of the enclosed blocks, counted from the innermost block
  outward. A block's own `intro`/`suppose`/`witness` is therefore always `assumed 1`, and adding an
  earlier step never renumbers it.
- `n` is the n-th step of the current block. An outer step is reachable as `given (premises + n)`.

## 6. Command line

| verb | does | exit |
| --- | --- | --- |
| `ledger check <files...> [--quiet]` | replay every declaration | `0` all checked, `1` a refusal, `2` unreadable or unparsable |
| `ledger show <file>` | print the parsed declarations | `0`, `2` |
| `ledger rules` | print the rule list with the number of nested proofs each reads | `0` |

`ledger rules` is generated from `ast::Rule::ALL`, which is the only way a spelling becomes a rule
(`Rule::of_spelling`). Adding a rule in Rust is therefore visible in one line of that enum and in the
output of this verb.

## 7. What the build refuses

Each of these is a refusal with a message, not a silent pass:

| input | refusal |
| --- | --- |
| a `def` that mentions itself | `def R mentions itself` |
| a `def` with a predicate parameter | `a predicate parameter belongs to a lemma, not a macro` |
| arity above one for a predicate argument | `only a one-argument predicate can be instantiated` |
| a step numbered out of order | `step n comes before step m` |
| a block under a rule that reads none | `<rule> reads no nested proof` |
| a witness escaping its block | `the goal ... mentions the witness x` |
| `arith` on a difference that keeps a variable | `the difference must cancel to a constant` |
| a statement mentioning a name out of scope | `<name> is not in scope` |
| a well-sortedness failure | `<sort> is not <sort>` |

Membership in a comprehension, `t in {x in a: F}`, is **not** reduced to `t in a && F[x := t]` in
this build. The consequence is concrete: `0 in {n in Z: Le(0, n)}` cannot be proved yet, and the
useful subset of `Z` (`{n in Z: Le(0, n)}`) is therefore not in the library. The reduction is one
line of `normalize` and removes no rule; until it lands, a comprehension is a term nothing can enter.

## 8. Checks

`cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D warnings`,
`cargo nextest run --test-threads 50`, then `ax comments .` and `ax gate`.

`ax` holds the comment budget at three lines per element. The budget is why no rule is explained in
prose: a rule is carried by the closed `Rule` enum (the compiler refuses an unnamed one), by
`well_sorted` (the type refuses an ill-sorted statement), and by the tests below. The one exception
is the external facts — winnow's and clap's behaviour — which carry a citation line.

Tests are classes, not examples (`crates/cli/tests/corpus.rs`):

| class | fixture | expected |
| --- | --- | --- |
| a proved file | `file.ledger` | exit `0`, `0 refused` |
| the library itself | `lib/order.ledger` | exit `0` |
| a false step | `tampered.ledger` | exit `1`, the oracle named |
| a step out of order | `numbering.ledger` | exit `1`, both numbers named |
| a block under the wrong rule | `unsupported.ledger` | exit `1`, the rule named |
| a macro that mentions itself | `recursive.ledger` | exit `1` |
| an unreadable operand | absent path | exit `2` |
