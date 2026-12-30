# What is left of first-order expressiveness, after explicit fallbacks and value-parameter relation columns

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The tree holds **63 files, 1404 declarations / 0 refused, 1168 proved /
0 attributed, 38 rules, 5 primitives, 0 unbacked** at `9179ffa3`. The last plan removed every hidden
`nth`/`the` default (explicit fallback terms at every first-order element sort) and landed relation
columns at value-parameterized declared sorts. Probing the tip binary after that plan found four
remaining first-order shapes, each measured:

- **a value-parameterized declared sort at a concrete sort argument does not instantiate its sort
  parameter** — `data BoxV(A, x : Int) = boxv` checks, and `def M : BoxV(A, 3) = BoxV_boxv` checks,
  but `def M : BoxV(Int, 3) = BoxV_boxv` refuses `def M writes result BoxV(Int, 3), and its body is
  BoxV[@p0]`; `lemma L: prove: BoxV_boxv in BoxV(Z, 3) by z_in` refuses `BoxV is applied to Z, and
  BoxV's parameter A is written for the declaration's own`; and with
  `data Wrap(A) = wrap(BoxV(A, 3))`, `def W : Wrap(Int) = Wrap_wrap(BoxV_boxv)` refuses `def W
  writes result Wrap(Int), and its body is Wrap`. The constructor result sort and the set constant
  retain the declaration's parameter name `A` instead of instantiating it at the concrete argument;
- **index terms in data declarations are not normalized through `let`, `cond`, or `match`** —
  `data Nat = zero | succ(Nat)` with `data D(A, n : Nat) = d at n = let j = Nat_zero in
  Nat_succ(j)` refuses `D's constraint `n = let j = Nat_zero in Nat_succ(j)` writes let j =
  Nat_zero in Nat_succ(j), which is no constructor application at the index sort Nat: a
  declared-sort index compares constructors of its own sort`; `cond(0 = 1, Nat_zero,
  Nat_succ(Nat_zero))` refuses the same way; `data D(n : Int) = d at n = let j = 1 in 2` and
  `cond(0 = 1, 0, 1)` refuse `an Int index constraint is integer arithmetic over Int variables and
  numerals`; a computed field index `data Wrap = wrap(Vec(Int, let j = Nat_zero in j))` refuses
  `wrap's field writes Vec(Int, let j = Nat_zero in j) and its term `let j = Nat_zero in j` is no
  term at Nat, Vec's term component 0`; and the relation indexed column `relation R(v : Vec(Int, let
  j = Nat_zero in j)) = | base: R(Vec_vnil)` refuses `R's clause base closes at Vec_vnil, which is
  Vec[Nat_zero], and its column v is written at Vec(Int, let j = Nat_zero in j): the value's index
  does not match the clause's index`. A direct decided `match` (`match Nat_zero with | zero =>
  Nat_zero | succ(k) => k`) already normalizes, while a symbolic `match` on a variable stays
  refused. The same `let`/`cond` expressions already pass in a definition's result sort (`def
  IdV(v : Vec(A, n)) : Vec(A, let k = n in k) = v` and `cond(0 = 1, Nat_zero, n)`) because
  `env::normalize` reduces them while `schedule::IndexNormalizer` leaves them written;
- **mutual inductive relations are refused as a cycle** — `data Nat = zero | succ(Nat)` with two
  `relation` declarations `Even(n : Nat)` (clauses `Even(Nat_zero)` and `Odd(k) =>
  Even(Nat_succ(k))`) and `Odd(n : Nat)` (clause `Even(k) => Odd(Nat_succ(k))`) refuses both
  declarations with `Even refers to itself through another declaration` and `Odd refers to itself
  through another declaration`. Mutual `data` blocks and mutual `def` blocks already check and emit
  Lean `mutual inductive`/`mutual … end`; relations are still scheduled one at a time and a
  backward clause reference is the ordinary forward-reference refusal;
- **a quotient base must be a declared sort** — a relation over `Int`
  (`relation R(a : Int, b : Int) = | base(a : Int): R(a, a)`) and
  `quotient Q(X = Int, R = R, q = q)` refuses `Q names Int as its base, and Int is no declared
  sort`. The quotient declaration accepts only a bare declared sort name; `Int`, `Rat`, `Real`,
  `Complex`, `Any`, `Set`/`Seq`/product sorts and declared sorts at concrete sort/value arguments
  are not available as quotient bases, although relations already have columns at every
  first-order sort and Lean's `Quot` takes any `Type`.

Already working at the baseline (so not gaps): explicit `nth`/`the` fallbacks at every first-order
sort; relation columns at value-parameterized (`Tagged(A, x)`) and value-parameter+index
(`TV(A, x, n)`) declared sorts with multiple earlier columns and compound value terms; `let`,
`cond` and `match` in definition result sorts; concrete sort arguments in non-value-parameterized
declared sorts (`List2(Int)`, `Tree(Int)`, `Vec(Int, Nat_succ(n))`) including matching, induction
and Lean; `match` on indexed families; mutual `data`, mutual definitions and mutual measures; and
the first-order boundary stays unchanged: no function sort, lambdas, `funext`, quantification over
functions/relations/recursive predicates, literal compound-sort indices, `Set` fields of recursive
sorts, coinduction, propositional index equality, or decision beyond the five primitives.

## 1. Concrete sort arguments and value parameters on declared-sort constructor terms

Make a value-parameterized declared sort's constructor term and set constant instantiate its sort
parameters at the supplied sort arguments as well as its value parameters at their terms. The
constructor result sort of `BoxV` at `(Int, 3)` is `BoxV(Int, 3)`, its set constant
`BoxV(Z, 3)` names the same sort, and a constructor application in a definition result, a nested
constructor field and a membership/unified expected sort is checked against that instantiated sort
rather than against the declaration's parameter name `A` or an unconstrained value metavariable.
Then `def M : BoxV(Int, 3) = BoxV_boxv`, `def M : BoxV(A, 3) = BoxV_boxv`, `BoxV_boxv in
BoxV(Z, 3)` by `z_in`, `Wrap_wrap(BoxV_boxv)` at `Wrap(Int)` when `data Wrap(A) =
wrap(BoxV(A, 3))`, and a definition body `def W : Wrap(Int) = Wrap_wrap(BoxV_boxv)` check; the
emitted Lean writes `BoxV ℤ 3` and the constructor's sort parameters and value parameters in their
declaration order. Existing generic `BoxV(A, x)` statements and relation columns stay accepted, and
a constructor whose sort/value arguments cannot be determined from the expected sort and fields
keeps its existing refusal rather than guessing a parameter. Fixture `tests/data/concrete_valueparam.ledger`
pinned in the CLI and certify tests with a Lean build; a refusal where an unresolvable value
parameter remains is pinned. The landed kernel mints fresh sort metavariables for a constructor's
parameters so an expected sort can bind the concrete arguments (`BoxV(Int, 3)`), while the emitter
keeps the recorded instantiation; `tests/data/concrete_valueparam.ledger` checks 23 declarations,
and `tests/refusals/set_constant_parameter.ledger` pins the unresolved-parameter refusal.

## 2. Normalize `let`, `cond`, and `match` in declaration index terms

Extend `schedule::IndexNormalizer` (the normalizer that already unfolds definitions in data
constraints, field sorts and relation column indices) to expand `let` substitutionally and reduce
`cond` and `match` when the condition or scrutinee reduces to a decided term, using the same
reduction rules `env::normalize` reads for definition result sorts. Then:
- `data D(A, n : Nat) = d at n = let j = Nat_zero in Nat_succ(j)`,
  `cond(0 = 1, Nat_zero, Nat_succ(Nat_zero))`, and
  `match Nat_zero with | zero => Nat_zero | succ(k) => k` all normalize to `Nat_zero` or
  `Nat_succ(Nat_zero)` and check;
- `data D(n : Int) = d at n = let j = 1 in 2` and `cond(0 = 1, 0, 1)` normalize to `2` and `1` and
  check;
- computed field index `data Wrap = wrap(Vec(Int, let j = Nat_zero in j))` and indexed relation
  column `R(v : Vec(Int, let j = Nat_zero in j))` normalize their index before the field and clause
  match, so the constructor clauses unify at `Nat_zero`;
- an undecided `cond` (a condition no premise or ground equality decides), an unreduced `match`
  on a variable, and a `let` binding a non-value or capturing term keep the existing refusal
  naming the term and index sort; no term is guessed and no new rule is introduced.

The same normalized index is what the emitter writes into the underlined Lean index term.
Fixture `tests/data/index_normalized.ledger` pins the Nat, Int, field and relation forms in CLI and
certify tests with a Lean build; refusal fixtures pin an undecided `cond` and a symbolic `match`.
The normalizer expands `let` substitutionally, decides `cond` when both sides are ground integers,
and reduces a decided `match` in data constraints, computed field indices and relation columns;
`tests/data/index_normalized.ledger` checks 16 declarations, and
`tests/refusals/index_{cond_undecided,match_symbolic}.ledger` pin the undecided and symbolic cases.

## 3. Mutual inductive relations

Group mutually recursive `relation` declarations into one strongly connected block, as `data` and
`def` already are: two relations whose clauses refer to one another (directly or through a chain)
are checked as one block, their clauses' mutual recursive premises are each checked against the
relation being applied, and the generated Lean is one `mutual inductive` block with each
relation's constructor telescope and `inductive.autoPromoteIndices` off as for a single relation.
The existing 38-rule list is unchanged: extend the one elimination rule `relation_induction` so a
mutual block is eliminated by a joint motive list or by one call per block relation with the other
block motives supplied as parameters, exactly as `data_induction` reads a mutual `data` block's
joint principle, and emit the mutually recursive recursor clauses with the same positive-occurrence
and well-foundedness state the single-relation form has. Then `Even`/`Odd` check, their clause
introductions are named lemmas as before, `relation_induction` proves laws about both, and the
emitted `mutual inductive` builds under the pin. A one-way forward relation reference outside an
SCC, a relation whose clause assumes a negated occurrence, and a block mixing relation arities or
parameter sorts keep their existing refusals. Fixture `tests/data/mutual_relation.ledger` pinned in
the CLI and certify tests with a Lean build; a refusal fixture pins a non-positive mutual clause.

The landed form schedules each strongly connected component of mutually referencing relations as one
block (`schedule::Order::relation_groups`); a singleton keeps the existing single-relation path. A
clause premise may apply the relation itself or a peer in the same block, any other relation is
refused with the existing own-application wording, and a mutual block requires one column shape and
one relation-parameter list. `relation_induction` takes the conjunction of one motive implication per
block relation and one given per clause in block order, and emits one recursor application per
conjunct (one `motive_i` lambda per relation) beside one `mutual inductive` block. The fixture checks
5 declarations, and `tests/refusals/mutual_relation_{negative,forward,columns}.ledger` pin the
non-positive, outside-block forward and column-shape refusals.

## 4. Quotient of any first-order sort

Generalize the `quotient` declaration's base from a bare declared sort to a first-order sort
expression: `Int`, `Rat`, `Real`, `Complex`, `Any`, `Set T`, `Seq T`, `T * U`, a declared sort at
its own or concrete sort/value arguments, and a sort alias. A quotient's relation columns are
checked at that base sort as any relation's are; the declaration carries the base sort's sort
parameters into the quotient sort's parameters (so `quotient Q(A; X = Seq A, R = SeqEq, q =
Seq_q)` gives `Q(A)`), or rejects an open parameter no syntax can bind with the existing sort
parameter message. The emitted Lean is still `Quot` over a `Setoid` with the checked three laws,
the class map, representative and optional canonical form; `quotient_lift` emits Lean's `Quot.lift`
for any first-order base, and no function sort or lambda enters the surface. Then a quotient of
`Int`, `Set Int`, `Seq Int`, `Int * Rat`, `List2(Int)` and a value-parameterized sort at a fixed
parameter checks, emits and builds under the pin; a quotient base with an unresolved sort parameter,
a malformed base sort, or a relation column at another base keeps its pinned refusal. Fixture
`tests/data/quotient_bases.ledger` pinned in CLI and certify tests with a Lean build; refusal
fixtures pin a mismatched relation column sort and an unbound base parameter.

The landed `Quotient` carries a `SortName` base and an optional leading parameter list
(`quotient Q(A, B; X = Base, R = Rel, q = map)`); its quotient sort is `Q(A, B)` when parameters are
written and the class map, representative, generated laws and `quotient_lift` instantiate the base
parameters by matching the relation or argument sort. The base checker refuses an open parameter
not in the list, a malformed or wrong-arity applied sort, and a relation column at another sort;
`quotient_bases.ledger` checks 43 declarations across `Int`, `Set Int`, `Seq Int`, `Int * Rat`,
`List2(Int)`, `BoxV(Int, 3)`, `Q(A)` with `Seq A`, and `quotient_lift` over `List2(Int)` and the
parameterized `Q`. The emitted `Quot`/`Setoid` declarations parenthesize a base type with spaces,
parameterize `Q` and its laws, omit membership proofs for a `Seq` base, and build under the pin.
The refusals are `tests/refusals/quotient_base_{column,malformed,parameter}.ledger`.

## 5. Record

After all four items, run `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50` (no Lean), `ax comments .`, `ax gate`; run the
full certify profile at the tip
(`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile certify --run-ignored only`),
record its exact run/pass/skip tally, wall time and exit, reconcile every count in `README.md`,
`docs/`, `docs/shape.md`, `docs/analysis/lean-minimality.md`, `docs/plan/{finite,expressiveness}.md`
and `crates/cli/tests/tree.rs` with the binary, rebuild the pin if `crates/certify/lean/Ledger.lean`
moves, and report `certify: run`.

**Landed and recorded.** The four items landed in `eed5ac94` (concrete-valueparam), `10fdc7a7`
(index-normalized), `28505453` (mutual-relations), and `9865d6de` (quotient-bases), with the
backed-carrier symbol emission correction in the final record change. The rule list is unchanged at
**38** and primitives at **5**; `std/` is untouched, so the binary measures the same **63 files,
1404 declarations / 0 refused, 1168 proved / 0 attributed, 0 unbacked**. Each new fixture is pinned
in the CLI and certify tests with a Lean build: `concrete_valueparam.ledger` (23 checked),
`index_normalized.ledger` (16 checked), `mutual_relation.ledger` (5 checked), and
`quotient_bases.ledger` (43 checked). The refusal fixtures
`set_constant_parameter.ledger`, `index_cond_undecided.ledger`, `index_match_symbolic.ledger`,
`mutual_relation_{negative,forward,columns}.ledger`, and
`quotient_base_{column,malformed,parameter}.ledger` all keep their pinned messages; every existing
first-order boundary refusal fixture still refuses with its message.

Gates at the final tree: `cargo fmt --all`; `cargo clippy --workspace --all-targets -- -D warnings`
(exit 0); `cargo nextest run --test-threads 50` (**639 passed, 98 skipped**, wall 175.108 s, exit 0);
`ax comments .` (0 over budget, 3529 measured, 112 files); `ax gate` (0 findings). `crates/certify/lean/Ledger.lean`
did not move, so the pin was not rebuilt. `ledger rules` prints 38 and `ledger primitives` 5;
`ledger check std/main.ledger` checks 63 files / 1404 declarations / 0 refused, `ledger report
std/main.ledger` ends `tree: 1168 proved, 0 attributed`, and `ledger check std/main.ledger --audit`
reports 0 unbacked.

Full certify profile at the final code tip (before this documentation record):
`LEDGER_LEAN="$PWD/crates/certify/lean" CARGO_TARGET_DIR=/var/tmp/ledger-y4-target cargo nextest run
--profile certify --run-ignored only` — **98 tests run, 98 passed, 639 skipped**, wall **3058.806 s**
(shell elapsed 3059 s), **exit 0**. **certify: run**.
