# Quotient sorts in first-order positions, quotient value parameters, heterogeneous mutual relations

The rule list stays **38** and primitives **5**: everything below is a declaration form or
elaboration/emission generalization, never a new rule or axiom. The tree at `81e3da6d` holds **63
files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked**.
Probing the tip binary after `docs/plan/expressiveness-next22.md` leaves three first-order gaps:

- **a parameterized quotient sort is not a set constant or a declaration sort** — an unparameterized
  quotient works as a sort in a quantifier, membership and data field source in the small shapes
  below (`BitMod_all`/`BitMod_mem` check; `all d in Q` is accepted for the unparameterized `Q`), but
  `lemma Q_int_all(c : Q(Int)): prove: all d in Q(Int): d = d` and
  `lemma Q_int_mem(c : Q(Int)): prove: c in Q(Int)` both refuse `Q is not a set`. A unparameterized
  quotient sort is also not accepted as a data field or value-parameter sort: `data Wrap = wrap(BitMod)`
  refuses `wrap's field writes BitMod and BitMod is a constructor's term, not a sort`, and
  `data BoxQ(k : BitMod) = boxq` refuses `BoxQ's value parameter k is written at BitMod and no sort is
  declared by BitMod: a value parameter writes a sort`; an applied quotient sort `Q(Int)` in the same
  positions is not recognized by the schedule's declared-sort set at all;
- **a quotient cannot bind the value parameters of its base** — `data BoxV(A, n : Int) = boxv` with
  `relation SameBox(a : BoxV(A, 0), b : BoxV(A, 0)) = | any(...)` and
  `quotient Q(A, n : Int; X = BoxV(A, n), R = SameBox, q = Q_q)` refuses
  `Q's base BoxV(A, n) writes n: n is not in scope`. A constant value works (`quotient Q(A; X =
  BoxV(A, 0), ...)` checks 7 declarations in the probe and `Box_q_self`/`Box_rep_self` in the
  quotient fixture exercise value-parameterized bases), but the quotient cannot carry the base's
  value parameter as a parameter of `Q`;
- **mutual relation blocks must have identical column shapes** — `Even(n : Nat)` and
  `Odd(a : Nat, b : Nat)` in one SCC are both refused `Even and Odd state different columns, and a
  mutual block states one column shape`. Mutual relation parameters on a uniform block already check
  and emit literally (`mutual inductive Even (R : ...) ... inductive Odd (R : ...)` builds under the
  pin), and an indexed uniform mutual block checks, emits and builds; only heterogeneous column
  shapes and relation parameter lists remain refused.

The first two gaps are one subject: a quotient sort is a declared first-order carrier, so it must be
usable wherever a declared sort is read as a set or as the sort of a field/value parameter. The third
generalizes the existing mutual-block machinery from one shared telescope to one telescope per block
member.

## 1. Quotient sorts in every first-order sort position

Make a declared quotient sort — both bare (`BitMod`, `Q`) and applied to its sort parameters
(`Q(Int)`, `Q(A)`) — a declared carrier/set-constant sort everywhere a `data` sort is one:

- in statements: `all d in Q(Int): P(d)`, `some c in Q(Int): P(c)`, `c in Q(Int)` by `z_in`, equality
  and comprehension binders at the quotient sort; the kernel's `sort_of` must read
  `Term::Call(Q, args)` as the set constant `Q(args)`, not as a value/function application, and the
  emitter writes Lean's `(Set.univ : Set (Q ℤ))` / `(Set.univ : Set Q)` (the quotient sort's set
  constant is the whole universe of its Lean type);
- in `data` fields and value parameters (`data Wrap = wrap(BitMod)`, `data BoxQ(k : BitMod) = boxq`,
  and `data WrapA = wrapa(Q(Int))`): the schedule's field/value-parameter validation and emitter's
  field type read must treat a quotient sort, bare or applied, as a declared sort in scope; induction
  and matching then carry it as an ordinary payload (not recursive until a quotient sort itself has
  constructors, which it never does);
- in sort aliases and symbol/predicate signatures (`sort QI = Q(Int)`, `symbol f : Q(Int) -> Int`),
  substituting the quotient sort's arguments as an applied declared sort.

The emitted `Q`/`Q_setoid`/`Q_q`/`Q_rep` definitions stay as they are; this item changes how the
elaboration and schedule recognize the quotient sort in statements and declaration sort positions.
Fixture `tests/data/quotient_sort_positions.ledger` covers bare and parameterized quotient
quantifiers, `z_in` membership, set comprehension, a data field and a data value parameter at a
quotient sort, and a symbol signature, built under the pin. A refusal fixture pins a quotient
parameter applied at the wrong arity or with an open sort parameter that no quotient parameter binds.
No new rule is added; `Q(Int)` remains the same `Quot` type in Lean.

## 2. Value parameters on a quotient declaration

Extend the quotient header so its parameter list may bind value parameters of the base sort, in the
same `name : Sort` syntax a `data` declaration uses for value parameters:
`quotient Q(A, n : Int; X = BoxV(A, n), R = SameBox, q = Q_q)` declares `Q(A, n)`. The quotient
creator syntax already distinguishes sort parameters (`A`) from value parameters at the `data`
header; quotient sort names carry the same `Applied`/`Indexed` sort-argument shapes as `data`, and
the base's value parameters are substituted into the base sort, relation-column match, class-map and
representative signatures, generated `Q_q_eq`/`Q_rep_eq` facts, and `quotient_lift` exactly as a
`data` value parameter is. A value parameter must appear as a term of the base sort (or be a
constant of its sort) and must have a closed sort; an unresolvable free term keeps the existing
open-parameter refusal rather than guessing.

The emitted Lean is `abbrev Q (α : Type) (n : ℤ) : Type := Quot (@Q_setoid α n).r`, with the class
map `def Q_q {α : Type} (n : ℤ) (a : BoxV α n) : Q α n := ...` and representative
`Q_rep {α : Type} (n : ℤ) (c : Q α n) : BoxV α n`; the `Setoid`/`Quot` definitions and the three
checked laws stay Lean's own. A canonical form, when present, is emitted with the same value binders.
No function sort or lambda enters the surface; the value parameter is an ordinary first-order term
argument of the sort, as it already is for `data`.

Fixture `tests/data/quotient_valueparam.ledger` checks concrete and generic quotients over a
value-parameterized `BoxV`/`Vec` base, their class map and representative laws, and `quotient_lift`
over a fixed value argument, with a Lean build. A refusal fixture pins an unbound value parameter or
a term at the wrong value-parameter sort.

## 3. Heterogeneous mutual relation blocks

Generalize mutual blocks so members need not have the same column count, column sorts, or relation
parameter lists. The strongly connected block is still one SCC of mutually referencing `relation`
declarations; each relation keeps its own columns and parameters, while a clause's recursive premise
is checked against the target peer's own columns and parameter arity (not against the first member's
shape). The existing single-relation refusal for a one-way relation reference outside the block and
the non-positive/negated-premise refusal stay unchanged; a block mixing an indexed and an unindexed
family or a clause whose peer application has the wrong arity keeps its pinned refusal.

`relation_induction` eliminates a block with heterogeneous column shapes/arities by taking, in
block order, one conjunct per relation with that relation's own columns (`all a in A: ...
Relation(...) => P_i(...)`) and one given per clause across the block; the kernel checks each given
against its own relation's clause telescope and conjunct, not against a shared column list. The
emitter writes one `mutual inductive` block with each relation's own telescope/indices and
constructor cases, one `motive_i := fun <that relation's columns> _ => ...` argument per member, and
applies the recursor for each conjunct with the same block case list. A block whose members state
different relation-parameter lists is checked and emitted (moving each member's predicate parameters
into leading indices) but `relation_induction` refuses it: the indexed predicate premise would need
a universally quantified predicate variable, which the first-order formula language does not write.

Fixture `tests/data/mutual_relation_hetero.ledger` checks an `Even(n : Nat)` / `Odd(a : Nat, b :
Nat)` block with clause lemmas and a joint relation-induction lemma proving one law per relation,
and builds under the pin; a refusal fixture pins a clause whose peer application has the wrong
tuple arity. The uniform `Even`/`Odd`, indexed mutual and relation-parameter mutual fixtures stay
unchanged.

## 4. Record

After all three items, run `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50` (no Lean), `ax comments .`, `ax gate`; run the full
certify profile at the final code tip
(`LEDGER_LEAN="$PWD/crates/certify/lean" CARGO_TARGET_DIR=/var/tmp/ledger-y4-target cargo nextest run
--profile certify --run-ignored only`), record the exact run/pass/skip tally, wall time and exit,
reconcile every count in `README.md`, `docs/`, `docs/shape.md`,
`docs/analysis/lean-minimality.md`, `docs/plan/{finite,expressiveness}.md` and
`crates/cli/tests/tree.rs` with the binary, rebuild the pin if `crates/certify/lean/Ledger.lean`
moves, and report `certify: run`.

## 5. Landed record

Item 1 landed at `5e32396e`: `kernel/src/env.rs` reads a quotient `Call` as a set constant and
accepts quotient sorts in term positions, `kernel/src/schedule.rs` counts quotients as carriers and
checks their total arity in fields/value parameters and declarations, and `certify/src/translate.rs`
emits `(Set.univ : Set (Q ℤ))` / `(Set.univ : Set Q)`. `tests/data/quotient_sort_positions.ledger`
checks 57 declarations; `tests/refusals/quotient_sort_arity.ledger` pins
`IntMod is applied to 1 argument(s), and it takes 0`; CLI, certify emission and ignored Lean-build
tests cover the fixture.

Item 2 landed at `29f5bbc7`, with the canonical-form emission fix at `8e1243dc`:
`ast::Quotient` carries `value_params`, the parser accepts `Q(A, n : Sort; ...)`, the kernel binds
those parameters through the quotient base, relation columns, class map, representative, obligations
and canonical laws, and `certify/src/emit/mod.rs` emits the value binders on `Q`/`Q_setoid`/`Q_q`/
`Q_rep`/laws/canonical forms. `tests/data/quotient_valueparam.ledger` checks 13 declarations
(including `CanonBox` and its two obligations) and builds under the pin;
`tests/refusals/quotient_valueparam_{unbound,sort}.ledger` pin the unbound and wrong-sort value
parameter refusals. The emission fix types a value-parameter-indexed constructor from the enclosing
local binder, uses the step's own scope for nested proof lines, and lets `eq_subst`'s close tactic
accept a rewrite that already closed the goal.

Item 3 landed at `2c56e1a6`: a mutual SCC keeps each member's own columns, arity and relation
parameter list; `relation.rs` checks clauses against the peer's own tuple, `rules/relation.rs`
eliminates the block with one conjunct per relation at its own columns, and `emit/relation.rs`
writes each member's own telescope in one `mutual inductive` block. When members' predicate
parameter lists differ, the emitter moves each member's predicate parameters into leading indices
(one implicit constructor binder per index) and keeps the shared sort-parameter prefix, so Lean
accepts the one `mutual inductive` block. `tests/data/mutual_relation_hetero.ledger` checks 4
declarations (`Even(n : Nat)` and `Odd(a : Nat, b : Nat)` with joint `Even_Odd_refl`) and builds
under the pin; `tests/data/mutual_relation_parameters.ledger` checks 4 declarations
(`Even(P/1, n : Nat)` and `Odd(n : Nat)`, with `Odd`'s clause applying `Even(Same1, k)`), emits the
predicate index on `Even`, and builds under the pin; `tests/refusals/mutual_relation_peer_arity.ledger`
pins a peer application of the wrong tuple arity.

Value-parameterized quotient positions landed at `ad658160`: `kernel/src/env.rs` counts quotient sort
+ value parameters in `is_set_constant_term`, `certify/src/translate.rs` checks quotient set
constants and sort arguments at `params.len() + value_params.len()` and keeps value arguments as
`Sort::Indexed`, and `certify/src/emit/mod.rs` renders a quotient's `Indexed` value arguments in a
data field. `tests/data/quotient_valueparam_positions.ledger` checks 15 declarations (`Q(A, n)` in
`all`, `z_in` membership at a variable and at `3`, comprehension, data field, data value parameter,
sort alias, symbol and predicate signatures), emits `(Set.univ : Set (Q α (n)))` and
`wrapqv : Q A n → WrapQV A n`, and builds under the pin; CLI, certify emission and ignored Lean-build
tests cover it.

Reduced boundary for item 3: a block whose members state different relation parameter lists checks,
emits one Lean `mutual inductive` block and builds, but `relation_induction` refuses to eliminate it.
`tests/refusals/mutual_relation_induction_parameters.ledger` pins `Even and Odd state different
relation parameter lists, and relation_induction eliminates a block whose relations state one
relation parameter list`. Obstruction: moving the varying predicate parameters to indices makes each
constructor's predicate index a parameter of the recursor, so eliminating `Even(P, n)` at a fixed
outer `P` cannot use a case hypothesis stated at `Even(P, k)`; the proof term Lean requires would
eliminate the predicate index as a universally quantified predicate variable (measurement: the
natural given `all k: Even(Same1, k) => Odd(Nat_succ(k))` was first copied into the fixed-`P`
motive and rejected by Lean with `Application type mismatch: The argument h0 has type x✝ k but is
expected to have type P k in the application h2 k ?m.51 h0`). A first-order formula has no predicate
quantifier and this item adds no rule, so elimination over such a block is refused while the block's
checking, emission and Lean build stay enabled.

Final gates at the code tip `ad658160`: `cargo fmt --all` clean; `cargo clippy --workspace
--all-targets -- -D warnings` clean; `cargo nextest run --test-threads 50` **651 passed, 103
skipped, 0 failed, wall 202.423 s**;
`ax comments .` **0 over budget**; `ax gate` **0 findings**. `crates/certify/lean/Ledger.lean` did
not move, so the pin needed no rebuild. Tree counts stay
**63 files, 1404 declarations / 0 refused, 1168 proved / 0 attributed, 38 rules, 5 primitives, 0
unbacked**. The full certify profile at this code tip ran **103 tests: 103 passed, 651 skipped,
0 failed, wall 3237.800 s, exit 0** (`LEDGER_LEAN="$PWD/crates/certify/lean" CARGO_TARGET_DIR=
/var/tmp/ledger-y4-target cargo nextest run --profile certify --run-ignored only`); report
`certify: run`.
