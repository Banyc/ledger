# What is left of first-order expressiveness, after the fresh index variable and `let`

> Historical tally: the counts in this file are those at the end of next14 (1348 declarations, 1136
> proved, 38 rules), superseded by `docs/plan/expressiveness-next15.md` §Final tally (1383
> declarations, 1155 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a constructor's fresh index variable (the `Fin`
form) and the local abbreviation `let`. Probing the tip binary for this plan found two remaining
surface gaps around sorts, each measured:

- **a field's sort at a numeral index of a declared sort** — `data Nat = zero | succ(Nat)` with
  `data Vec(A, n : Nat) = vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)` and
  `data Box(A) = box(v : Vec(A, 3))` refuses with `box's field writes v : Vec(A, 3) and its term 3
  has sort Int, and Vec's term component 0 is Nat`, while `v : Vec(A, 3)` in a **lemma statement**
  checks and the `Int`-indexed `VecI(A, 3)` in a field checks: a numeral in a field sort's index
  position is read as an `Int` literal and does not meet a declared-sort index, though the same
  writing in a statement does;
- **no sort alias** — `sort V0(A) = Vec(A, Nat_zero)` is a parse error (`a declaration was
  expected`), and `def V0(A) = Vec(A, Nat_zero)` is a term definition, so `v : V0(A)` refuses: a
  long indexed sort such as `Vec(A, Nat_succ(Nat_succ(Nat_zero)))` cannot be named and reused as a
  sort.

Already working at the tip (so not gaps): `Push0(a, v : Vec(A, Nat_zero)) : Vec(A,
Nat_succ(Nat_zero))`, `Set (Set (Vec(A, Nat_zero)))` in a statement, `Fin` and its fresh index
variable, `let`, and `data` with a field at a computed `Int` index (`VecI(A, k + 1)`).

## 1. A numeral at a declared-sort index in every position

Let a numeral in an index position elaborate at the index sort consistently — in a field sort, a
declaration constraint, a lemma statement and a constructor application alike: `Vec(A, 3)` reads
`3` as the declared sort's value (`Nat_succ(Nat_succ(Nat_succ(Nat_zero)))`), the same way the lemma
statement already does and the way `VecI(A, 3)` reads `3` at `Int`. The numeral must still be
type-checked at the index sort (a numeral at a sort with no literal form is refused with a pinned
message: the index sort is not `Int` and has no numeral), and the emitted Lean writes the declared
sort's constructor chain (or a numeral the pin accepts at that sort). Fixture
`tests/data/index_numeral.ledger` (`Box(A) = box(v : Vec(A, 3))`, a field at a numeral index, a
statement and a constructor application at the same numeral), pinned in the CLI and certify tests
with a Lean build. Refusals pinned: a numeral at a declared sort with no numeral form, and a
numeral whose value cannot be read at the index sort.

## V1 measured

**Landed, complete.** A numeral in an index position at a declared data sort reads that sort's
constructor chain in every position — `data` field sorts, constructor constraints, lemma statements,
definition signatures, proof steps and indexed-family term applications. The reading is structural
(`Data::numeral_reading`): a declared sort has a numeral form exactly when it has two constructors,
one nullary and one unary recursive at the declaration's parameters; a nonnegative `n` becomes the
nullary constructor wrapped in the unary recursive constructor `n` times (`3` is
`Nat_succ(Nat_succ(Nat_succ(Nat_zero)))`), recognised by constructor shape and never by the name
`Nat`. `Int` indices keep their literal, so `VecI(A, 3)` is unchanged.
`ast::numeral::normalize_numeral_declaration` runs over the scheduled declarations with all declared
sorts in scope before the kernel replay and before emission, so every position carries one chain and
the kernel and Lean see the same sort. A literal at a declared sort with no numeral form and a
negative literal at a declared sort are refused; `Set`/`Seq` and other non-term index sorts keep
the existing index-sort refusals.

**Surface as written.** `data Nat = zero | succ(Nat)`, `data Vec(A, n : Nat) = vnil at n =
Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)`, `data Three(A, n : Nat) = three at n = 3`,
`data Box(A) = box(v : Vec(A, 3))`, `lemma Vec_three_self(v : Vec(A, 3))`, `Box_box(v)` at the same
numeral, `def Unbox(v : Box(A)) : Vec(A, 3) = match v with | box(x) => x`, and
`some u in Vec(A, 3): u = u`. The emitted Lean writes the chain in the field sort, constraint,
statement, definition signature and constructor application:
`inductive Three (A : Type) : Nat → Type where | three : Three A (Nat.succ (Nat.succ (Nat.succ
Nat.zero)))`, `inductive Box (A : Type) where | box : Vec A (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
→ Box A`, `def Unbox ... : Datatype.Vec α3 (Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ
Datatype.Nat.zero)))`, and `theorem Vec_three_self ... (v : Datatype.Vec α0 (Datatype.Nat.succ
(Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero))))`; it builds under the pin.

**Fixture and refusals.** `tests/data/index_numeral.ledger` checks `10 checked, 0 refused`, pinned
by `crates/cli/tests/data.rs::an_index_numeral_checks_with_its_declared_sort_chain` and emitted/built
by `crates/certify/tests/data.rs::an_index_numeral_emits_its_declared_sort_chain` and
`the_index_numeral_builds_in_lean`. Pinned refusals in `crates/cli/tests/refusals.rs`:
`index_numeral_no_form` (`3 is a numeral at the index sort Token, and Token has no numeral form: a
numeral at a declared sort reads its nullary and unary recursive constructors`) and
`index_numeral_negative` (`-3 is a negative numeral at the index sort Nat, and a numeral at Nat is
nonnegative`). **Counts unchanged** (no `std/` declaration moved; measured at `838333ff`): `ledger
check std/main.ledger` 1348 declarations / 0 refused, `ledger report` 1136 proved / 0 attributed, `ledger rules` 38,
`ledger primitives` 5, audit 0 unbacked; no `axiom`, no `source: lean:`/`from: lean:`. **Reduced:**
none.

## 2. A sort alias

Add `sort Name(params) = Sort`, a declaration that names a sort for reuse: `sort V0(A) = Vec(A,
Nat_zero)`, `sort Pair3(A) = Vec(A, 3)`, an alias with parameters at the declaration's sort
parameters (`sort V0(A) = …` used as `V0(A)` or at an instantiation). The alias is transparent: it
expands to its right-hand sort in every position (a field sort, a statement binder, a parameter of a
`data` declaration, a `relation` column, an index), the kernel normalizes it to the expanded sort,
and the emitted Lean is a Lean `abbrev V0 (A : Type) : Type := Vec A Nat.zero` (or an inlined
expansion) that builds under the pin. An alias applied at the wrong parameter count or to a sort
that is not a sort is refused with pinned messages; a cyclic alias (`sort S = S`) is refused.

Fixture `tests/data/sort_alias.ledger` (`V0`, `Pair3`, a `data` field at `V0`, a lemma statement and
a definition at the alias), pinned in the CLI and certify tests with a Lean build. Refusals pinned:
a cyclic alias, an alias applied at the wrong parameter count, and an alias whose right-hand side is
not a sort.

## V2 measured

**Landed, complete.** `sort Name(params) = Sort` is a declaration; the names in `params` are the
sort parameters the alias binds, and the parentheses are omitted for a parameterless alias
(`sort Vec3 = Vec(A, 3)`, where `A` is the carrier the declared sort `Vec` binds). The alias is
transparent: `ast::alias::expand` runs over the scheduled declarations before `normalize_indexed`,
numeral normalization, the kernel replay and emission, replacing every use of `V0(args)` by its
right-hand sort with each parameter substituted by the argument. It covers every sort position — a
`data` field sort (`data Bump(A) = bump(v : V0(A))`), a lemma statement, a definition signature and
result, a relation column, a `data` index/parameter sort, an indexed family's sort argument and a
constructor/field index term (`Term::Seq`), and nested sort formers. The alias declaration stays in
the file as a `sort` line and emits no Lean of its own; every use emits the inlined expansion, so
`V0(A)` and `Vec(A, Nat_zero)` are one sort in both backends.

**Surface as written.** `data Nat = zero | succ(Nat)`, `data Vec(A, n : Nat) = vnil at n =
Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)`, `sort V0(A) = Vec(A, Nat_zero)`, `sort
Pair3(A) = Vec(A, 3)`, `sort Vec3 = Vec(A, 3)`, `data Bump(A) = bump(v : V0(A))`, `lemma V0_self(v
: V0(A))`, `lemma V0_is_expansion(v : V0(A), w : Vec(A, Nat_zero))`, `def Keep(v : V0(A)) : V0(A) =
v`, `def Keep_expansion(v : V0(A)) : Vec(A, Nat_zero) = v`, `lemma Pair3_self(v : Pair3(A))`,
`lemma Vec3_self(v : Vec3)`, `relation Holds(v : V0(A)) = | holds: Holds(Vec_vnil)` and
`lemma Bump_field(v : V0(A))`. The emitted Lean writes the expansion: `inductive Bump (A : Type)
where | bump : Vec A Nat.zero → Bump A`, `theorem V0_self {α0 : Type} (v : Datatype.Vec α0
(Datatype.Nat.zero))`, `theorem Pair3_self ... (v : Datatype.Vec α2 (Datatype.Nat.succ
(Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero))))`, and `inductive Holds {α4 : Type} :
Datatype.Vec α4 (Datatype.Nat.zero) → Prop where`. It builds under the pin.

**Fixture and refusals.** `tests/data/sort_alias.ledger` checks `14 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_sort_alias_checks_as_its_expansion` and emitted/built by
`crates/certify/tests/data.rs::a_sort_alias_emits_its_expansion` and
`the_sort_alias_builds_in_lean`. Pinned refusals in `crates/cli/tests/refusals.rs`:
`alias_cycle_self` (`sort S is cyclic: S -> S`), `alias_cycle_mutual` (`sort A is cyclic: A -> B -> A`
and `sort B is cyclic: B -> A -> B`), `alias_arity` (`One takes 1 parameter(s), and this use
supplies 2`), `alias_arity_bare` (`One takes 1 parameter(s), and this use supplies 0`),
`alias_rhs_not_sort` (`sort Bad's right-hand side is Box_box, and Box_box is a constructor's term,
not a sort`), and the parser refusal of `sort Bad = Int + 1` (exit 2, `a declaration was expected`,
pinned by `a_sort_alias_whose_right_hand_side_is_not_a_sort_is_refused`). **Counts unchanged** (no
`std/` declaration moved; measured at `634cd9ca`): `ledger check std/main.ledger` 1348 declarations
/ 0 refused, `ledger
report` 1136 proved / 0 attributed, `ledger rules` 38, `ledger primitives` 5, audit 0 unbacked; no
`axiom`, no `source: lean:`/`from: lean:`. **Reduced:** none.

## 3. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field, a
propositional index equality between sorts, coinduction, a decision beyond the five primitives, and
the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a function
sort, quantification over a function or a relation. Their fixtures stay and none becomes writable.

**Measured at `634cd9ca` (unchanged at this record's tip).** Verified with the tip binary, each
exiting 1 on its pinned fixture and message: `boundary_term_family` (`f is not a set`),
`boundary_quantified_relation` (`R is a Int, not a statement`), `boundary_quantified_function` (`f
is a Int, not a statement`), `boundary_funext` (`funext is not a lemma`), `data_field_set` (`bad's
field writes Set Bad(A) and Set Bad(A) is no container the elimination descends into: a nested
field is the declared sort under `Seq` steps or a declared one-parameter data container`),
`data_field_non_container` (`bad's field writes Pair(Bad(A)) and Pair(Bad(A)) is Pair applied to the
declared sort, and Pair is no declared container the elimination descends into: a nested field is
the declared sort under `Seq` steps or a declared one-parameter data container`), `data_index_sort`
(`Bad's index n is written at Seq Int, and an indexed family's index is an Int: a sort index (a
family indexed by types) stays out of scope`), `data_indexed_family` (`step's field writes Pair(B,
A) and the declared sort is Pair(A, B), so a parameter varies between the declaration and its
recursive field`), and `data_mutual_index_unresolved` (`esucc's recursive field is at index k, and
its constraint `n = Nat_zero` puts the result index outside that field's index`). The inline
lambda/function-sort test
`crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` is present (parser exit
2, `a declaration was expected`); coinduction and a propositional index equality between sorts have
no surface form; no decision beyond the five primitives was added.

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**V1** the numeral at a declared-sort index → **V2** the sort alias → **V3** the boundary → **V4**
the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a numeral is a literal at the index sort; an alias a declaration naming a sort, recognised
structurally), and the effect measured. If an item resists, land the smaller sound form (the numeral
in a field sort before constraints; the alias without parameters before one with parameters) and
record the exact statement, the obstruction and the measurement in this file.

## Final tally

**Measured with the tip binary at `634cd9ca` plus this record.** `ledger rules` prints **38** rules,
`ledger primitives` prints **5** primitives, `ledger check std/main.ledger` checks **1348
declarations, 0 refused** across its 59 files, `ledger report std/main.ledger` ends `tree: 1136
proved, 0 attributed`, and `ledger check --audit std/main.ledger` exits 0 with **0 `unbacked`**
lines. Stage measurements: V1 at `838333ff` and V2 at `634cd9ca` each measured 1348 declarations / 0
refused, 1136 proved / 0 attributed, 0 unbacked, 38 rules, 5 primitives; V3 and V4 at this tree
measure the same. Arithmetic: **1348 + 0 = 1348** declarations and **1136 + 0 = 1136** proved, 0
attributed and 0 unbacked; no `std/` file changed at V1–V4, so neither total moves. Rules stay **38**
and none is retired or added: V1 reads a numeral structurally through the existing declared-sort
index check and constructor chain, V2 expands sort aliases before the existing replay and emission,
V3 keeps the boundary, and V4 is documentation. Primitives stay **5**; no `axiom` is added and
there is no `source: lean:` or `from: lean:` clause.

### V1 — the numeral at a declared-sort index: landed, complete

Surface as written: `data Nat = zero | succ(Nat)`, `data Vec(A, n : Nat) = vnil at n = Nat_zero |
vcons(A, Vec(A, k)) at n = Nat_succ(k)`, `data Three(A, n : Nat) = three at n = 3`, `data Box(A) =
box(v : Vec(A, 3))`, `lemma Vec_three_self(v : Vec(A, 3))`, `Box_box(v)` at the same numeral, `def
Unbox(v : Box(A)) : Vec(A, 3) = match v with | box(x) => x`, and `some u in Vec(A, 3): u = u`.
`ast::numeral::normalize_numeral_declaration` reads the numeral structurally (`Data::numeral_reading`)
as the nullary constructor wrapped in the unary recursive constructor `n` times
(`Nat_succ(Nat_succ(Nat_succ(Nat_zero)))` for `3`), in every position, before replay and emission;
`Int` indices keep their literal. The relevant emitted lines from `ledger certify --emit-lean`
(field sort, constructor, statement binder and definition signature) are exactly:

```lean
inductive Three (A : Type) : Nat → Type where
  | three : Three A (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
inductive Box (A : Type) where
  | box : Vec A (Nat.succ (Nat.succ (Nat.succ Nat.zero))) → Box A
theorem Vec_three_self {α0 : Type} (v : Datatype.Vec α0 (Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero)))) : v = v
def Unbox {α3 : Type} (v : Datatype.Box α3) : Datatype.Vec α3 (Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero))) :=
```

Fixture `tests/data/index_numeral.ledger` checks `10 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::an_index_numeral_checks_with_its_declared_sort_chain` and emitted/built by
`crates/certify/tests/data.rs::an_index_numeral_emits_its_declared_sort_chain` and
`the_index_numeral_builds_in_lean`. Pinned refusals in `crates/cli/tests/refusals.rs`: `index_numeral_no_form` —
`3 is a numeral at the index sort Token, and Token has no numeral form: a numeral at a declared sort
reads its nullary and unary recursive constructors`; `index_numeral_negative` — `-3 is a negative
numeral at the index sort Nat, and a numeral at Nat is nonnegative`. **Measured effect:** no `std/`
declaration added or deleted; fixture added, two refusals pinned. **Reduced:** none.

### V2 — the sort alias: landed, complete

Surface as written: `sort V0(A) = Vec(A, Nat_zero)`, `sort Pair3(A) = Vec(A, 3)`, the parameterless
`sort Vec3 = Vec(A, 3)`, `data Bump(A) = bump(v : V0(A))`, `V0_self`, `V0_is_expansion`, `Keep`,
`Keep_expansion`, `Pair3_self`, `Vec3_self`, `relation Holds(v : V0(A)) = | holds:
Holds(Vec_vnil)` and `Bump_field`. `ast::alias::expand` expands every use in every sort position
before `normalize_indexed`, numeral normalization, replay and emission; the alias line stays in
`check` output and emits no Lean of its own. The objective allowed a Lean `abbrev` or an inlined
expansion; the tree emits the inlined expansion (no `abbrev` is emitted); the relevant emitted lines from
`ledger certify --emit-lean` are exactly:

```lean
inductive Bump (A : Type) where
  | bump : Vec A Nat.zero → Bump A
theorem V0_self {α0 : Type} (v : Datatype.Vec α0 (Datatype.Nat.zero)) : v = v
theorem V0_is_expansion {α1 : Type} (v : Datatype.Vec α1 (Datatype.Nat.zero)) (w : Datatype.Vec α1 (Datatype.Nat.zero)) (h1 : v = w) : v = w
theorem Pair3_self {α2 : Type} (v : Datatype.Vec α2 (Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero)))) : v = v
theorem Vec3_self {α3 : Type} (v : Datatype.Vec α3 (Datatype.Nat.succ (Datatype.Nat.succ (Datatype.Nat.succ Datatype.Nat.zero)))) : v = v
set_option inductive.autoPromoteIndices false in
inductive Holds {α4 : Type} : Datatype.Vec α4 (Datatype.Nat.zero) → Prop where
  | holds : Datatype.Holds (Datatype.Vec.vnil : Datatype.Vec α4 (Datatype.Nat.zero))
```

Fixture `tests/data/sort_alias.ledger` checks `14 checked, 0 refused`, pinned by
`crates/cli/tests/data.rs::a_sort_alias_checks_as_its_expansion` and emitted/built by
`crates/certify/tests/data.rs::a_sort_alias_emits_its_expansion` and
`the_sort_alias_builds_in_lean`. Pinned refusals in `crates/cli/tests/refusals.rs`: `alias_cycle_self`
— `sort S is cyclic: S -> S`; `alias_cycle_mutual` — `sort A is cyclic: A -> B -> A` and `sort B is
cyclic: B -> A -> B`; `alias_arity` — `One takes 1 parameter(s), and this use supplies 2`;
`alias_arity_bare` — `One takes 1 parameter(s), and this use supplies 0`; `alias_rhs_not_sort` —
`sort Bad's right-hand side is Box_box, and Box_box is a constructor's term, not a sort`; and the
parser refusal of `sort Bad = Int + 1` (exit 2, `a declaration was expected`, pinned by
`a_sort_alias_whose_right_hand_side_is_not_a_sort_is_refused`). **Measured effect:** no `std/`
declaration added or deleted; fixture added, the five refusal fixtures plus the parser pin recorded.
**Reduced:** none.

### V3 — the boundary: kept refused, unchanged

Every fixture in §3 refuses at `634cd9ca` with its pinned message (boundary_term_family,
boundary_quantified_relation, boundary_quantified_function, boundary_funext, data_field_set,
data_field_non_container, data_index_sort, data_indexed_family, data_mutual_index_unresolved); the
inline lambda/function-sort test is present, and coinduction and a propositional index equality
between sorts stay without a surface form. No fixture becomes writable and no decision beyond the
five primitives is added. **Measured effect:** nothing added or deleted in `std/`.

### V4 — the final record: landed

This docs-only change at `634cd9ca` plus this record re-measured the tip counts, labelled each stage
with its commit (`838333ff` V1, `634cd9ca` V2; both 1348/1136), verified `docs/shape.md` on the
index-numeral, sort-alias and refusal-row passages (the no-sort right-hand-side row now quotes the
full `sort <name>'s right-hand side is <sort>, and no sort is declared by <name>: an alias names a
sort` message), checked every per-file `N checked` claim in `README.md` and
`crates/cli/tests/tree.rs` against the 59 per-file totals from `ledger check std/main.ledger` (all
equal), and bannered `docs/plan/expressiveness-next13.md` historical pointing here. No `std/`
declaration, rule, primitive, emission path or test changed; counts stay **38 / 5 / 1348 / 1136 /
0 unbacked** with no arithmetic change. **Certify: skipped** — no emission path or certify test
moved and the tip code is the V2 code whose targeted Lean tests and `certify std/main.ledger` pass.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at `6228af94`:
**75 tests run, 75 passed, 591 skipped** (wall 4037 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`. Alongside it at the tip: `cargo fmt --all` 0,
`cargo clippy --workspace --all-targets -- -D warnings` 0, `cargo nextest run --test-threads 50`
591 passed (237 s), `ledger rules` 38, `ledger primitives` 5, `ledger check std/main.ledger` 1348
checked / 0 refused, `ledger report` 1136 proved / 0 attributed, `ledger check --audit` 0 unbacked,
`ax comments .` 0, `ax gate` 0.
