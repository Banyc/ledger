# What is left of first-order expressiveness, after the container index

> Historical tally: the counts in this file are those at the end of next13 (1348 declarations, 1136
> proved, 38 rules), superseded by `docs/plan/expressiveness-next14.md` §Final tally (1348
> declarations, 1136 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan added a container field at a computed index
(`Seq(Tree(A, Nat_succ(k)))`) and a peer field under a container in a mutual indexed block
(`Even`/`Odd` with `Seq(Odd(A, k))`). Probing the tip binary for this plan found the two remaining
shapes of a first-order development, each measured:

- **a constructor cannot introduce a fresh index variable** — the standard bounded-number family
  `data Nat = zero | succ(Nat)` with `data Fin(A, n : Nat) = fzero at n = Nat_succ(k) |
  fsucc(Fin(A, k)) at n = Nat_succ(k)` refuses `fzero`'s constraint with `fzero's constraint `n =
  Nat_succ(k)` mentions k, which no field's index binds, so it does not determine the constructor's
  result index`: every index variable a constraint names must be bound by a field, so a constructor
  whose result index is `Nat_succ(k)` for **some** `k` (Lean's `| fzero : {k : Nat} → Fin A
  (Nat.succ k)`) is unwritable — and `Fin` with it;
- **a term has no local abbreviation** — `let y = x in y = y` in a proof step is a parse error
  (`a declaration was expected`), so a formula or a definition body cannot name an intermediate term
  without a new declaration.

Already checking at the tip (so not gaps): `Bag(Tree(A, Nat_succ(k)))` (a declared container at a
computed index), `Seq(Seq(Tree(A, k)))` and `Seq(Seq(Odd(A, k)))` (nested containers, including over
a mutual peer), a mutual block mixing an indexed and an unindexed family (`Odd(A)` over
`Even(A, Nat_zero)`), and a mutual indexed peer container at a computed index
(`Seq(Odd(A, Nat_succ(k)))`).

## 1. A constructor whose result index introduces a fresh index variable (the `Fin` form)

Let a constructor's constraint name a **fresh index variable** that no field binds — the variable is
implicitly quantified by the constructor (an existential index):

```
data Nat = zero | succ(Nat)
data Fin(A, n : Nat) = fzero at n = Nat_succ(k) | fsucc(Fin(A, k)) at n = Nat_succ(k)
```

Here `fzero`'s constraint `n = Nat_succ(k)` has the free `k` the constructor introduces, so
`fzero` has sort `Fin(A, Nat_succ(k))` for any `k`; `fsucc`'s recursive field `Fin(A, k)` binds `k`
as before. Requirements:

- the surface marks or infers the fresh variable (a variable in a constraint that no field's index
  binds is a constructor-introduced index variable; a free variable used twice consistently in one
  constraint is the same variable); the declaration's result index for the constructor is the
  constraint term applied at the fresh variables; an index variable that appears nowhere in the
  constraint's form (e.g. a malformed constraint) is refused with a pinned message;
- sorts at an index (`Fin(A, 3)`), constructor application (`fzero` at any `Nat_succ(k)`),
  `data_inj`/`data_disjoint` (two `fzero`s at the same index are equal; `fzero` at `Nat_succ(k)`
  and `fsucc` at `Nat_succ(j)` are apart), and fibre `data_induction` with the fresh variable bound
  in each constructor's step hypothesis (`all k: …` for `fzero`) check;
- the emitted Lean is `inductive Fin (A : Type) : Nat → Type with | fzero : {k : Nat} → Fin A
  (Nat.succ k) | fsucc : {k : Nat} → Fin A k → Fin A (Nat.succ k)` with its recursor and laws,
  building under the pin; `match` on `Fin` refines the index as before (`absurd` on impossible arms);
- a structural definition over `Fin` (e.g. a `Fin`-to-`Nat` projection or a `Count`) checks and
  builds.
- Fixture `tests/data/fin.ledger` (`Nat`, `Fin`, its laws, fibre induction, a definition), pinned in
  the CLI and certify tests with a Lean build. Refusals pinned: a constraint whose fresh variable has
  no sort/occurs malformed, and an index constraint that introduces a variable of the wrong index
  sort.

## U1 measured

**Landed, complete for the single-index declared-sort form.** A variable in a constructor's
declared-sort index constraint that no field's index binds is a constructor-introduced index
variable, typed at the index sort by the constraint's constructor positions
(`ast::constructor_fresh_vars`, `ast::constructor_field_vars`). `fzero`'s constraint
`n = Nat_succ(k)` introduces `k : Nat`, so `Fin_fzero` has sort `Fin(A, Nat_succ(k))` for any `k`;
constructor application allocates a fresh term metavariable for each introduced variable and unifies
it with the expected index (`kernel::env`), and `data_inj`/`data_disjoint`, `match` refinement,
`absurd`, composite structural definitions and fibre `data_induction` (which binds the fresh variable
in the constructor's step) read the declaration as before. The `Int` index keeps the existing
`data_index_undetermined` refusal (a free `Int` arithmetic variable no field binds is not introduced),
and `data_multi_index_undetermined` is unchanged. **Surface as written:** `data Nat = zero |
succ(Nat)`, `data Fin(A, n : Nat) = fzero at n = Nat_succ(k) | fsucc(Fin(A, k)) at n =
Nat_succ(k)`. **Emission:** `inductive Fin (A : Type) : Nat → Type where | fzero : {k : Nat} → Fin
A (Nat.succ k) | fsucc : {k : Nat} → Fin A k → Fin A (Nat.succ k)`, with `Fin_fzero_injective`
(`... : True := by exact True.intro`, the empty field conjunction), `Fin_fsucc_injective`,
`Fin_fzero_fsucc_apart`, `Fin_cases`, `Fin_principle` (`(h_fzero : ∀ {k : Nat}, P (Nat.succ k)
(Fin.fzero : Fin A (Nat.succ k)))`; recursor minor `(fun {k} => h_fzero)`), `Fin_to_nat`, and
`Fin_empty` emitting `nomatch v` for an all-`absurd` match. An impossible single arm in a
non-indexed match keeps the existing omitted-arm shape; an all-unreachable match emits `nomatch`.

**Fixture and refusals.** `tests/data/fin.ledger` states `Nat`, `Fin`, `Fin_fzero_self`,
`Fin_fsucc_inj`, `Fin_apart`, `Fin_to_nat` with its equations, fibre `Fin_fibre` (with the `all k in
Nat` `fzero` step and the recursive `fsucc` step), `Fin_empty` (impossible arms), and concrete
`Fin_one`; it checks **12 checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::a_fin_fresh_index_checks_with_its_laws_and_structural_definition` and
emitted/built by
`crates/certify/tests/data.rs::a_fin_fresh_index_emits_its_indexed_inductive_and_laws` and
`the_fin_fresh_index_builds_in_lean`. Pinned refusals in `crates/cli/tests/refusals.rs`:
`data_index_fresh_sort` (`Bad's constraint `n = Bag_badd(Bag_bempty, k)` introduces k at sort A,
and the index sort is Bag(A): a constructor-introduced index variable is typed at the index sort`)
and `data_index_fresh_inconsistent` (`Bad's constraint `n = Bag_badd(k, k)` uses k at both Bag(A)
and A: a constructor-introduced index variable has one sort`). The old
`data_index_constraint_undetermined.ledger` became a checking form and was removed from the
refusals; `data_container_index_undetermined.ledger` now refuses because the fresh `j` leaves the
recursive field's `k` out of the result index (`node's recursive field is at index k, and its
constraint `n = Nat_succ(j)` puts the result index outside that field's index`), and
`data_mutual_index_mixed.ledger` now refuses on `Odd`'s unbound peer-field index (`osucc's field
writes Even(A, k) and k is neither a local index variable of the constructor nor a declaration
parameter, so Even's term component 0 is out of scope`). The injectivity law for the zero-field
`fzero` is trivial (`Fin_fzero_injective` states `True`); `Fin_apart` uses `data_disjoint` on the
two constructors and `Fin_fzero_self` shows `Fin_fzero` at a fixed successor index. **Reduced:** the introduced variable form landed for one declared-sort index
component (the `Fin` form) and constructor applications with no explicit field for it; a
constructor-introduced variable in a multi-index component or in an `Int` arithmetic constraint is
not introduced (the `Int` refusal is pinned unchanged). **Counts unchanged (measured at `1e58a9ce`, U1; `3d8edde8` measures the same):** no `std/` declaration changed:
`ledger check std/main.ledger` 1348 declarations / 0 refused, `report` 1136 proved / 0 attributed,
`rules` 38, `primitives` 5, audit 0 unbacked; no `axiom`, no `source: lean:`/`from: lean:`.

## 2. A local abbreviation: `let`

Add a first-order **local abbreviation** in terms and formulas: `let y = t in u`, where `y` binds
`t` (occurrences of `y` in `u` stand for `t`, definitionally), `y` gets `t`'s sort, and `t` is
checked once in the enclosing scope. Requirements:

- `let` is a term former (a term of `t`'s sort when `u` has that sort) usable in a definition body,
  an arm, a lemma statement and a proof step, nested (a `let` inside a `let` body); its reduction is
  substitution of `t` for `y` in `u` (the kernel's normalization), so a statement with `let` and the
  same statement with `t` substituted are the same formula;
- `y` is not in scope outside `u`, and a `let` binding that shadows a parameter is refused like a
  binder shadow (a pinned message);
- emitted Lean is Lean's `let y := t; u` (or the substituted form), building under the pin; a
  definition and a lemma using `let` check and build;
- Fixture `tests/data/let_term.ledger` (a definition arm with `let`, a lemma statement with `let`, a
  nested `let`), pinned in the CLI and certify tests with a Lean build. Refusals pinned: a `let`
  whose variable escapes its body, and a shadowing `let`.

## U2 measured

**Landed, complete for both term and formula bodies.** `let y = t in u` is a local abbreviation in
term and formula position: `Term::Let(TermLet)` and `Formula::Let(FormulaLet)` carry `var`, `value`
and `body`; the parser reads the term former in `atom` and the formula former in `unary` (a
`let` binder is a keyword, and the value is read in the enclosing scope). `y` is bound in `u` alone,
has `t`'s sort, and `t` is checked once in the enclosing scope even when `u` never reads `y`. Both
forms are binders in every walk (rename, canonicalization, free variables, substitution, replacement,
mentions, notations, defaulting, shadowing, the primitive sort gate, the emitter's walk); normalization
reduces `let y = t in u` to `u[t/y]` by capture-avoiding substitution, so a lemma statement with `let`
and the same statement with `t` substituted are one formula, and `let` in a definition body, an arm,
a lemma statement, a proof step and a nested `let` all check. A `let` whose binder shadows a
declaration parameter or a binder already in scope is refused with the existing binder-shadow rule:
`x is in scope, and cannot also be bound` (and an enclosing binder's own range gives `y is bound by
`let y = 1`, and cannot also be bound`). A variable read outside its body is refused with `y is not in
scope`, and an ill-sorted bound term is refused with `z is not in scope` (checked even when the body
never reads the binder).

**Emission:** the substituted form, with no Lean `let` or `fun` introduced: kernel normalization
writes `t` for `y` before the translator, and the translator's own `let` path also substitutes. The
fixture's `Bump` emits `| Datatype.Nat.succ m => Datatype.Nat.succ (Datatype.Nat.succ m)`, and
`Let_statement`, `Let_step`, `Let_nested`, `Let_formula_body` and `Twice_two` emit their substituted
statements.

**Fixture and refusals.** `tests/data/let_term.ledger` declares `data Nat = zero | succ(Nat)`,
`Bump` (arm `let`), `Twice` (nested `let` in a definition body), `Bump_zero`, `Bump_succ`,
`Let_statement` (lemma statement `let`), `Let_step` (proof-step `let`), `Let_nested` (nested formula
`let`), `Let_formula_body` (a `let` whose body is a formula), and `Twice_two`; it checks **10
checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::a_let_term_checks_in_an_arm_a_statement_a_step_and_nested`, and emitted
and built by `crates/certify/tests/data.rs::a_let_term_emits_the_substituted_form` and
`the_let_term_builds_in_lean`. Pinned refusals in `crates/cli/tests/refusals.rs`:
`let_escape` (`y is not in scope`), `let_shadow` (`x is in scope, and cannot also be bound`), and
`let_bound_ill_sorted` (`z is not in scope`). **Reduced:** none — both term and formula `let` landed;
the parser reads a `def` body with a declared result sort in term position so a term `let` body is
not mistaken for a nullary-predicate statement. **Counts unchanged (measured at `3d8edde8`, U2; `1e58a9ce` measures the same):**
`ledger check std/main.ledger`: **1348** declarations, 0 refused. `ledger report`: **1136** proved, 0
attributed. `rules`: **38**. `primitives`: **5**. Audit: 0 unbacked. No `axiom`, no
`source: lean:`/`from: lean:`. No `std/` file changed, no rule added, no primitive added.

## 3. What stays refused and is the boundary

A sort/type index (`Seq Int`), a `Set` field of the recursive sort, a non-container nested field, a
propositional index equality between sorts, coinduction, a decision beyond the five primitives, and
the first-order boundary unchanged: a term-family parameter (`f/1`), lambdas, `funext`, a function
sort, quantification over a function or a relation. Their fixtures stay and none becomes writable.

## 4. The record

Each item's landed / reduced / kept-refused outcome with its measured effect (declarations added or
deleted, statement changes named, fixtures added, every pinned refusal with its exact message);
`ledger rules` stays **38**; `primitives` 5; no `axiom`; `source: lean:`/`from: lean:` none; audit 0
unbacked; every count equal to the binary or labelled historical.

## Order and acceptance

**U1** the fresh index variable (`Fin`) → **U2** `let` → **U3** the boundary → **U4** the record.

Each item: a fixture that states the form, a pinned refusal for what stays refused, the emitted Lean
builds under the pin (the release gate runs), no statement weakened, no per-name or per-file branch
(a fresh index variable is an index variable no field binds, recognised structurally), and the
effect measured. If an item resists, land the smaller sound form (the fresh variable at one index
variable in a constructor term before several; `let` in terms before formulas) and record the exact
statement, the obstruction and the measurement in this file.

## Final tally

**Measured with the tip binary at `3d8edde8` plus this record.** `ledger rules` prints **38** rules,
`ledger primitives` prints **5** primitives, `ledger check std/main.ledger` checks **1348
declarations, 0 refused** across its 59 files, `ledger report std/main.ledger` ends `tree: 1136
proved, 0 attributed`, and `ledger check --audit std/main.ledger` exits 0 with **0 `unbacked`**
lines. Stage measurements: U1 at `1e58a9ce` and U2 at `3d8edde8` each measured 1348 declarations / 0
refused, 1136 proved / 0 attributed, 0 unbacked, 38 rules, 5 primitives; U3 and U4 at this tree
measure the same. Arithmetic: **1348 + 0 = 1348** declarations and **1136 + 0 = 1136** proved, with
0 attributed and 0 unbacked; no `std/` declaration changed at U1–U4. Rules stay **38** and none is
retired or added: U1 recognises a fresh variable in the existing declared-sort index check
(`ast::constructor_fresh_vars`) and reuses `data_inj`/`data_disjoint`/`data_induction` and the
existing emission, U2 adds `let` as a term and formula former reduced by substitution rather than a
rule, U3 keeps the boundary, and U4 is documentation. Primitives stay **5**; no `axiom` is added and
there is no `source: lean:` or `from: lean:` clause.

### U1 — a fresh index variable: landed for the single declared-sort component, two forms kept refused

Surface as written: `data Nat = zero | succ(Nat)` and `data Fin(A, n : Nat) = fzero at n =
Nat_succ(k) | fsucc(Fin(A, k)) at n = Nat_succ(k)`. `ledger certify --emit-lean` gives exactly:

```lean
inductive Fin (A : Type) : Nat → Type where
  | fzero : {k : Nat} → Fin A (Nat.succ k)
  | fsucc : {k : Nat} → Fin A k → Fin A (Nat.succ k)
```

with the recursor principle `Fin_principle` exactly:

```lean
theorem Fin_principle {A : Type} {P : («idx0» : Nat) → Fin A «idx0» → Prop}
  (h_fzero : ∀ {k : Nat}, P (Nat.succ k) (Fin.fzero : Fin A (Nat.succ k)))
  (h_fsucc : ∀ {k : Nat} (x0 : Fin A k), P k x0 → P (Nat.succ k) (Fin.fsucc x0 : Fin A (Nat.succ k)))
  : ∀ («idx0» : Nat) (u : Fin A «idx0»), P «idx0» u := by
  intro «idx0» u
  exact Fin.rec (fun {k} => h_fzero) (fun {k} x0 ih0 => h_fsucc x0 ih0) u
```

beside `Fin_fzero_injective` (the empty field conjunction `True`), `Fin_fsucc_injective`,
`Fin_fzero_fsucc_apart`, `Fin_cases` (`∃ (k : Nat), «idx0» = Nat.succ k ∧ HEq u (Fin.fzero : Fin A
(Nat.succ k))` beside the `fsucc` disjunct), the structural `Fin_to_nat`, and `Fin_empty` emitting
`nomatch v`. Fixture `tests/data/fin.ledger` checks **12 checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::a_fin_fresh_index_checks_with_its_laws_and_structural_definition` and
emitted/built by `crates/certify/tests/data.rs::a_fin_fresh_index_emits_its_indexed_inductive_and_laws`
and `the_fin_fresh_index_builds_in_lean`.

Every pinned refusal, with its exact message from `crates/cli/tests/refusals.rs`:
`data_index_fresh_sort` — `Bad's constraint `n = Bag_badd(Bag_bempty, k)` introduces k at sort A,
and the index sort is Bag(A): a constructor-introduced index variable is typed at the index sort`;
`data_index_fresh_inconsistent` — `Bad's constraint `n = Bag_badd(k, k)` uses k at both Bag(A) and
A: a constructor-introduced index variable has one sort`. The old
`tests/refusals/data_index_constraint_undetermined.ledger` (message `c's constraint `n =
Flag_off(k)` mentions k, which no field's index binds, so it does not determine the constructor's
result index`) became a checking form and was removed from the refusals;
`tests/refusals/data_container_index_undetermined.ledger` is re-pinned with `node's recursive field
is at index k, and its constraint `n = Nat_succ(j)` puts the result index outside that field's
index`, and `tests/refusals/data_mutual_index_mixed.ledger` with `osucc's field writes Even(A, k)
and k is neither a local index variable of the constructor nor a declaration parameter, so Even's
term component 0 is out of scope`. The malformed fresh-variable deliverable is pinned as
`data_index_fresh_inconsistent` (one variable used at two sorts in a constraint); a fresh variable
with no sort at all has no separate refusal because every position in a declared-sort constraint
supplies the sort it expects. **Reduced:** the introduced variable landed for one declared-sort
index component (the `Fin` form) and constructor applications with no explicit field for it; an
`Int` arithmetic constraint keeps `data_index_undetermined` (`c's constraint `n = k + 1` mentions k,
which no field's index binds, so it does not determine the constructor's result index`) and a
multi-index fresh variable keeps `data_multi_index_undetermined` (`c writes no constraint for
component m, so its result index component m is undetermined`).

### U2 — a local abbreviation: landed for terms and formulas, no reduction

Surface as written: `let y = t in u` in a definition body, an arm, a lemma statement, a proof step,
a nested `let`, and a formula body. `y` is bound in `u` alone at `t`'s sort, `t` is checked once in
the enclosing scope, and normalization reduces `let y = t in u` to `u[t/y]` by capture-avoiding
substitution, so a statement with `let` and the same statement with `t` substituted are one
formula. The emitted Lean is the substituted form, with no Lean `let` or `fun`
(`ledger certify --emit-lean` and
`crates/certify/tests/data.rs::a_let_term_emits_the_substituted_form`):

```lean
def Bump (n : Datatype.Nat) : Datatype.Nat :=
  match n with
  | Datatype.Nat.zero => Datatype.Nat.zero
  | Datatype.Nat.succ m => Datatype.Nat.succ (Datatype.Nat.succ m)
theorem Let_statement: ((1 : ℤ) + (1 : ℤ)) = (2 : ℤ)
theorem Let_step: (2 : ℤ) = (2 : ℤ)
theorem Let_nested: ((1 : ℤ) + (1 : ℤ)) = (2 : ℤ)
theorem Let_formula_body: (2 : ℤ) = (2 : ℤ)
theorem Twice_two: (((2 : ℤ) + (2 : ℤ)) + ((2 : ℤ) + (2 : ℤ))) = (8 : ℤ)
```

Fixture `tests/data/let_term.ledger` checks **10 checked, 0 refused**, pinned by
`crates/cli/tests/data.rs::a_let_term_checks_in_an_arm_a_statement_a_step_and_nested` and
emitted/built by `crates/certify/tests/data.rs::a_let_term_emits_the_substituted_form` and
`the_let_term_builds_in_lean`. Pinned refusals with exact messages: `let_escape` — `y is not in
scope`; `let_shadow` — `x is in scope, and cannot also be bound`; `let_bound_ill_sorted` — `z is
not in scope`. **Reduced:** none — both term and formula `let` landed, and the parser reads a `def`
body with a declared result sort in term position so a term `let` body is not mistaken for a
nullary-predicate statement.

### U3 — the boundary: kept refused, unchanged

Verified with the tip binary, each refusing with its pinned fixture and message: `boundary_term_family`
(`f is not a set`), `boundary_quantified_relation` (`R is a Int, not a statement`),
`boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext` (`funext is not a
lemma`), `data_field_set` (``bad's field writes Set Bad(A) and Set Bad(A) is no container the
elimination descends into: a nested field is the declared sort under `Seq` steps or a declared
one-parameter data container``), `data_field_non_container` (``bad's field writes Pair(Bad(A)) and
Pair(Bad(A)) is Pair applied to the declared sort, and Pair is no declared container the
elimination descends into: a nested field is the declared sort under `Seq` steps or a declared
one-parameter data container``), `data_index_sort` (`Bad's index n is written at Seq Int, and an
indexed family's index is an Int: a sort index (a family indexed by types) stays out of scope`),
`data_indexed_family` (`step's field writes Pair(B, A) and the declared sort is Pair(A, B), so a
parameter varies between the declaration and its recursive field`), and `data_mutual_index_unresolved`
(`esucc's recursive field is at index k, and its constraint `n = Nat_zero` puts the result index
outside that field's index`), beside every U1 and U2 refusal above. The inline lambda/function-sort
test `crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` is present (parser
exit 2, `a declaration was expected`). Coinduction has no surface form (`a declaration was
expected`); a propositional index equality between sorts has no surface form and cross-index
equality emits `False` with apartness only through `data_disjoint` (no fixture); no decision beyond
the five primitives was added.

### U4 — the final record: landed

This record, a docs-only change at `3d8edde8` plus this commit: the tip counts re-measured and each
stage labelled with its commit (`1e58a9ce` U1, `3d8edde8` U2, both 1348 declarations / 1136 proved);
the emitted Lean and every pinned refusal message quoted from the tree; `docs/shape.md` verified on
the fresh-index-variable, `let`, refusal-row and count passages, with the fixture summary corrected;
every per-file `N checked` claim in `README.md`, `crates/cli/tests/tree.rs` and the current passages
of `docs/` checked against the 59 per-file totals (all equal at the tip; older plans keep their
bannered historical counts); and `docs/plan/expressiveness-next12.md` bannered historical pointing
here. No `std/` declaration, rule, primitive, emission path or test
changed; counts stay **38 / 5 / 1348 / 1136 / 0 unbacked** with no arithmetic change.

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at `8ec86ce9`:
**73 tests run, 73 passed, 586 skipped** (wall 3981 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`. Alongside it at the tip: `cargo fmt --all` 0,
`cargo clippy --workspace --all-targets -- -D warnings` 0, `cargo nextest run --test-threads 50`
586 passed (232 s), `ledger rules` 38, `ledger primitives` 5, `ledger check std/main.ledger` 1348
checked / 0 refused, `ledger report` 1136 proved / 0 attributed, `ledger check --audit` 0 unbacked,
`ax comments .` 0, `ax gate` 0.
