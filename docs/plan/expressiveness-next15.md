# After the language is complete: the first-order library on the new forms

> Historical tally: the counts in this file are those at the end of next15 (1383 declarations, 1155
> proved, 38 rules), superseded by `docs/plan/expressiveness-next16.md` §Final tally (1388
> declarations, 1159 proved, 38 rules).

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed the last language surface gaps (a numeral at a
declared-sort index, a sort alias). Probing the tip binary for this plan found that the **language**
now accepts every first-order shape the plan series named, and that the **library** uses none of
the new ones:

- `std/` has four `data` declarations — `Nat`, `List(A)`, `Tree(A)`, `ModPoint` — all plain
  parameterised sorts; no indexed family, no `Fin`, no value parameter, no `sort` alias, no `let`,
  no container-indexed inductive appears anywhere in `std/`;
- at the same time the tip accepts (checked in probes): `data Table(A, n : Nat) = table(Seq (Fin(A,
  n)))`, `data Pair2(A, n : Nat) = pair2(Fin(A, n), Vec(A, n))`, a field at a nested numeral index
  `Fin(A, Nat_succ(Nat_succ(Nat_zero)))`, `fold` over an indexed `Vec`, a relation at two indexed
  columns `Step(n : Nat, v : Vec(A, n), w : Vec(A, n))`, and a relation over `Vec(A, 3)`.

So the first-order surface is complete for the boundary this line has settled (a function sort,
lambdas, `funext`, a term-family parameter, quantification over a function or a relation; a
sort/type index; coinduction; a `Set` field; a propositional index equality between sorts; a
decision beyond the five primitives). What remains to *complete* the expressiveness is that a real
library is carried by the new forms: the indexed family, the fresh index variable (`Fin`), the
equality family, the value parameter, `let` and the sort alias are exercised in `std/` by proofs the
tree checks and Lean builds. This is the acceptance evidence that the forms are enough, not just
accepted.

## 1. An indexed-family library: `Vec` and `Fin` in `std/`

Add `std/data/vec.ledger` over `std/data/nat.ledger`'s `Nat`: the indexed family `Vec(A, n : Nat)`
(`vnil at n = Nat_zero | vcons(A, Vec(A, k)) at n = Nat_succ(k)`) and `Fin(A, n : Nat)` (`fzero at n
= Nat_succ(k) | fsucc(Fin(A, k)) at n = Nat_succ(k)` — the fresh index variable), with:

- the fibre induction principle (`Vec_induction`, `Fin_induction` as lemmas by `data_induction`),
  `data_inj`/`data_disjoint` uses (`Vec_cons_inj`, `Vec_apart`, `Fin_succ_inj`, `Fin_apart`);
- `Fin_to_nat`, `Head` at `Nat_succ(k)` (the `absurd` arm), `Vec_append(A, m, n, v : Vec(A, m), w :
  Vec(A, n)) : Vec(A, m + n)` by structural recursion on `v` (the index arithmetic at the fibre),
  `Vec_map`, `Vec_reverse`/`Vec_length` at the index, and `Fin`'s enumeration (`Fin_of_nat` or a
  `Fin`-to-`Fin` successor) — the proofs using only the existing rules (arithmetic, `data_induction`,
  `absurd`, `match`, `fold`), no new rule;
- every declaration checks (`ledger check std/main.ledger` 0 refused), the emitted Lean builds under
  the pin, and the library is included from `std/main.ledger` (with the counts updated).

If a law needs a language form that is still refused, record the exact statement and obstruction in
this file (§4) instead of weakening it.

## X1 measured

**Measured at `106e2f35`.**

**Landed.** `std/data/vec.ledger` declares over `std/data/nat.ledger`'s `Nat` and `Add`: `Vec(A, n : Nat)` (`vnil`/`vcons`), `Fin(A, n : Nat)` (`fzero` with fresh `k` at `Nat_succ(k)`, `fsucc`), `Vec_cons_inj`, `Vec_apart`, `Fin_succ_inj`, `Fin_apart`, `Head` at `Nat_succ(k)` with `Head_vcons`, `Fin_to_nat` with `Fin_to_nat_fzero`/`Fin_to_nat_fsucc`, `Vec_length` with fibre `Vec_induction`, fibre `Fin_induction`, `Vec_append(v : Vec(A, m), w : Vec(A, n)) : Vec(A, Add(m, n))` by recursion on `v` with `Vec_append_nil`/`Vec_append_vcons`, `Vec_snoc`, `Vec_reverse` with `Vec_reverse_nil`, `Fin_succ` (`Fin(A, n) -> Fin(A, Nat_succ(n))`), and `Vec_map(R/2, n, v, w)` as an indexed relation (the first-order boundary has no function sort/lambda, so pointwise map is the relation `R/2`). Every proof uses the existing 38 rules (`data_induction`, `data_inj`, `data_disjoint`, `eq_refl`); no `axiom`, no `source: lean:`/`from: lean:`.

**Supporting normalization.** Indexed function signatures and results that carry defined index arithmetic now work without a new rule: the kernel normalizes an index term through the definitions it calls (`Add(Nat_zero, n) = n`, `Add(Nat_succ(k), n) = Nat_succ(Add(k, n))`), and a function application substitutes formal index variables from its argument fibres into the result index. The emitter qualifies and renders a defined call in an index term as a Lean application (`data.nat.Add m n`), and writes the match arm's result at the refined fibre. The earlier `Vec_append` arm failed at the vnil arm because `Add(Nat_zero, n)` was not reduced against the refined `n`; with the index normalization it checks at the fibre.

**Reduced / kept out.** The enumeration as `def Fin_of_nat(n : Nat) : Fin(A, Nat_succ(n)) = match n with | zero => Fin_fzero | succ(k) => Fin_fsucc(Fin_of_nat(k))` is left out: a match on the non-indexed `Nat` does not refine the function's value parameter `n` in the result sort, so the `succ(k)` arm has sort `Fin(A, Nat_succ(Nat_succ(k)))` against result `Fin(A, Nat_succ(n))` and is refused with `succ's arm is a Fin[Nat_succ(Nat_succ(n))], and Fin_of_nat's result is Fin[Nat_succ(n)]`. The objective's alternative, the `Fin`-to-`Fin` successor `Fin_succ`, lands instead and is the enumeration evidence. The unweakened `Vec_append` statement is the one landed above (`Add(m, n)` at the result fibre).

**Counts.** `std/main.ledger` moves from 59 to 60 files, 1348 to 1370 declarations, 0 refused; `ledger report` moves from 1136 to 1148 proved, 0 attributed; `ledger rules` stays 38, `ledger primitives` 5, `check --audit` 0 unbacked. Arithmetic: **1348 + 22 = 1370** declarations and **1136 + 12 = 1148** proved (relations and data add declarations without a proved-lemma count). `std/data/vec.ledger` is 22 checked; pinned in `crates/cli/tests/tree.rs`, `README.md`, `docs/shape.md` and `docs/analysis/lean-minimality.md`.

## 2. The equality family and the surface forms in `std/`

Add `std/data/id.ledger`: the equality family `Id(A, x : Nat, y : Nat) = refl at x = y` with its
induction principle and the equality laws as lemmas over it (`Id_symm`, `Id_trans`, `Id_subst`, and
`Id_principle` as a lemma), showing the identity family carries equality; and use the remaining new
forms in a `std/` file where they simplify a definition or proof, each with a lemma of its own:
a **value parameter** (`data Tagged(x : Int) = tagged` or a fibre-parameterised sort in
`std/data/vec.ledger`), a **`sort` alias** for a fibre (`sort Vec3(A) = Vec(A, 3)` or the `Numeral`/
`Vector` fibre), and a **`let`** in one definition or proof step of the library. The forms must
appear in `std/`, not only in `tests/`, and every declaration checks and builds.

## X2 measured

**Measured at `047dd517`.**

**Landed.** `std/data/id.ledger` (included from `std/data/mod.ledger`) declares the equality family
`Id(x : Nat, y : Nat) = refl at x = y` over `std/data/nat.ledger`'s `Nat` and proves `Id_principle`
(the `P/3` induction principle by `data_induction`), `Id_symm` (with `Symm`), `Id_trans` (with
`Trans`), `Id_subst` (over `Id_principle`) and `Id_let` (the `let` statement). `std/data/vec.ledger`
adds the value parameter `Tagged(x : Int)` with `Tagged_read` and `Tagged_read_tagged`, and the fibre
alias `Vec3(A) = Vec(A, 3)` with `Vec3_self`. Every proof uses the existing 38 rules; no `axiom`, no
`source: lean:`/`from: lean:`.

**Reduced / kept out.** The carrier-parameterised form `Id(A, x : Nat, y : Nat)` is not used: the
membership `Id_refl(k) in Id(A, k, k)` is refused by `z_in` with `Id is applied to 2 argument(s), and
it takes 1`, because `sort_name_of` drops an indexed sort's parameters when it writes the sort back
as a set constant. The parameterless form `Id(x : Nat, y : Nat)` is the equality family over `Nat`,
its `Id(x, y)` is the set constant of its indices, and all the laws check.

**Emitter support.** Two structural fixes in `crates/certify/src/` make a declared sort from another
module usable as a field and index sort: `field_type` qualifies an `Opaque` field sort through
`type_head` (so `data.nat.Datatype.Nat`, not Lean's `Nat`, is written for `Id_refl`'s field and the
derived laws), and `Ctx::index_term_in` reads the arm's synthetic binder map when rendering a
variable in an index term (so the match arm's result annotation names the scrutinee index, not the
inaccessible forced field binder). Neither changes a rule or a statement; the emitted Lean builds.

**Counts.** `std/main.ledger` moves from 60 to 61 files, 1370 to 1383 declarations, 0 refused;
`ledger report` moves from 1148 to 1155 proved, 0 attributed; `ledger rules` stays 38, `ledger
primitives` 5, `check --audit` 0 unbacked. Arithmetic: **1370 + 8 + 5 = 1383** declarations
(`std/data/id.ledger` 8, `std/data/vec.ledger` 22 to 27) and **1148 + 5 + 2 = 1155** proved
(`Id_principle`, `Id_symm`, `Id_trans`, `Id_subst`, `Id_let`, `Tagged_read_tagged`, `Vec3_self`).
Pinned in `crates/cli/tests/tree.rs`, `README.md`, `docs/shape.md` and
`docs/analysis/lean-minimality.md`.

## 3. The boundary, and the record

The boundary stays refused with its fixtures (sort/type index, `Set` field, non-container nested
field, sort-index equality, coinduction, decision beyond the five primitives, and the first-order
boundary: term-family parameter, lambdas, `funext`, function sort, quantified functions/relations);
no boundary form becomes writable and `ledger rules` stays **38** (`primitives` 5, no axiom, no
`source: lean:`/`from: lean:`).

The record: `docs/plan/expressiveness-next15.md` states each item's landed / reduced / kept outcome
with its measured effect — the new `std/` declarations, the declaration and proved counts before and
after (the arithmetic named), the fixtures and refusals, the library map in `docs/shape.md`, every
count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equal to the binary; the release gate
run at the tip (this plan moves `std/` and the emitter path, so the full certify profile runs).

## Order and acceptance

**X1** the `Vec`/`Fin` library → **X2** the equality family and the surface forms in `std/` →
**X3** the boundary → **X4** the record.

Each item: `ledger check std/main.ledger` exits 0 with 0 refused and 0 attributed, `ledger report`
records the proved count, `check --audit` 0 unbacked, and the emitted Lean builds under the pin
(`LEDGER_LEAN=… cargo nextest run --profile certify --run-ignored only` at the tip). Nothing in
`std/` is weakened; existing statements are unchanged. If a law resists with the current rules, land
the provable part, record the exact statement and the refused form or missing rule in this file, and
report it rather than weakening it.

## Final tally

**Measured with the tip binary at `047dd517` plus this record.** `ledger rules` prints **38** rules,
`ledger primitives` prints **5** primitives, `ledger check std/main.ledger` checks **1383
declarations, 0 refused** across its **61 files**, `ledger report std/main.ledger` ends `tree: 1155
proved, 0 attributed`, and `ledger check --audit std/main.ledger` exits 0 with **0 `unbacked`**
lines. Stage measurements: X1 at `106e2f35` measured 1370 declarations / 0 refused across 60 files,
1148 proved / 0 attributed, 0 unbacked, 38 rules, 5 primitives; X2 at `047dd517` measured the tip
counts (1383 / 0 refused, 61 files, 1155 proved / 0 attributed, 0 unbacked, 38 rules, 5 primitives).
X3 and X4 at this tree measure the same. Baseline at `a8b5eafd`: 1348 declarations, 1136 proved, 59
files, 38 rules, 5 primitives, 0 unbacked. Arithmetic: **1348 + 22 = 1370** declarations and
**1136 + 12 = 1148** proved at X1; **1370 + 8 + 5 = 1383** declarations and **1148 + 5 + 2 = 1155**
proved at X2. No rule is retired or added: rules stay **38**; primitives stay **5**; no `axiom`, no
`source: lean:`/`from: lean:`, 0 attributed.

### X1 — the `Vec`/`Fin` library: landed, one reduction recorded

**Landed.** `std/data/vec.ledger` adds 22 checked declarations over `std/data/nat.ledger`'s `Nat`
and `Add`: `Vec(A, n : Nat)`, `Fin(A, n : Nat)`, `Vec_cons_inj`, `Vec_apart`, `Fin_succ_inj`,
`Fin_apart`, `Head`, `Head_vcons`, `Fin_to_nat`, `Fin_to_nat_fzero`, `Fin_to_nat_fsucc`,
`Vec_length`, `Vec_induction`, `Fin_induction`, `Vec_append(v : Vec(A, m), w : Vec(A, n)) :
Vec(A, Add(m, n))`, `Vec_append_nil`, `Vec_append_vcons`, `Vec_snoc`, `Vec_reverse`,
`Vec_reverse_nil`, `Fin_succ` and the indexed relation `Vec_map(R/2, n, v, w)`. Twelve are proved
lemmas; relations and data add declarations without a proved-lemma count. Every proof uses the
existing 38 rules (`data_induction`, `data_inj`, `data_disjoint`, `eq_refl`); no `axiom`, no
`source: lean:`/`from: lean:`. Supporting normalization in the kernel and emitter reduces defined
index arithmetic and qualifies defined calls in index terms without adding a rule. **Measured
effect:** 1348 → 1370 declarations (+22), 1136 → 1148 proved (+12), 59 → 60 files.

**Reduced / kept out.** `def Fin_of_nat(n : Nat) : Fin(A, Nat_succ(n)) = match n with | zero =>
Fin_fzero | succ(k) => Fin_fsucc(Fin_of_nat(k))` is refused: a match on the non-indexed `Nat` does
not refine the function's value parameter `n` in the result sort. Exact message (verified at the
tip): `succ's arm is a Fin[Nat_succ(Nat_succ(n))], and Fin_of_nat's result is
Fin[Nat_succ(n)]`. The `Fin`-to-`Fin` successor `Fin_succ` lands instead as the enumeration
evidence, and the unweakened `Vec_append` statement lands at the `Add(m, n)` fibre.

### X2 — the equality family and surface forms in `std/`: landed, one form reduced

**Landed.** `std/data/id.ledger` (reached from `std/data/mod.ledger`, 8 declarations) declares the
parameterless equality family `Id(x : Nat, y : Nat) = refl at x = y` and proves `Id_principle`,
defines `Symm`/`Trans`, and proves `Id_symm`, `Id_trans`, `Id_subst` and the `let` statement
`Id_let`. `std/data/vec.ledger` adds 5 declarations: the value parameter `Tagged(x : Int)` with
`Tagged_read` and `Tagged_read_tagged`, and the fibre alias `sort Vec3(A) = Vec(A, 3)` with
`Vec3_self`. Seven are proved lemmas (`Id_principle`, `Id_symm`, `Id_trans`, `Id_subst`, `Id_let`,
`Tagged_read_tagged`, `Vec3_self`); five proved come from `id.ledger` and two from `vec.ledger`.
Structural emitter fixes qualify an opaque field sort through `type_head` and render an index-term
variable from the arm's synthetic binder map; no rule or statement changes. **Measured effect:**
1370 → 1383 declarations (+8 + 5 = +13), 1148 → 1155 proved (+5 + 2 = +7), 60 → 61 files.

**Reduced / kept out.** The carrier-parameterised form `data Id(A, x : Nat, y : Nat) = refl at x = y`
is refused at the constructor membership `Id_refl(k) in Id(A, k, k)` by `z_in`. Exact message
(verified at the tip): `Id is applied to 2 argument(s), and it takes 1`. The obstruction is that
`sort_name_of` drops an indexed sort's parameters when writing the sort back as a set constant; the
parameterless `Id(x, y)` carries all the equality laws.

### X3 — the boundary: kept refused, unchanged

Each pinned fixture exits 1 with its exact message at the tip: `boundary_term_family` (`f is not a
set`), `boundary_quantified_relation` (`R is a Int, not a statement`),
`boundary_quantified_function` (`f is a Int, not a statement`), `boundary_funext` (`funext is not a
lemma`), `data_field_set`, `data_field_non_container`, `data_index_sort` and `data_indexed_family`
(the four exact messages are quoted in `docs/plan/expressiveness-next14.md` §3 and match here). The
inline lambda/function-sort test
`crates/cli/tests/refusals.rs::the_first_order_boundary_has_no_surface_form` is present (parser exit
2, `a declaration was expected`); coinduction and a propositional index equality between sorts have
no surface form; no decision beyond the five primitives is added. **Measured effect:** nothing added
or deleted in `std/`; no boundary form becomes writable; rules stay 38, primitives 5.

### X4 — the final record: landed

This docs-only change at `047dd517` plus this record re-measured the tip counts, labelled X1
(`106e2f35`) and X2 (`047dd517`) with their commits, corrected `docs/shape.md`'s library map — the
library now declares eight data sorts (`Tree`, `List`, `Nat`, `Vec`, `Fin`, `Tagged`, `Id`,
`ModPoint`) plus the kernel's `Seq`, not three — and its existing `std/data/vec.ledger` /
`std/data/id.ledger` entries, `Tagged`, `Vec3(A)` and `Id(x, y)` surface forms, refusal rows and
counts; checked every per-file `N checked` claim in `README.md` and `crates/cli/tests/tree.rs`
against the 61 per-file totals from `ledger check std/main.ledger` (all equal, summing to 1383, 0
refused), updated the stale tree counts in `docs/plan/finite.md` and `docs/plan/expressiveness.md`
(1348 → 1383), and bannered `docs/plan/expressiveness-next14.md` historical pointing here. No
`std/` declaration, rule, primitive, emission path or test changed; counts stay **38 / 5 / 1383 /
1155 / 0 unbacked** across 61 files. **Certify: skipped** at the record commit (docs-only change with no
`std/`, emitter or certify-test change).

**The release gate at the tip.** With `LEDGER_LEAN="$PWD/crates/certify/lean"` the full profile
`cargo nextest run --profile certify --run-ignored only` was run to completion at the tree of
`bffc1067`: **75 tests run, 75 passed, 591 skipped** (wall 3328 s), exit 0, including
`cli::certify the_release_gate_certifies_std_main`, the new `std/data/vec.ledger` and
`std/data/id.ledger` modules built in Lean, and the cross-module tree test. Alongside it at the tip:
`cargo fmt --all` 0, `cargo clippy --workspace --all-targets -- -D warnings` 0,
`cargo nextest run --test-threads 50` 591 passed (193 s), `ledger rules` 38, `ledger primitives` 5,
`ledger check std/main.ledger` 1383 checked / 0 refused, `ledger report` 1155 proved / 0 attributed,
`ledger check --audit` 0 unbacked, `ax comments .` 0, `ax gate` 0.
