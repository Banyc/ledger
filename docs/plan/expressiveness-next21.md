# What is left of first-order expressiveness, after declared defaults, pattern `let`, let scrutinees and carrier indices

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed a declared sort's default element and `Inhabited`
instance for non-indexed, value-parameter-free sorts (item 1), irrefutable pattern bindings in `let`
(item 2), a `let`-bound constructor scrutinee in a dependent match (item 3), and an index at any
declared carrier sort (item 4), recording **63 files, 1404 declarations / 0 refused, 1168 proved /
0 attributed, 38 rules, 5 primitives, 0 unbacked** at `03d78902`. Probing the tip binary for this
plan found four remaining first-order shapes, each measured:

- **a description's fallback does not read the derived default of a declared sort** —
  `data Nat = zero | succ(Nat)`, `data Mark = mkp(Nat, Int)` with `the(x, x = Mark_mkp(Nat_zero,
  0))` checks, and `data Box(A) = box(A)` with `the(x, x = Box_box(0))` checks, but `ledger certify
  --emit-lean` refuses `L: a description at Mark has no default value for its fallback arm` and `L:
  a description at Box has no default value for its fallback arm`. `Ctx::default_of` still knows only
  nullary constructors for a declared sort's parameterless form; the kernel and the `Inhabited`
  emitter already share `Env::default_element`, so `the` stays narrower than `nth`;
- **a value-parameterized declared sort has no default element or `Inhabited` instance** —
  `data Tagged(A, x : A) = tagged` with `nth(xs : Seq (Tagged(A, x)), k)` refuses `` `nth` reads an
  element of Tagged[x], and Lean has no `Inhabited Tagged[x]` instance for the default a read past
  the end takes ``; `data Tag(x : Int) = tag` refuses the same way at `Tag(3)`. `Env::default_element`
  returns `None` for every `parameterised()` sort and `inhabited_instance_text` skips it, although
  `Tagged_tagged` is a constructor for every `x : A`;
- **an indexed declared sort has no default at an index its constructor can produce** —
  `data Nat = zero | succ(Nat)` and `data Box(n : Nat) = box at n = Nat_zero` with `nth(xs : Seq
  (Box(Nat_zero)), k)` refuses `` `nth` reads an element of Box[Nat_zero], and Lean has no
  `Inhabited Box[Nat_zero]` instance for the default a read past the end takes ``; the same refusal
  appears for `Seq (Vec(Int, Nat_zero))`, `Seq (Step(6))` for `data Step(n : Int) = here at n = k * 2
  | next(Step(k)) at n = k + 1`, `Seq (Bad(A, b))` for `carrier B; data Bad(A, n : B) = c at n = k`,
  and `Seq (EqB(A, b, b))` for `data EqB(A, x : B, y : B) = refl at x = k, y = k`. `default_element`
  skips every `Sort::Indexed`, so a constructor's constant, fresh `Int` affine, fresh carrier and
  fresh declared-sort constraints are never matched against the sort's index tuple;
- **a relation column at a value-parameterized declared sort is refused** —
  `data Tagged(A, x : A) = tagged` with `relation R(x : A, u : Tagged(A, x)) = | base(x : A):
  R(x, Tagged_tagged)` refuses `R's column u is at Tagged with 1 index term(s), and Tagged has 0
  index component(s)`; the same refusal appears without the earlier `x` column. Relation columns
  read only `SortName::Indexed` terms as index components (`data.indices`), while `Tagged(A, x)`
  carries its dependent term in `data.value_params`, and the emitter and `relation_induction` only
  handle indexed-column dependencies.

Already working at the baseline (so not gaps): a declared sort's default through `Set`, `Seq` and
product fields; nested `let pair(pair(a, b), c)`; `let tag = t` on a value-parameterized nullary
constructor; a value parameter at a declared data sort (`Outer(A, y : Tagged(A, x))`) and at an
indexed sort (`Outer(v : Box(Nat_zero))`); a constructor field at a value-parameterized or indexed
declared sort (`Holder(A, x : A) = holder(Tagged(A, x))`, `holder(Vec(A, Nat_zero))`); nested
patterns over `Seq` (`match xs with | cons(x, cons(y, rest)) => …`); a relation column at a declared
carrier (`relation R(x : B, v : BoxB(A, x))`); and a mutual block of carrier-indexed families
(`Even`/`Odd` at `carrier B`). Sequence membership (`x in xs`, `all x in xs: P(x)` at `Seq T`) is
refused because a sequence is not a set; its first-order content is already written by index
quantification (`all i in Range(length(xs)): … nth(xs, i)`), so it is not an expressiveness gap.

## 1. A description fallback reads the derived default of a declared sort

Make `Ctx::default_of` use the kernel's derived default element for a declared sort (including its
constructor fields, value parameters and matching indexed forms from items 2 and 3), so `the(x, F)`
at `Mark`, `Box(Int)`, `List2(Int)`, a value-parameterized sort, a matching indexed sort and a product
or set or sequence of them emits the same default term `nth` uses, rather than requiring a nullary
constructor on the parameterless branch. A sort with no derived default (`Cycle = next(Cycle)`, a
bare carrier, `Any`, an unmatched index, a cyclic value-parameterized or indexed constructor) is
refused at emission with the existing `a description at ... has no default value for its fallback
arm` and pinned with a refusal fixture; the kernel's `the` sort check keeps its existing reading,
and no fallback is guessed. Fixture `tests/data/the_declared_default.ledger` pins `the` at `Mark`,
`Box(Int)`, `List2(Int)`, a product and a constructed default, with CLI, certify and Lean-build
tests; `tests/refusals/the_at_no_default.ledger` pins the no-default refusal.

## 2. A default element and `Inhabited` for a value-parameterized declared sort

Extend `Env::default_element`, `Env::inhabited` and `inhabited_instance_text` to a declared sort with
value parameters and no indices: a constructor whose fields all have defaults at the sort's
arguments (substituting the declaration's sort arguments and value parameter terms into each field
sort) gives the default constructor term, and the emitter writes the `Inhabited` instance with
binders for the declaration's parameters and value parameters and an `[Inhabited α]` binder for each
sort parameter a field default reads; an external carrier sort used by a value parameter is bound by
its Lean type binder. `nth` at `Seq (Tagged(A, x))` and `Seq (Tag(x))`, `nth(nil, i)` and the
description fallback at those sorts check; a value-parameterized sort with no constructor whose
fields all default (`data BoxV(A, x : A) = box(A)` at a bare carrier `A`, or a recursive value-
parameterized sort) stays refused with the existing `nth` no-default message. Fixture
`tests/data/valueparam_default.ledger` pins `Tagged`, `Tag`, a field-bearing value-parameterized
sort and a nested value-parameterized default, with CLI, certify and Lean-build tests; the no-default
refusal is pinned in `tests/refusals/`. The description emission from item 1 reads the same
derived default.

## 3. A default element for an indexed declared sort at a matching index

Extend `Env::default_element` and `Env::inhabited` to `Sort::Indexed`: a constructor whose fields all
have defaults and whose constraints match the sort's index tuple after instantiating its
constructor-introduced fresh index variables gives the default term. The match covers a constant
constraint (`Box(Nat_zero)`, `Vec(A, Nat_zero)`), a fresh carrier variable assigned the index term
(`Bad(A, b)`), an affine `Int` fresh variable solved against the index term (`Step(6)` solving
`k * 2 = 6`, `Step(k + k)`), a shared fresh variable requiring the components to agree (`EqB(A, b,
b)`; `EqB(A, b, c)` with distinct variables matches no default), and a declared-sort fresh variable
matched against the constructor-headed index terms (`Fin(A, Nat_succ(k))` assigning its fresh
variable to `k`). The derived term is used by `nth` at `Seq` of that sort, by `nth(nil, i)` and by
the description fallback; emission passes the derived default explicitly through a generated
`Ledger.seq_nth_default` helper for a settled indexed sort so a concrete/affine index does not rely
on Lean instance search, while item 2's value-parameterized sorts keep their `Inhabited` instance.
An index whose constraints match no constructor (`Box(Nat_succ(Nat_zero))`, `Step(5)`), a
disagreeing shared fresh variable and a field-dependent/cyclic constructor stay refused with the
existing `nth` no-default message. Fixture `tests/data/indexed_default.ledger` pins the five match
forms and their `nth`/empty reads, with CLI, certify and Lean-build tests; the unmatched-index
refusal is pinned in `tests/refusals/`.

## 4. A relation column at a value-parameterized declared sort

Generalize relation column dependency from an indexed sort's `indices` to a declared sort's
`value_params`: for a column `u : Tagged(A, x)` each value parameter term `x` must name an earlier
column of the relation at the value parameter's sort (a type argument such as `A` is a sort
parameter, not a column dependency), the clause's constructor term is checked at that column value,
and `relation_induction` binds the earlier values and the dependent column in its motive and
hypothesis. The emitted Lean is the dependent codomain `(x : A) → Tagged A x → Prop` with the
constructor's parameter inferred from the expected type; a column whose value parameter names no
earlier column (`relation R(u : Tagged(A, x))`) is refused with a pinned message naming the column,
the value parameter and the earlier-column requirement, and an indexed column's existing rules stay
unchanged. Fixture `tests/data/relation_valueparam.ledger` pins the relation, its clause,
introduction, elimination and `relation_induction`, with CLI, certify and Lean-build tests; the
missing earlier-column refusal is pinned in `tests/refusals/relation_value_parameter.ledger`.

## 5. Record

After all four items, run `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .` and `ax gate`; run the full
certify profile at the tip (`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile
certify --run-ignored only`), record its exact tally, wall time and exit, reconcile every count in
`README.md`, `docs/`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` with the binary, and mark the
plan complete for audit.
