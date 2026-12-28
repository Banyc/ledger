# What is left of first-order expressiveness, after defaults, pattern `let`, let scrutinees and carrier indices

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The last plan closed a fresh index variable in every component of a
multi-index family (X1), a declared data index sort at concrete sort arguments (X2), a dependent
match on a constructor-headed compound scrutinee (X3), and a definition call as an index term in a
declared-sort constraint or field (X4), recording **63 files, 1404 declarations / 0 refused, 1168
proved / 0 attributed, 38 rules, 5 primitives, 0 unbacked** at `287b6089`. Probing the tip binary
for this plan found four remaining first-order shapes, each measured:

- **a declared data sort has no default element for `nth`** —
  `data Nat = zero | succ(Nat)` with `lemma Nth_nat(xs : Seq Nat): prove: nth(xs, 0) =
  nth(xs, 0)` refuses `` `nth` reads an element of Nat, and Lean has no `Inhabited Nat` instance for
  the default a read past the end takes ``; `data List2(A) = nil | cons(A, List2(A))` with
  `Seq (List2(Int))` refuses the same way with `List2`; and `nth(nil, 0) = Nat_zero` refuses `nth of
  an empty sequence has no default at Nat: that sort has no default element`. `default_element` in
  `crates/kernel/src/env.rs` and `crates/kernel/src/notations.rs` and `Sort::inhabited` in
  `crates/kernel/src/sort.rs` know the number rows, sets, sequences and products only, so a sequence
  of a declared sort cannot be read with `nth` and an empty read cannot take a constructor default;
- **a `let` binding cannot destructure a pattern** —
  `data P = mkp(Int, Int)` with `def First(p : P) : Int = let mkp(a, b) = p in a` refuses at the
  definition line with `a declaration was expected`; the `let` term and formula binders accept a
  single name only (`let y = t in u`), so there is no local abbreviation for the fields of a
  product or one-constructor sort;
- **a `let`-bound constructor is not transparent to a dependent match** —
  `data Nat = zero | succ(Nat)` and `data Vec(A, n : Nat) = vnil at n = Nat_zero | vcons(A,
  Vec(A, k)) at n = Nat_succ(k)` with `(let x = Nat_succ(k) in (match x with | zero => absurd |
  succ(j) => Vec_vnil) = Vec_vnil)` refuses `the zero arm of match on Nat writes an absurd body,
  and Nat carries no index constraint to contradict`, while the direct `match Nat_succ(k) with |
  zero => absurd | succ(j) => Vec_vnil` checks after X3; the `let` substitution is not seen when
  the match reads its scrutinee's constructor head and unreachable arm;
- **an index written at an external carrier sort is refused** —
  `carrier B` with `data Bad(A, n : B) = c at n = k` refuses `Bad's index n is written at B, and an
  indexed family's index is an Int, a declared data sort applied to first-order sort arguments, or
  the declaration's own carrier parameter: a sort index (a family indexed by types) stays out of
  scope`; Z4 accepts an index at the declaration's own carrier parameter `A` (`Eq(A, x, y)`) but
  not at another declared carrier `B`.

Already working at the baseline (so not gaps): `the(y, P)` at a declared data sort with its
`the_intro` premise (`the_nat_ok` checks); a match on a definition-call scrutinee (`Succ(k)`
normalizes to `Nat_succ(k)`); nested constructor patterns and wildcards; a value-parameter-indexed
family (`TagSeq(x : Seq Int, n : Nat)`) and its structural definition; and a structural definition
over a declared sort with two recursive fields (`Rose(A) = leaf | node(A, Rose(A), Rose(A))`), so
`fold`'s one-recursive-field restriction is not a first-order expressiveness gap.

## 1. A default element and `Inhabited` for a declared data sort

Give a non-indexed declared data sort a default element when one of its constructors can be built
from defaults: a field of a number, set, sequence, product or another declared sort with a default
takes that default, a field that is the constructor's own parameter takes the default of the
concrete sort argument when it has one, and a parameter field with no default leaves that
constructor ineligible. Read the default recursively through declared sorts, name the constructor
term, and make `nth` at `Seq Nat`, `Seq (List2(Int))`, `nth(nil, i)` at a declared sort and
`nth(xs, i)` past the end use it; `the` at a declared sort keeps its existing `the_intro` reading.
`Sort::inhabited` reads the same default, and the emitter writes an `Inhabited` instance for each
declared data sort that has one (polymorphic in the sort's parameters, with `[Inhabited α]` for a
parameter a constructor field uses when the kernel would require it). A constructor cycle with no
finite default (`data Stream(A) = cons(A, Stream(A))`), a field parameter with no default, an
indexed family with no default, `Any` and a bare carrier keep refusing with the existing `nth
reads an element of ...` or `nth of an empty sequence has no default at ...` message. Fixture `tests/data/declared_default.ledger`
pinned in the CLI and certify tests with a Lean build, including a `nth` at `Seq Nat`, a `nth` at
`Seq (List2(Int))`, an empty `nth` default and a parameterized sort with a nullary constructor.

## 2. Pattern bindings in `let`

Let the term and formula `let` bind a nested pattern from `ast::decl::Pattern` rather than one name:
`let mkp(a, b) = p in a` binds each leaf variable at the sort its position in the pattern gives it,
and stands for the body with the fields of `p` projected into those names; `let pair(a, b) = t in
body` and nested constructor patterns read the same way. Only irrefutable patterns are accepted:
a name, a wildcard, a product pattern `pair(a, b)`, and a constructor pattern whose sort has one
constructor and whose field patterns are irrefutable. A refutable pattern (for example `zero` on
`Nat`, or `cons(a, rest)` on a sort with a second constructor) is refused with a pinned message
naming the constructor that another value could take; a malformed or ill-sorted pattern and a
variable repeated or escaping its body keep the existing pattern/scope refusals. The elaboration is
substitutional, so a matched value with a constructor head reduces the body as the one-variable
`let` does, and the emitter writes the substituted body. Fixture `tests/data/let_pattern.ledger`
pinned in the CLI and certify tests with a Lean build; refusals
`tests/refusals/let_pattern_refutable.ledger` and `let_pattern_ill_sorted.ledger` pinned.

## 3. A `let`-bound constructor scrutinee in a dependent match

Reduce `let` abbreviations before the X3 constructor-head reading of a match scrutinee and before
its unreachable-arm and index-refinement decision, through nested `let`s and under a compound
scrutinee. Then `(let x = Nat_succ(k) in (match x with | zero => absurd | succ(j) => Vec_vnil))`
checks at the dependent result sort as the direct `match Nat_succ(k)` does, `let p = pair(a, b) in
match p` reads the pair head, and the direct X3 forms and the existing `let` substitution in
ordinary terms stay unchanged. The emitted Lean is the `match` over the normalized scrutinee; a
non-`absurd` body in an unreachable arm and an arm that does not determine the result sort stay
refused with the X3 messages. Fixture `tests/data/let_scrutinee_match.ledger` pinned in the CLI and
certify tests with a Lean build, including a `Nat`/`Vec` absurd arm, a product scrutinee and a
nested `let`.

## 4. An index at any declared carrier sort

Generalize Z4's carrier index from the declaration's own carrier parameter to any declared carrier
sort (`carrier B`): `carrier B` with `data Bad(A, n : B) = c at n = k` and a carriers-equal family
`data EqB(A, x : B, y : B) = refl at x = k, y = k` check, introducing a fresh carrier variable per
fresh index constraint and reading `data_inj`, `data_disjoint`, match refinement and fibre
`data_induction` at that carrier as the own-carrier family does. The emitter writes the carrier
type and the indexed inductive with the carrier index at `B` and binds the fresh carrier argument
implicitly, building under the pin. A numeral at a carrier index (`at n = 0` on `B`) stays refused
as no term at the carrier; an index at `Any`, at a literal compound sort and at a declared data
sort with malformed arguments keeps their existing refusals. `tests/refusals/data_index_carrier.ledger`
is updated to the numeral-at-carrier refusal (no rule weakened), and fixture
`tests/data/carrier_index.ledger` is pinned in the CLI and certify tests with a Lean build.

## 5. Record

After all four items, run `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D
warnings`, `cargo nextest run --test-threads 50`, `ax comments .` and `ax gate`; run the full
certify profile at the tip (`LEDGER_LEAN="$PWD/crates/certify/lean" cargo nextest run --profile
certify --run-ignored only`), record its exact tally, wall time and exit, reconcile every count in
`README.md`, `docs/`, `docs/shape.md`, `docs/analysis/lean-minimality.md`,
`docs/plan/{finite,expressiveness}.md` and `crates/cli/tests/tree.rs` with the binary, and mark the
plan complete for audit.
