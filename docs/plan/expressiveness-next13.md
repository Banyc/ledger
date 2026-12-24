# What is left of first-order expressiveness, after the container index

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
