# Explicit fallbacks and a relation column at value parameters

The rule list is **38** and stays there: 36 core rules and `comprehend_in`/`comprehend_out`, the
base of the definition form. The tree holds **63 files, 1404 declarations / 0 refused, 1168 proved /
0 attributed, 38 rules, 5 primitives, 0 unbacked**; no `std/` declaration changed in this item, so
those counts are unchanged from `03d78902`.

The first item removes hidden defaults from the language and its emission: the previous
`nth`/`the` forms took a hidden fallback from an element sort's `Inhabited`/default derivation, and
the language now writes the fallback explicitly. The second item carries the one non-default first
order gap the previous probe measured: a relation column at a value-parameterized declared sort.

## 1. Explicit fallbacks, no hidden defaults

`nth(xs, i, d)` takes the sequence, the index and a fallback term `d` at the element sort;
`the(x, F, d)` takes the variable, the formula and a fallback term `d` at the binder's sort. A
missing fallback is refused by the parser with a pinned message:

- `` `nth(xs, i, d)` takes a sequence, an index and an explicit fallback `d` ``
- `` `the(x, F, d)` takes a variable, a formula and an explicit fallback `d` ``

The kernel's `sort_of` checks the fallback against the element or binder sort (numeric literals embed
into the number tower as usual), and no inhabitation check runs. `Env::default_element`,
`Env::inhabited`, `Env::default_of_declared`, `Sort::inhabited`, `default_formula`, `default_term`,
`DEFAULT_TERM`, `Ctx::default_of`, `default_of_declared`, `inhabited_instance_text`, and the emitted
`Inhabited` instances and `[Inhabited α]` binders are removed. The pin `crates/certify/lean/Ledger.lean` replaces its old `Ledger.nth [Inhabited α]`
definition with `Ledger.seq_nth : List α → Int → α → α`, which takes the fallback as its fourth
argument and answers it at `nil`; the `Nth` definition's derived Lean equation `Nth_eq_seq_nth`
carries the caller's fallback too. `the` emits
its fallback term in the `else` arm of the `Classical.choose` condition. Every hidden-default
fixture and refusal is removed or rewritten: the declared-default fixture is replaced by
`tests/data/explicit_fallback.ledger` (41 checked), which writes `nth` and `the` at numbers, sets,
sequences, products, `Any`, a carrier, declared sorts with parameters, value parameters and indices,
a cyclic sort and a field without a closed term, and the old no-inhabitant refusals are replaced by
the parser's missing-fallback tests. `docs/shape.md` states only the explicit-fallback forms of
`nth` and `the`.

The `std/` library writes the caller's fallback at every keyword call: numeric element sorts use
`0`, set-valued sequences use `{}`, sequence-valued sequences use `nil`, and generic
sequence lemmas take an explicit `d` parameter (`Nth`, `nth_cong`, `nth_cons_ne`,
`nth_cons_zero`, `nth_cons_succ`, `nth_nil_offset`, `Distinct`, `Distinct_cons_head`,
`Distinct_cons_tail`, `Distinct_cons`), while `Card_of` and `Card` take the element fallback `d`
explicitly. The published `Card*`, `Distinct` and sequence theorem names and `std/main.ledger`
counts are unchanged.

## 2. A relation column at a value-parameterized declared sort

A relation column at a declared sort whose sort name carries value parameters (`Tagged(A, x)`)
now works. `kernel::relation::check_indexed_columns` splits a `SortName::Indexed` family's terms
into the declaration's leading `value_params` and trailing `indices`, checks the arity against both,
and requires every variable of each value-parameter term to be an earlier relation column at that
value parameter's sort (with the same check kept for index terms). A value parameter naming no
earlier column is refused with:

`` R's column u is written at Tagged(A, x), whose value parameter `x` names x, and x is no earlier column of R: a value-parameterized column's value is one of the relation's own columns ``

`function::match_written` unifies an indexed sort's written terms with the actual terms by
`Sorts::unify_term` instead of comparing them structurally, so a constructor application such as
`Tagged_tagged` in `R(x, Tagged_tagged)` gets its otherwise fresh value parameter bound by the
column's earlier value `x`. The relation's existing dependent-column machinery then carries the
value parameter through the clause check, `relation_induction` and the emitted Lean: the codomain
is `(x : α) → Datatype.Tagged α (x) → Prop`, the constructor takes `(x : α)`, and the clause
theorem and recursor are the same shapes as at an indexed column.

Fixture `tests/data/relation_valueparam.ledger` pins the declaration, clause, introduction
`R_intro` and elimination `R_refl` (4 checked); CLI, certify, and Lean build tests cite it. The
missing earlier-column refusal is pinned in `tests/refusals/relation_value_parameter.ledger` and
`crates/cli/tests/refusals.rs`. The indexed-column rules and fixtures are unchanged.

## 3. Record

Gates at the final tree: `cargo fmt --all`; `cargo clippy --workspace --all-targets -- -D
warnings`; `cargo nextest run --test-threads 50` (**629 passed, 94 skipped, wall 206.024 s**, exit
0); `ax comments .` (0 over budget); `ax gate` (0 findings). `ledger rules` prints 38,
`ledger primitives` 5, `ledger check std/main.ledger` checks 63 files / 1404 declarations / 0
refused, `ledger report std/main.ledger` ends `tree: 1168 proved, 0 attributed`, and `ledger check
--audit std/main.ledger` reports 0 unbacked. The full certify profile was run at the tree containing
this change: **94 tests run, 94 passed, 629 skipped** (wall 4087.581 s), exit 0.
