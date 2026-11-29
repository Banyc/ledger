# Inventory: sorts beyond `Int`

Adds `Rat` and `Complex` to the kernel and changes no verdict it gives today.
The existing kernel is threaded where it must be — a sort variant, a term
variant, a rule spelling, a delegation line — and holds nothing else: the
arithmetic lives in new modules, and `arith` keeps its Int-only meaning.

## Decisions

- Two sorts join `Int`: `Rat`, ordered; `Complex`, not ordered.
- No coercion of any kind: each sort writes its own literals, and no term changes sort.
- `p/q` (optional sign, digits, `q >= 1`, reduced) is the `Rat` literal and the only one.
- `i` and `a i` are `Complex` literals, with `a` a `Rat` literal; `1/1 + 2/1 i` is a complex number.
- A numeral stays `Int` and is not a `Rat`: `0/1 < 1/2`, not `0 < 1/2`.
- `/` is a literal separator and never an operator; a quotient of two variables is written `(1/2) * x`.
- `arith` decides `Int`, and unifies `Int` with every term it reads, as it does now.
- `rat_arith` decides `Rat` by the same algorithm, and `Complex` by its two coordinates, equality only.
- One authority: `kernel/src/linear.rs` holds the solver, generic in a checked scalar; `arith` and `rat_arith` are instantiations, not copies.
- A product of two non-constant terms refuses, as `arith` refuses it now.
- Checked overflow refuses the step, in both scalars.
- `x < y` over `Complex` is refused by `well_sorted`, not by the oracle.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| S1 | rat and complex sorts, literals, `rat_arith`, generic solver | `crates/ast/src/{term,decl,formula}.rs`, `crates/parse/src/{lexeme,formula,decl}.rs`, `crates/kernel/src/{sort,env,subst,check,lib,arith,rules/mod,rules/arithmetic}.rs`, `crates/kernel/src/{linear,rational}.rs` new | spine |
| S2 | fixtures: rational and complex proofs, the two refusals | `tests/notes/arithmetic/*.ledger`, `tests/refusals/*.ledger`, `crates/cli/tests/refusals.rs` | fixtures |
| S3 | the rational library: order facts and the midpoint | `lib/rational.ledger` | library |
| S4 | the design records the extension | `docs/shape.md` | docs |
| S5 | `Rat` and `Complex` as set constants, as `Z` is | `crates/ast/src/{term,lib}.rs`, `crates/parse/src/{lexeme,formula}.rs`, `crates/kernel/src/{sort,env,subst}.rs` | spine |
| S6 | the number tower: `+ - *` embed the narrower operand | `crates/kernel/src/{sort,env,linear}.rs`, `tests/notes/arithmetic/complex.ledger` | spine |
| S7 | `Formula::rename` renames a binder and not the terms under it | `crates/ast/src/formula.rs`, `tests/refusals/`, `crates/cli/tests/refusals.rs` | spine |

## S7, found by the first pass

- `Formula::rename` walks binders and leaves term occurrences alone, so a rename taken to avoid capture can leave a term naming the bound variable it was meant to free.
- Capture avoidance that misses a term is unsound in the same way `walk_atom_term` was: nothing in the surface shows it, and a proof that relies on it reads correctly.
- It predates this train and is not caused by it; it is in the inventory because a defect found is worked, not filed.

## S6, and why it is not optional

- S2 found `1/1 + 2/1 i` refused as `Rat is not Complex`, so no complex number with a real part could be written.
- The decimals above say each sort writes its own literals and no term changes sort; that sentence is what S6 revises, and it is false until the tower exists.
- `Int < Rat < Complex` is a tower, not a coercion: `+ - *` are the only places a sort is chosen rather than checked.
- Everywhere else a sort is still unified, so a `Rat` cannot reach a `Set` or a `Complex` a `Rat` except through those three operators.

## Queue

- S1 first: it is a hub, every crate's source is in it.
- S2, S3, S4 after S1, in parallel: their files are disjoint from each other.
- S5 and S6 are found by S2 and S3 and land after them; S6 follows S5 because both write `kernel/src/env.rs`.

## Not in this inventory

- Series, the Euler product, `zeta`, and any analysis beyond linear arithmetic: each needs new primitives, and a primitive is a soundness claim, not a feature.
- Multi-variable linear constraints: the solver keeps `arith`'s one-variable rule, so a midpoint between two variables refuses. Widening it is a new algorithm — Fourier–Motzkin or simplex — not a port of the existing one.
- Coercions other than the numeral, real algebraic numbers, order on `Complex`.
- `Set Rat` and `Set Complex` come from the existing `Set` constructor and need no item.

## Status

- S1, S2, S3, S4, S5, S6 landed on `main`: eight commits, three review passes, the third `SOUND`.
- S7 queued: `Formula::rename` renames a binder and not the terms under it.
- Found and fixed while landing, each with a fixture: `arith` accepted `x = 0 ⊢ y = 0`; a `Complex` variable's two coordinates shared one name; `walk_atom_term` had no `Term::Call` arm; `rat_arith` refused `1 + 1/2 = 3/2`; `Rule::blocks` answered `_ => 0` past two block arities.
- S7 landed: `Formula::rename` reaches term occurrences and a comprehension's binder is a binder; 49 mutations over `ast`, 48 killed, one provably equivalent.
