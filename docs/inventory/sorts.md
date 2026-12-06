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
| S8 | a macro and a citation replace their parameters one at a time, so an argument that names a later formal collapses | `crates/kernel/src/{subst,env,check}.rs`, `lib/order.ledger`, `tests/refusals/`, `crates/cli/tests/refusals.rs` | spine |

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

## A citation binds the callee's declared parameter sorts

- `Checker::cite` substitutes the caller's arguments into the callee's `given`/`prove`, elaborates both in the caller's scope, and compares the formulas with `same`; a formula carries no sort, so the comparison alone binds nothing about the callee's own sorts.
- Each value parameter that declares a sort is unified with the sort the substituted argument elaborates to, by the one `Sorts::unify` (`crates/kernel/src/check.rs`), and a pair that does not unify is refused with the callee, the parameter and both sorts: `Product_one's parameter a is declared Int, and the argument is Rat`. `tests/refusals/citation_wrong_sort.ledger` and `crates/cli/tests/refusals.rs` pin it.
- A narrower number needs no binding of its own, but every relation the argument fills must be at the declared sort: the emitter reads `Int` at a `Rat` parameter and `Rat` at a `Complex` as `(↑n : ℂ)`, so the cited declaration's conclusion lands there and every premise it passes lands there too. `Sorts::at_most` decides the coercion, and `Checker::read_at` reads the formula it is applied to: one `Sorts::unify` per relation `Filled` collects, which is every `=` or `<` the argument's names reach, under `!`, either side of `||`, on either side of `&&` or `=>`, inside a binder's body outside the name that binder shadows, and inside a comprehension's body at any depth in any term, one of an atom's operands or the set a binder ranges over. The names are the `reads` the elaboration hands `Recording::relation`, `crates/kernel/src/env.rs`'s `reads` resolving an atom's own sort to its operands' variables through `own_vars_term`: an atom is read at one sort, so that sort is an operand's, and it is read only where the argument occurs in the operand outside every comprehension the operand holds; a membership reads its left operand alone, since its right one is at the set's sort. One recorder answers both questions a formula's relation sorts are asked: `Filled` filtered by the argument in `read_at`, and `Filled::default()` for the `nlinarith` gate, which asks every relation instead. An argument that reaches only a comprehension fills what its body writes. A literal argument, one that names nothing, is counted at every relation and at every atom sort, so it is refused when it lands only inside a comprehension: where a literal sits is not recoverable from the names, and the rule takes the safe direction, refusing an emitted call Lean reads. A step or premise at a narrower sort is refused, `C_zero's parameter a is declared Complex, and the argument is Int: a narrowed argument is read at Complex, so the step has to be at that sort, and it is Int` and `F's parameter a is declared Complex, and the argument is Int: a narrowed argument is read at Complex, so premise 1 has to be at that sort, and it is Int`, and a formula that writes the argument at more than one sort says so: `so the step has to be at that sort, and one it fills is Int`. `tests/refusals/citation_narrower_sort.ledger`, `citation_narrower_literal.ledger`, `citation_narrower_premise.ledger`, `citation_narrower_disjunction.ledger`, `citation_narrower_premise_disjunction.ledger`, `citation_narrower_comprehension.ledger`, `citation_narrower_comprehension_set.ledger` and `citation_narrower_comprehension_premise.ledger` pin the cast and the eight refusals, `a_narrower_argument_is_read_at_the_declared_sort` pins the coercion the proof writes, and `a_narrower_argument_that_reaches_only_a_comprehension_fills_no_atom_sort` pins the argument that reaches no atom sort of its own.
- The premise half is what the first pass left open: `check` compared the formulas a citation substitutes, which carry no sort, so a narrowed argument the conclusion did not read passed a premise the coercion widened — `given 1: n + 0 = n` cited into `given 1: a + 0 = a` at `Complex` — and Lean refused the emitted call. `check` now refuses it, `certify` first: `tests/refusals/citation_narrower_premise.ledger`.
- One relation per formula is what the second pass left open: `||` holds two, and the first alone decided. `axiom H(a : Complex, z : Complex): a + z = z + a || a + 0 = a` cited at `Int` for `a` has the `Complex` relation the first disjunct writes and an `Int` one the second does, so `check` took it while Lean refused the emitted `↑n + z = z + ↑n ∨ ↑n + 0 = ↑n` against `↑n + z = z + ↑n ∨ n + 0 = n`: `tests/refusals/citation_narrower_disjunction.ledger` and `citation_narrower_premise_disjunction.ledger`.
- A formula that does not name the argument imposes nothing, since the emitter writes it as it stands: `axiom Named(a : Complex): Short` cited at `Int` as `1. Short by Named(a = n)`, and `lemma Idle(a : Complex, z : Complex)` with `given 1: z + 0 = z` cited as `Idle(1, a = n, z = z)` at an `Int` `n`, are both checked and both certify. A formula that names it only outside a relation, in a predicate parameter's application, is refused and the emitter refuses that shape too (`the argument for P must have exactly one free variable`), so no false refusal is left in this rule.
- The statement the guard exists for is `Product_one(a : Int, b : Int)`'s, which is false over `Q` at `a = 2`, `b = 1/2`: `Product_one(1, a = a, b = b)` at `a, b : Rat` is that citation, and it is refused. `certify` refuses the emitted call too — `The argument a has type ℚ but is expected to have type ℤ` — so the two halves now say the same thing about it, `check` first.
- One residual: a callee that declares no parameter sort still binds nothing, so a citation of it at another sort checks. `std/int/order.ledger`'s `Product_pos` and `Product_neg` and `std/int/absolute.ledger`'s `Abs` facts declare none, and `crates/cli/tests/generic.rs` cites them at `Int`, `Rat` and `Real`, where `certify` writes the `Int` declaration and the call at `Q` that Lean refuses.

## Explicit parameter sorts

- Landed: a lemma or `def` parameter declares its sort, as `symbol` and `predicate` already did: `lemma Cancel(a : Int, b : Int, c : Int)`. A parameter that declares none keeps the `?n` its first use pins, `Z` is the set constant of `Int` and not a sort, and `std/` writes the sorts the elaboration resolves. The production is in `docs/shape.md` §2 and §5.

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
- S8 landed: a def and a citation replace every parameter at once, and an invented name clears every name the body already spells; pass one caught the collision the fix itself could cause, pass two a refusal that named `P?0`, each pinned.

## S8, found while writing a subset example

- `def Subset(A, B) = all x in A: x in B` applied to `Subset(B, C)` reads as `all x in A: x in A`.
- `Env::unfold` (`crates/kernel/src/env.rs:145`) substitutes each formal into the body the previous formal already rewrote: `A := B` gives `all x in B: x in B`, then `B := A` rewrites that again.
- `Subset(A, A)` and `Subset(B, B)` are fixed points of that rewriting, which is why `Subset_refl` and `Subset_id` pass and the library never showed it.
- `Checker::cite` (`crates/kernel/src/check.rs:735`) loops the same way, so `Hello(1, a = b, b = a)` wants the premise `a < a`.
- Both are refusals, not unsoundness: the declaration check compares the goal as written against the goal, and a collapsed goal differs from it.
- They are still defects, and the worse kind for this tool: the formula the checker reads is not the formula on the line, and a correct proof is refused with a message about a formula that appears nowhere.
- One authority: `crates/kernel/src/subst.rs` gains a substitution that replaces every parameter at once, and both sites call it.
- `lib/order.ledger` gains `Subset_trans`, which is transitivity stated the obvious way and cannot be checked today.
