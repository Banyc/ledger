# Inventory: the terms zeta needs

The last open item: ζ is a name for a subject, not a term. Three things are missing —
a real sort, a function symbol with a signature, and a place for the symbols to be
declared. This train adds them and rewrites the zeta file over terms.

## Decisions

- `Real` joins the number sorts, ordered, opaque: nothing constructs a real except a
  literal and the tower.
- The tower becomes `Int < Rat < Real < Complex`, and it now applies to `+ - * = <`.
  Set operations and membership still unify: a `Rat` cannot reach a `Set`.
- No arithmetic oracle reads `Real`. `Real` is a sort for **stating**, not deciding:
  a Real constraint is refused by every rule that would decide one. A decision
  procedure over reals is a separate claim and this train does not make it.
- A **function symbol** is a new declaration: `symbol zeta : Complex -> Complex`.
  Its application is a term, sort-checked against the signature, and substituted like
  any other term.
- Symbols are trusted to denote a function of their signature, so they belong to the
  trusted base. They may be declared only in a file under `assumptions/`.
- `ledger primitives [files...]` prints the built-in enum, and with files it also
  prints every symbol those files declare.
- No `axiom` declaration form. A fact imported from the literature stays a `given`
  premise, audited by statement; a symbol is the only new trusted thing.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| W1 | the `Real` sort, the four-sort tower, no oracle | `crates/ast/src/{term,sort?}.rs`, `crates/parse/src/{lexeme,formula}.rs`, `crates/kernel/src/{sort,env,linear,subst}.rs`, `crates/cli/tests/` | spine |
| W2 | function symbols: declaration, signature, application, substitution | `crates/ast/src/{term,decl}.rs`, `crates/parse/src/{decl,formula}.rs`, `crates/kernel/src/{env,subst,check}.rs`, `crates/cli/src/{main,output}.rs` | spine |
| W3 | `assumptions/zeta.ledger` and `lib/zeta.ledger` over terms | `assumptions/zeta.ledger` new, `lib/zeta.ledger`, `crates/cli/tests/machinery.rs` | library |

## Queue

- W1, then W2, then W3: each touches `env.rs` and `subst.rs`, and W3 needs both.

## Not in this inventory

- A limit, a series and the definition of ζ as a Dirichlet series. Without them ζ is an
  uninterpreted symbol and the Euler product stays a premise. Defining ζ would add
  provable content only after real analysis exists, and real analysis is not this train.
- Any oracle over `Real`. The one-variable rule stays where it is, over `Int` and `Rat`.

## Open from earlier trains

- `§2.5`'s "sorts it reads" column and `Primitive::sorts()` are unpinned.
