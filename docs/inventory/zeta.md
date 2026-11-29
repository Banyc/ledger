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
  premise, audited by statement, unless it is an import under W4.

## Items

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| W1 | the `Real` sort, the four-sort tower, no oracle | `crates/ast/src/{term,sort?}.rs`, `crates/parse/src/{lexeme,formula}.rs`, `crates/kernel/src/{sort,env,linear,subst}.rs`, `crates/cli/tests/` | spine |
| W2 | function symbols: declaration, signature, application, substitution | `crates/ast/src/{term,decl}.rs`, `crates/parse/src/{decl,formula}.rs`, `crates/kernel/src/{env,subst,check}.rs`, `crates/cli/src/{main,output}.rs` | spine |
| W3 | `assumptions/zeta.ledger` and `lib/zeta.ledger` over terms | `assumptions/zeta.ledger` new, `lib/zeta.ledger`, `crates/cli/tests/machinery.rs` | library |
| W4 | the external-check primitive: a lemma with a `source` and no proof | `crates/ast/src/decl.rs`, `crates/parse/src/{lexeme,decl}.rs`, `crates/kernel/src/{check,primitives/*}.rs`, `crates/cli/src/{main,output}.rs`, `crates/cli/tests/` | spine |
| W5 | the design records `Real` and the import | `docs/shape.md` | docs |

## The import, in full

- A **import** is a `lemma` with a `source:` line and no `proof:` block, and it may be declared only in a file under `assumptions/`.
- The source is `<system>:<identifier>` and nothing else: no free prose, so the citation is greppable and falsifiable.
- An import is a primitive of kind `imported`, listed by `ledger primitives <files>` and named by `--audit` in every lemma whose citation chain reaches it.
- What the kernel checks is the *shape*: the source parses, the file is under `assumptions/`, the formula is well sorted, and the audit names it. What it does not check is fidelity — that the formula is verbatim the cited declaration's statement. That is the author's claim and it is the one thing in this design a reader must verify outside the tree.
- An import is not an axiom and is not called one: an axiom is a claim ledger makes on its own authority, an import is a claim it attributes. The two are different kinds and the audit prints them differently.

## Queue

- W1, then W2, then W3: each touches `env.rs` and `subst.rs`, and W3 needs both.

## Not in this inventory

- A limit, a series and the definition of ζ as a Dirichlet series. Without them ζ is an
  uninterpreted symbol and the Euler product stays a premise. Defining ζ would add
  provable content only after real analysis exists, and real analysis is not this train.
- Any oracle over `Real`. The one-variable rule stays where it is, over `Int` and `Rat`.

## Open from earlier trains

- `§2.5`'s "sorts it reads" column and `Primitive::sorts()` are unpinned.

## W10, found while scoping W3

- An import must `prove:` a formula. The five steps of the outline are not formulas of this
  language: there is no infinite product, no `Re s > 1` on a term, no analytic vocabulary.
- So a closed `Riemann_hypothesis` needs an **uninterpreted predicate**: `predicate Short : Complex`
  is a formula-forming symbol, declared under `assumptions/`, kind `symbol`.
- An uninterpreted predicate is how a theorem with no vocabulary here is stated at all, and the
  import is what attributes its proof. Without it the composition stays parametric, which is honest
  but is not what "closed, with an audit line naming the imports" means.
- Files are checked alone: a symbol or import is visible only in the file that declares it, so the
  closed derivation and its imports are one file, under `assumptions/`.
- Consequence for W3: `assumptions/riemann.ledger` holds the imports and the composition and is the
  single authority for it; `lib/riemann.ledger` does not survive as a second copy.

## Status

- W1-W11 landed: the `Real` sort, the four-sort tower on `+ - * = <`, function symbols, uninterpreted predicates, the import primitive, the closed `assumptions/riemann.ledger`, `lib/riemann.ledger` deleted.
- Found in review and fixed, each with a fixture: `rat_arith` decided a constraint over a real hidden under a complex sum (`x + i = 1/1 + i` with `x in Real`); `well_ordering` ordered the positive reals, proving a least element that does not exist; deleting all ten predicates left the suite green; `lib/riemann.ledger` was still named by the design after its deletion; the header of the closed file said "no primitive" when ten `imported` ones are on its line.
- Open, W12: the sort gate is a hand-written list of three rules rather than a reading of `Rule::primitive()`, so a new rule with a primitive would be ungated; and `Atom::Call` accepts an undeclared name as a statement, which is why the deleted predicates were silent.
- W12 landed: the sort gate is one path derived from `Rule::primitive()`, called from the single dispatch point, so a rule reading a nested proof is gated too; an application in no table is refused; a parameter name is claimed and cannot repeat.
- The last amendment (`sktvwlntqwup`, two fixtures and the name rules) landed without a further pass: it is one commit off the tip the pass had already reviewed, and its two new refusals are pinned. Recorded here because a review that did not happen should not read as one that did.
