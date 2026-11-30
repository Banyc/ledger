# Plan: the Lean development, in ledger

Six trains are on `main`. They give the trusted base a home, an audit, four number
sorts, function symbols, uninterpreted predicates and an `import` primitive. This
plan spends that machinery on the development itself.

## What is being transcribed

The development is `lsernau/grh-lean`, a clone of which is readable at
`$GRH` (the master passes the path with each brief). Measured from the tree, not
remembered:

| part | files | `theorem`/`lemma` | what it is |
| --- | --- | --- | --- |
| `src/Statements.lean` | 1 | 0 | five `Prop` definitions, 16 lines, `Mathlib` only |
| `src/Main.lean` | 1 | 5 | the five entry theorems, each one line from `New.*` |
| `src/New/` | 306 | 7,095 | the proof proper |
| `src/Lib/` | 493 | 10,311 | the library it is built on |
| Mathlib | — | ~1.5M lines | stubbed, as permitted |

So "the user's Lean code" is 800 files and 17,406 declarations over a stubbed base.
The five statements are 16 lines and they are the specification.

## Decisions

- Mathlib stays stubbed. A Mathlib fact is an `imported` primitive with a citation, or a `symbol`; it is never transcribed.
- A transcribed declaration keeps the Lean name. `New.zeros_on_line` is one ledger lemma called `New.zeros_on_line`, so a reader can find it in the tree.
- The statement comes before the proof. A declaration whose statement cannot be written in ledger gets a `predicate`; its proof is attributed until the vocabulary exists.
- Citations are read from the tree, never invented. `source: lean:New.<Module>.<decl>` is a path into the clone, and `GRH` is the authority for it.
- Proved means proved here. `imported` means attributed. Every file reports both counts, so a module that is 100% attributed cannot read as finished.
- `/tmp` is not a source of truth; the generator takes the tree path as an argument.

## Stages

| stage | what it buys | size |
| --- | --- | --- |
| P1 | the five statements and the five entry theorems, transcribed with real citations; the fabricated `Alpoege.RH.*` citations replaced | 2 files |
| P2 | `ledger gen --lean <path>`: one ledger file per Lean module, one declaration per `theorem`/`lemma`, real citations; `develop/` checkable end to end | a crate, 800 files, 17,406 declarations |
| P3 | a `report` verb: per file and per tree, proved vs attributed, so the fraction is a number instead of an adjective | 1 crate |
| P4 | repay: transcribe the declarations ledger can actually decide — integer and set-theoretic leaves of `New.*` first, since those need no analysis | unknown, bounded by P5 |
| P5 | the analysis: real arithmetic as a decision primitive, then limits, then complex analysis. This is the wall, and every earlier stage is cheap next to it | Mathlib-scale |
| P6 | module by module, the proofs themselves. 306 files in `New/`, each a train item, most blocked on P5 | years |

P1 through P3 are this week's work and they are what makes the rest measurable. P4
pays down what the current primitives can decide. P5 is a different project.

## Honesty

- A tree of 17,406 attributed declarations is an *index* with a checkable citation syntax, not a formalization. P3's report is what keeps that from being misread: it prints `0 proved, 17,406 attributed` if that is the truth.
- No stage may describe an attributed declaration as proved, and no document may call the tree a proof of the Riemann hypothesis. The five statements are Mathlib's; the proof is the Lean development's; ledger's contribution is the citation graph, the checked composition, and whatever P4 repays.
