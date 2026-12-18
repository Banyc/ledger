# The rest of first-order expressiveness, after 48 rules

> Historical tally: the counts in this file are those at the end of next3 (1354 declarations, 1146
> proved, 38 rules), superseded by `docs/plan/expressiveness-next4.md` §Final tally (1350
> declarations, 1138 proved, 38 rules).

Every count in §1–§5 and in each `## Jn measured` section is the measurement at that stage. The
counts of the tree are in `## Final tally` at the end, and that section is the one to read.

At this stage: retired so far by definitions were the nine sequence rules (`Append`/`Nth`/`Repeat`),
the seven `gfold`/`of_fn`/`filter` rules (relations with described terms), the two `product` rules
(`Pow`), the two `powers` rules (`PowSeq`), and `seq_induction`/`cons_inj` (the sequence is a declared
sort). The rule list was 48. Thirteen of the 48 were still rules *about a built-in term former*:

| term former | rules |
| --- | --- |
| `power_set(A)` | `power_set_in`, `power_set_out` |
| `union(A, B)`, `s_union(S)` | `union_in`, `union_out`, `s_union_in`, `s_union_out` |
| `pair(A, a, b)` | `pair_in`, `pair_out` |
| the empty set | `empty_elim` |
| a comprehension `{x in S: φ}` | `comprehend_in`, `comprehend_out` |
| `cond(P, a, b)` | `cond_pos`, `cond_neg` |

The other 35 are the logic (`hypothesis`, `modus_ponens`, `and_intro`, …, `ex_falso`, and the three
block forms `suppose`, `intro`, `witness`), equality and set extensionality (`eq_refl`, `eq_subst`,
`set_ext`, `duality`), the four primitive rules (`arith`, `rat_arith`, `ring` and the `well_ordering`
axiom — the fifth primitive, `nlinarith`, is a decision no rule carries), `z_in`, `classical`, the
description `the_intro`, and the declaration principles (`data_inj`, `data_disjoint`, `data_induction`,
`relation_induction`, `quotient_lift`). Those are the logical core and the declarations' own
elimination forms — they are meant to be rules, and the plan does not touch them.

## 1. Comprehension-defined terms (eleven set-former rules)

Each is the *membership law* of a term former that had no definition at this point: `x in
power_set(A)` is a rule, not a reduction, because `power_set` was a keyword. The language now defines
by comprehension (`Inter(A, B) = {x in A: x in B}` in `std/set/algebra.ledger` is a `def` whose
membership is `comprehend_out`), so the fix is a **definition whose equation is its membership**:

```
def power_set(A) = {S in Set(A): all x in S: x in A}
def union(A, B)  = {x in Set Int: x in A || x in B}
```

and `power_set_in` becomes the definition's left-to-right equation, `power_set_out` its right-to-left.
That is the same move as `Pow`'s `@[simp]` equations: the fact is a theorem over a definition, not a
rule. `comprehend_in`/`comprehend_out` are the base of the form and can be the
two rules that stay — a comprehension is what a definition *is* — so the honest target is **eleven
rules retired, two kept**, and that split should be decided first and recorded.

## 2. `cond` as a definition (two rules)

`cond(P, a, b)` is a term former with two rules (`cond_pos`, `cond_neg`). With the measure form's
pattern, a `def cond(P, a, b) = match …` is not available on a statement; the first-order form is a
definition whose **two equations are theorems** under the premise and its negation
(`P => cond(P, a, b) = a`, `!P => cond(P, a, b) = b`), emitted as `@[simp]` `if_pos`/`if_neg` over
Lean's `if`. `cond_pos`/`cond_neg` then retire. Judged not worth it in the previous plan; it is now
the only rule pair left that is not a set membership, and it is three lines of emission.

## 3. Induction on a stated well-founded relation

H3 gave *recursion* on a stated relation (`decreasing R well-founded by W`). The dual is missing: a
proof cannot yet be by **induction on a stated well-founded relation** — `all x in S: (all y in S:
R(y, x) => P(y)) => P(x)` gives `all x in S: P(x)` from the same minimal-element lemma `W`. That
is one rule (`well_founded_induction`), emitted as Lean's `WellFounded.induction` from the same
`Ledger.wellFounded_of_minimal W`, so it is Lean's recursor and not an assumption. It is the natural
companion to `decreasing R` and the last form the relation work left out.

## 4. A quotient normal form

`quotient` gives the class map and a representative (`Quot.out`) with `map(rep(c)) = c`. It does not
give a *canonical* representative (a normal form), and the record says why: the three laws
`refl/symm/trans` do not name one. Add an optional obligation — a predicate `Canon(a)` with
`all a: some b: … && Canon(b)` and uniqueness up to `R` — checked like the other three, so `quotient`
can state `Canon(rep(c))` and a normal form exists for a declaration that supplies the predicate
(a least element, a representative of a residue class). `std/int/modular.ledger`'s `Class_q` is the
first candidate.

## 5. The record

One line per retirement with its replacement; `ledger rules` before (48) and after (38); the surviving
38 named by class (logic, equality, the primitive rules, the comprehension, the description, the
declaration principles) with the note that they are meant to be rules; and every doc count equal to
the binary. `## Final tally` below is that record.

## Order and acceptance

**J1** the ten comprehension-term retirements plus `empty_elim` (and the decision on the two that stay) → **J2**
`cond` as a definition → **J3** `well_founded_induction` on a stated relation → **J4** the optional
`Canon` obligation → **J5** the record.

For the whole: `ledger check std/main.ledger` 0 refused and 0 attributed; `check --audit`
`backend: check` and **0** `unbacked`; no `axiom`, no `source: lean:`/`from: lean:`, `primitives` 5;
`ledger rules` strictly smaller at J1 and J2 with every retirement named with its replacement; every
count in `README.md`, `docs/` and `crates/cli/tests/tree.rs` equal to the binary; the release gate
green including `the_release_gate_certifies_std_main`.

## Out of scope, stated once

A function sort, lambdas, `funext`, quantification over a function or a relation as an object; mutual
or nested recursion between two sorts; coinduction; a general termination prover; a decision procedure
beyond the five primitives; `source: lean:`; the `Z` → `Int` rename; and — deliberately — the 36
logical and declaration rules, which are the core and are meant to be rules.

## J1 decision: the split

The table in §1 has thirteen rows; `cond_pos`/`cond_neg` are J2 and are left untouched by J1, so
eleven rules concern set term formers. Two are the base of the form and stay:

- `comprehend_in`, `comprehend_out` — a comprehension is what a definition is, and the two rules are
  its membership law at every set term the tree defines.

The other nine retire: `power_set_in`, `power_set_out`, `union_in`, `union_out`, `s_union_in`,
`s_union_out`, `pair_in`, `pair_out`, and `empty_elim`. Each becomes a named theorem over a
comprehension definition:
`Power_set(A) = {S in Set(power_set(A)): all x in S: x in A}`,
`Union(A, B) = {x in Set(A | B): x in A || x in B}`,
`S_union(S) = {x in Set(s_union(S)): some A in S: x in A}`,
`Pair_set(A, B) = {p in Set(pair_set(A, B)): some a in A: some b in B: p = pair(a, b)}` (the rule
pair is the product `pair_set`, not the Kuratowski `Pair(A, a, b)` of `std/set/relation.ledger`),
and `Empty_set(W) = {x in W: false}` (the universe `W` is what makes the form total at every element
sort, exactly as the other four carry it).
The keyword spellings stay as notation that elaborates to those definitions. The rule list shrinks by
eight at this stage, from 48 to 40; `empty_elim` retires with the audit fix below, on top of J4, and
the final count is `## Final tally`'s.

`empty_elim` is the row that this plan first kept and then retired. The fact it stated — nothing is an
element of `{}` — is the membership law of the empty set, which is a comprehension with a `false`
body, so the honest form is a definition and a named theorem: `empty_elim` states `x in {}` gives
`false` and is proved by `comprehend_out` on that `false` body, exactly as `union_out` is proved by
`comprehend_out` on a disjunction. Two places in the kernel then have to treat the written `{}` as
the empty set: `canonical_witness` rewrites an `Empty_set` application to the bare former, which is
the same normal form the other four formers' applications get, so a `{}` the tree writes and the
empty set the erasure writes are one term; and the emitter renders a `nth` whose third argument is
that empty set as Lean's `default`, because the element default of a set sort *is* the empty set and
Lean's word for it is `default`.

## J1 measured

The five definitions are in `std/set/terms.ledger` (`Power_set(A, W)`, `Union(A, B, W)`,
`S_union(S, W)`, `Pair_set(A, B, W)` and `Empty_set(W)`, each a comprehension over its universe
parameter `W`, supplied by the notation as `Set(term)`). Nine rules are scoped in J1 — `power_set_in`,
`power_set_out`, `union_in`, `union_out`, `s_union_in`, `s_union_out`, `pair_in`, `pair_out` and
`empty_elim` — each a named theorem with its old statement in the same file, every `std/` citation
re-pointed. Eight land at the stage commit (`53f4754`): the counts there were `ledger rules` 48 →
**40**, `ledger check std/main.ledger` **1337** declarations and `ledger report` **1131** proved,
`primitives` 5. `empty_elim` lands later, after J4, and is measured in `## empty_elim measured`.

`empty_elim` is `lemma empty_elim(x): given 1: x in {} prove: false`, proved by `comprehend_out` on
the `false` body and `and_elim_r` after it; every citation of the old rule is re-pointed to it with
its variable named, `empty_elim(x = k, 14)`. `{}` is notation for `Empty_set(Set(term))` wherever the
definition is in scope, and `Env::SET_FORMERS` carries the name, so the emitter puts the definition
in scope for every module exactly as it does the other four. `empty_elim` is not retired at this
commit; `## empty_elim measured` records that step.

## J2 measured

`cond` is a definition by its two equations, and the equations are the named theorems `cond_pos` and
`cond_neg` in `std/logic/conditional.ledger`: `P(x) => cond(P(x), a, b) = a` and
`!P(x) => cond(P(x), a, b) = b`. The predicate parameter `P/1` with the hole `x` states one equation
for every condition formula, and the hole is supplied at each citation, so no file or datatype is
special-cased. A premise that decides the condition reduces the term to that arm, so each proof is
`eq_refl`; the statements are emitted over Lean's `if`, and that step's `simp_all` closes them with
Lean's `if_pos` and `if_neg`. The kernel rule that read the two shapes is gone: a wrong premise is a
citation's premise mismatch, not a rejected shape.

Two rules retired, each with its replacement:

| retired rule | replacement |
| --- | --- |
| `cond_pos` | named theorem `cond_pos` in `std/logic/conditional.ledger`, same statement |
| `cond_neg` | named theorem `cond_neg` in `std/logic/conditional.ledger`, same statement |

Every `std/` citation is re-pointed to the theorem with its condition, hole, index and two arms; the
`cond(...)` keyword spelling is unchanged at every definition site. At the stage commit
(`7f63f91`) `ledger rules` 40 → **38**, `ledger check std/main.ledger` **1339** declarations and
`ledger report` **1133** proved, `primitives` 5.

The two theorems are emitted `@[simp]`: an equation whose one end is a conditional is one of the
conditional's equations, the rewrite Lean's `if_pos`/`if_neg` make, so `emit::structure` writes the
attribute on it, the way a measure's equations are written. The emitted module is

```lean
@[simp] theorem cond_pos {α0 : Type} {α2 : Type} {P : α0 → Prop} (x : α0) (a : α2) (b : α2) [inst_cond_0 : Decidable (P x)] (h1 : P x) : (if P x then a else b) = a := by
@[simp] theorem cond_neg {α3 : Type} {α5 : Type} {P : α3 → Prop} (x : α3) (a : α5) (b : α5) [inst_cond_0 : Decidable (P x)] (h1 : ¬(P x)) : (if P x then a else b) = b := by
```

so a downstream proof rewrites `cond(P(x), a, b)` with `simp` and needs no citation, which
`crates/certify/tests/emit.rs` pins on the tree's own module and
`crates/certify/src/emit/mod.rs` pins on an equation of each shape. No other theorem in the tree
carries the attribute.

## J3 measured

The dual landed, and it is the rule the plan named: `well_founded_induction`, sparkled as the step
`all x in S: P(x) by well_founded_induction(1, R = Desc, W = Desc_wf)`. `R` and `W` are the two names
a `decreasing R well-founded by W` declaration cites, written as ordinary rule arguments and read as
names rather than as terms — a relation is no term of the language and a lemma is no term either, so
`Rule::takes_names` is the one flag that says the line's arguments are the declaration names.

The kernel's check is H3's, not a second one: `check_well_founded(subject, relation, well_founded)`
in `crates/kernel/src/function.rs` is the one function the recursion and the rule both call, so `R`
must be a declared relation of two columns at one sort and `W` a proved closed lemma whose statement
normalizes to the canonical minimal-element form, and the rule reads the carrier sort the check
returns. The conclusion is `all x in S: P(x)` at exactly that carrier, and the one premise must be
the induction step `all x in S: (all y in S: R(y, x) => P(y)) => P(x)`, compared up to the names it
binds. There is no schema argument: `P` is the conclusion's own body, and the kernel builds the
expected step by substituting a fresh name for the conclusion's binder.

The emission is Lean's own recursor. For `Desc_induction` in `std/int/well_founded.ledger` the step
emits

```
exact fun a ha => WellFounded.induction (C := fun (x : ℤ) => (x ∈ (Set.univ : Set ℤ)) → (P x)) (Ledger.wellFounded_of_minimal_set (R := Datatype.Desc) Desc_wf) a (fun z ih hz => h1 z hz (fun y hy hr => ih y hr hy)) ha
```

so Lean's kernel runs the induction and the rule adds no axiom, no `sorry` and no `opaque`. The
prelude bridge is the one H3's `WellFoundedRelation` instance uses (`minimal_bridge` chooses
`wellFounded_of_minimal` or its set-former twin for the recursion and the rule alike), and
`relation_constant` spells the relation for both.

`std/int/well_founded.ledger`'s `Desc_induction` is the worked example and the one use of the rule:
it states the principle once, over the predicate parameter `P/1`, so a caller cites it as
`Desc_induction(P = 0 < hole, hole = hole, …)` the way `Excluded_middle` states its case split. The
refusal fixture is `tests/refusals/well_founded_induction_no_lemma.ledger`, a declared relation with
no minimality lemma, whose message is pinned in `crates/cli/tests/refusals.rs`:

```
well_founded_induction on `Below` citing `Below_wf`, and the well-foundedness the line cites,
`Below_wf`, is no lemma
```

Counts at the stage commit (`34b74b7`): `ledger rules` 38 → **39**, `ledger check std/main.ledger`
**1340** declarations and `ledger report` **1134** proved, `primitives` 5. `docs/shape.md` §2.4 lists
the rule with its one premise and its conclusion and §2.3's relation section carries the form,
`README.md` and every doc count equal the binary, and `crates/cli/tests/{data,tree}.rs` count 38 lines
of `ledger rules`.

## J4 measured

The optional obligation landed as three lines after the three laws: `canon: P` names the predicate,
and `canon_exists:` and `canon_unique:` state the two laws and cite the proved lemmas that discharge
them. The predicate is a `def` of one variable at the base sort — the macro form the tree already
states `Congruent`, `Class` and `Range` with, not a `predicate`, so nothing is assumed. The kernel
reads it at one variable, unfolds it, and builds the two canonical laws from it: the existence
`all a in Base: some b in Base: P(b) && Rel(a, b)` and the uniqueness
`all a in Base: all b in Base: P(a) && P(b) && Rel(a, b) => a = b`. Both statements are written in the
declaration exactly as the three equivalence laws are, and both are checked twice over — the stated
formula against the canonical law, and the cited lemma's proved statement against the same law, with
the lemma required to be proved in the tree. A predicate that is no definition, a statement that is
not the law, and a lemma that is only an `axiom` are three different refusals.

The declaration with a canonical form generates two more law facts, `Q_rep_canon(c)` stating `P(Q_rep(c))`
and `Q_canon_rep(a)` stating `P(a) => Q_rep(map(a)) = a`, and its emitted Lean writes the predicate as
`def Q_canon (x : Base) : Prop`, proves `Q_rep_class_canon (c : Q) : ∃ b, Q_canon b ∧ Q_q b = c` from
the existence obligation at `Quot.out c` and `Quot.sound`/`Quot.out_eq`, and defines the
representative as `Classical.choose (Q_rep_class_canon c)`. `Q_rep_eq` and `Q_rep_canon` are the
choice's two components, and `Q_canon_rep` is the uniqueness obligation at `Q_rep (map a)`, `a`, the
functor law `Q_rep_canon (Q_q a)` and `Quotient.exact` of `Q_rep_eq (Q_q a)`. Lean checks the module
with no `axiom` declared and no `sorry` or `opaque` written. A declaration without the three lines
emits the bytes it emitted before: `Q_rep` is `Quot.out` and `Q_rep_eq` is `Quot.out_eq`.

`std/int/modular.ledger`'s `ModEq` is the first use. Its predicate is

```
def ModCanon(a : ModPoint) =
  some n in Z: some x in Z: a = ModPoint_mod_point(n, x) && (0 < n => x in Range(n)) && (n < 0 => x in Range(0 - n))
```

— a positive modulus reads the range `Range(n)`, a negative one the range of its negation, and a
point of modulus zero is the only element of its class — with `ModEq_canon_exists` and
`ModEq_canon_unique` proved from the file's own `Division` and range facts, the two lemmas
`Congruent_negate`/`Congruent_negated` that move a congruence between a modulus and its negation, and
the three range cases `Range_pos_eq`, `Range_neg_eq` and `Range_zero_eq`. The first fact read off the
two generated laws is `Residue_rep_of_range`: `ModCanon(Residue_rep(Class_q(k, n)))` and
`Residue_rep(Class_q(k, n)) = ModPoint_mod_point(n, k)` for `0 < n` and `k in Range(n)`.

The fixture is `tests/data/quotient_canon.ledger` — `Alike` relates every two bits, `CanonBit(a)` is
`a = Bit_zero`, and the class collapses to `Bit_zero` — with its emission and Lean build in
`crates/certify/tests/data.rs` and its check in `crates/cli/tests/data.rs`. The refusals are
`tests/refusals/quotient_canon_unproved.ledger`, whose `canon_exists` cites an `axiom`, and
`tests/refusals/quotient_canon_uniqueness.ledger`, whose `canon_unique` is stated of the relation
alone, with their messages pinned in `crates/cli/tests/refusals.rs`.

Counts at the stage commit (`58c10c3`): `ledger rules` **39** (this stage retires and adds none),
`primitives` 5, `ledger check std/main.ledger` **1352** declarations with 0 refused, `ledger report
std/main.ledger` ends `tree: 1145 proved, 0 attributed`, audit 0 unbacked.
`docs/shape.md` §2.3's quotient section carries the optional three lines, the two generated laws and
the emitted form, `README.md` and every doc count equal the binary, and
`crates/cli/tests/{data,tree}.rs` count 38 lines of `ledger rules`.

## empty_elim measured

The audit's reading of the objective is that the empty set belongs with the four other set formers,
so it retires after J3 and J4 rather than being kept: `Empty_set(W) = {e in W: false}` is the fifth
definition in `std/set/terms.ledger` and `empty_elim` is the ninth named membership theorem there,
`lemma empty_elim(x): given 1: x in {} prove: false`, proved by `comprehend_out` on the `false` body
and `and_elim_r`. `{}` elaborates to `Empty_set(Set(term))`, `Env::SET_FORMERS` carries the name, and
`canonical_witness` rewrites an application to the bare former, so a written `{}` and the empty set
the erasure writes are one term; the emitter renders a `nth` whose third argument is that empty set
as Lean's `default`, because the element default of a set sort is the empty set.

At the commit (`fba6d3f`): `ledger rules` 39 → **38**, `ledger check std/main.ledger` **1354**
declarations and `ledger report` **1146** proved, `primitives` 5, audit 0 unbacked. The eleven
retirements this plan names — nine set formers, `empty_elim` among them, and the two `cond` rules —
are all absent from `ledger rules`, with `comprehend_in` and `comprehend_out` the two set-former rules
that stay.

## Final tally

Measured on the tree, not on the stage reports: `ledger rules` prints **38** lines, `ledger
primitives` **5**, `ledger check std/main.ledger` **1354** declarations with **0** refused,
`ledger report std/main.ledger` ends `tree: 1146 proved, 0 attributed`, and `ledger check --audit
std/main.ledger` prints 1,146 audit lines of which **0** are `unbacked`. `ledger rules` has no line
for any rule named as retired below, and `ledger certify std/main.ledger` writes the definitions,
theorems, `WellFounded.induction` and `Classical.choose` this section names.

### The five items

| item | what it did | its exact reason |
| --- | --- | --- |
| J1 | retired nine rules, kept two | the five set term formers are comprehension definitions in `std/set/terms.ledger`, so each membership fact is a named theorem over a definition rather than a rule. The split decision: `comprehend_in` and `comprehend_out` stay, because a comprehension is what a definition *is*; `{}` is `Empty_set(W) = {x in W: false}`, so `empty_elim` is a theorem like the other eight |
| J2 | retired two rules | `cond` is a definition whose two equations are the named theorems `cond_pos` and `cond_neg` in `std/logic/conditional.ledger`; a premise that decides the condition reduces the term, which is `eq_refl` |
| J3 | added one rule | `well_founded_induction` is the dual of recursion on a stated relation: the one premise is the induction step and the conclusion `all x in S: P(x)`, emitted as Lean's `WellFounded.induction` from the same checked minimal-element lemma `decreasing R well-founded by W` cites, so it is Lean's recursor and no assumption |
| J4 | kept every rule and added none | the optional `canon:`/`canon_exists:`/`canon_unique:` lines on `quotient` add three checked obligations and a canonical representative built by `Classical.choose`; the three laws were already checked, so nothing enters the rule list. First use: `Residue` in `std/int/modular.ledger`, whose canonical representative states `Residue_rep_of_range` |
| J5 | this record | no rule, no declaration, no emission moved |

The plan's term-former table carried thirteen rule names. Two stay (`comprehend_in`,
`comprehend_out`: a comprehension is what a definition is) and eleven retired — nine in J1, two in
J2, so thirteen minus the two that stay. One rule was added, in J3. The rule list went 48 → 38.

### The 38 surviving rules, by class

These are the logical core and the declarations' own elimination forms. They are meant to be rules:
no item of this plan touches them, and each is a rule because its statement is an inference rather
than a theorem over a definition.

| class | n | rules |
| --- | --- | --- |
| logic: the sixteen inference rules | 16 | `hypothesis`, `modus_ponens`, `imply_intro`, `and_intro`, `and_elim_l`, `and_elim_r`, `or_intro_l`, `or_intro_r`, `or_elim`, `all_intro`, `all_elim`, `some_intro`, `some_elim`, `not_intro`, `not_elim`, `ex_falso` |
| logic: the other four | 4 | `classical`, and the three block forms `suppose`, `intro`, `witness` |
| equality and extensionality | 4 | `eq_refl`, `eq_subst`, `set_ext`, `duality` |
| membership of a set constant | 1 | `z_in` |
| the primitive rules | 4 | `arith`, `rat_arith`, `ring`, `well_ordering` |
| the description | 1 | `the_intro` |
| the comprehension | 2 | `comprehend_in`, `comprehend_out` |
| the declaration principles | 6 | `data_inj`, `data_disjoint`, `data_induction`, `relation_induction`, `well_founded_induction`, `quotient_lift` |

The twenty logic rules are the object logic; the four equality rules, `z_in`, the four primitive
rules, `the_intro` and the two comprehension rules read nothing but the statement they conclude;
and the six declaration principles read the declaration a replay registered. Sixteen plus four plus
four plus one plus four plus one plus two plus six is 38.

`ledger primitives` lists five: the four rules' names above plus `nlinarith`, which is the one
primitive no rule carries — a step writes it in its own name, `by nlinarith(1, 2)`, and `certify`
answers it with the certificate Lean checks.

### The eleven retirements, each with its replacement

| retired rule | replacement |
| --- | --- |
| `power_set_in` | named theorem `power_set_in` in `std/set/terms.ledger`, over `Power_set(A, W) = {S in W: all x in S: x in A}` |
| `power_set_out` | named theorem `power_set_out`, same definition |
| `union_in` | named theorem `union_in` over `Union(A, B, W) = {x in W: x in A \|\| x in B}` |
| `union_out` | named theorem `union_out`, same definition |
| `s_union_in` | named theorem `s_union_in` over `S_union(S, W) = {x in W: some A in S: x in A}` |
| `s_union_out` | named theorem `s_union_out`, same definition |
| `pair_in` | named theorem `pair_in` over `Pair_set(A, B, W) = {p in W: some a in A: some b in B: p = pair(a, b)}` |
| `pair_out` | named theorem `pair_out`, same definition |
| `empty_elim` | named theorem `empty_elim` in `std/set/terms.ledger`, over `Empty_set(W) = {x in W: false}`: `x in {} => false`, proved by `comprehend_out` on the `false` body and `and_elim_r` |
| `cond_pos` | named theorem `cond_pos` in `std/logic/conditional.ledger`: `P(x) => cond(P(x), a, b) = a`, emitted over Lean's `if` and closed by `if_pos` |
| `cond_neg` | named theorem `cond_neg` in `std/logic/conditional.ledger`: `!P(x) => cond(P(x), a, b) = b`, emitted over Lean's `if` and closed by `if_neg` |

Each definition is a comprehension over its own universe parameter `W`, and the notation supplies
`W` as `Set(term)`, so `power_set(A)` writes `{S in Set(power_set(A)): all x in S: x in A}`. The
keyword spellings stay as notation elaborating to the definitions; every `std/` citation is
re-pointed to the named theorem.

### The rule count, in order

| rules | why |
| --- | --- |
| 69 | the list at the start of this line of work, after `relation_induction` (68 → 69) |
| 63 | six retired by definitions: `seq_induction`, `cons_inj`, `product_repeat_succ`, `product_equal`, `powers_length`, `powers_nth` (67 after the first two, 65 after the two product rules, 63 after the two powers rules) |
| 54 | the nine sequence-operation rules retired by the `Append`/`Nth`/`Repeat` definitions |
| 53 | `gfold_equal` retired by the described fold |
| 54 | **+1**: `quotient_lift` added with the quotient declaration — an addition, not a retirement |
| 48 | the six described-term rules retired: `filter_in`, `filter_out`, `filter_distinct`, `of_fn_length`, `of_fn_nth`, `gfold_cons` |
| 40 | J1: the eight set-former rules retired (`power_set_in/out`, `union_in/out`, `s_union_in/out`, `pair_in/out`) |
| 38 | J2: `cond_pos` and `cond_neg` retired |
| 39 | **+1**: J3's `well_founded_induction` — an addition, not a retirement |
| 38 | `empty_elim` retired by `Empty_set(W) = {x in W: false}`, after J4 |

The two increases are the two rules whose statement is an elimination the tree had no way to state
before: `quotient_lift` (a function on a quotient, built by `Quot.lift`) and `well_founded_induction`
(the recursor of a stated well-founded relation). Both are Lean's own construction, so neither adds
a primitive, an axiom or a `sorry`.
