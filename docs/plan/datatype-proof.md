# A datatype's proof, self-contained

`data Tree(A) = leaf | node(Tree(A), A, Tree(A))` generates its encoding, its constructors and the six
laws. It does not generate their proofs: `crates/kernel/src/data.rs` splices one of three hand-written
scripts, renamed onto the declaration's names. This is the plan for removing that, inside first-order
logic.

## 1. What is generated and what is carried

| carried by the generator | carried as text |
|---|---|
| the record encoding, `1`/`2q`/`2q+1` | 13 definitions (`Ok`, `Label`, `Domain`, `Kids`, `Shift`, `Unshift`, `Arity`, `Arity_of`, `Level`, `X`, `X_leaf`, `X_node`, `X_rank`) |
| the six law statements, from the constructors | `data_script.ledger` 8,118 lines / 263 declarations (arity 2) |
| the names, the splice, the refusals, the printer | `data_script_unary.ledger` 3,058 lines / 118 declarations (arity 1) |
| | `data_script_nullary.ledger` 2,641 lines / 113 declarations (arity 0) |

`data.rs` is 953 lines and dispatches on shape at 17 `Variant::` sites. The three scripts share 12
declaration names and no proof text: they are three derivations about three encodings.

The three encodings differ in three constants, not in kind:

| | record | kids of `q` | level field | `rank_c` |
|---|---|---|---|---|
| arity 2 | `[address, level, tag, payload]` | `p = 2q \|\| p = 2q+1` | yes | `1 + m1 + m2` |
| arity 1 | `[address, tag, payload]` | `p = q+1` | no | `1 + m` |
| arity 0 | `[address, tag]` | none | no | `1 + m` |

## 2. Where the lines actually are

The tree script's 252 lemmas, by family: `Node` 38, `Unshift` 23, `Ok` 23, `Junk` 22, `Leaf` 21,
`Block` 21, `Level` 16, `Tree` 10, `Im` 10, `Root` 9, `Spine` 8, `Shift` 8, `Kid` 8, `Pow` 5,
`Kids` 5, `Domain` 5, `Arity` 5, rest 12. It also invents its own definitions — `Extra`, `Junk`,
`Spine_le4`, `Tiled`, `Im`, `Level_of`, `Block_level`, `Block_in`, `Block_keep`, `Block_seq`,
`Rooted` — because the proof needs a vocabulary the encoding does not offer: re-rooting by a block,
the image of an address map, a no-junk class, a spine bound.

So the mass is not the encoding (13 definitions) but the proof's own vocabulary, and 51 of the 263
declarations are cited at most once. That is what decides which design below is worth its cost, and
it is the first thing to measure (§5, S1).

## 3. The first-order boundary

The object logic stays first-order, and nothing in this plan changes that. Lemma parameters are
**schematic**: `Induction(P/1)` in `std/int/induction.ledger` is a scheme whose instance substitutes a
first-order formula, and `Code` (a set), `Kids/2`, `Rank/2`, `A`, `P/1` are all that kind of parameter.
No formula quantifies over a function or a relation as an object; `the(lv, P)` and
`some g in Z: P(g)` take a formula, not a set of formulas. What follows, and it is what decides the
designs:

- **No function parameter.** A law that cites a constructor as a term — `P(Tree_node(l, x, r))` —
  cannot be proved by a lemma that never names the constructor, because the constructor cannot be
  passed as a value. Any shape-generic principle is either stated over relations and then bridged
  per shape, or stated per shape.
- **No fold term.** A `def` is a non-recursive body and the language has no recursion; induction is a
  rule. A fold may be a *relation* `Fold(xs, s)` with the two structural equations, but it is then a
  definitional extension and needs a first-order conservativity argument (unique existence by
  `seq_induction`, the equations as the definition). Not free; see D3.
- **No higher-order comprehension**, no quantification over relations, no `∀` over sorts. A set of
  sets of individuals (`power_set(Seq Int)`) is first-order and stays.

## 4. Four designs, and what blocks each

**D1 — one encoding for every shape.** Always the four-field record `[address, level, tag, payload]`,
kids `{p in Domain(t): p = 2q || p = 2q + 1}`, and the count of a record's kids read from the tag
through the already generated `Arity`/`Arity_of`. Arity 0 then has no kids and arity 1 has one, by the
same text; the level field is what excludes the stray chain (`3, 6, 12`) that forced the successor
arithmetic for arity 1 in the first place. Three scripts become one, 17 `Variant::` sites become two
parameters of one text builder. Not blocked, no new surface. Cost: the steps that unfold
`Kids = {2q, 2q+1}` into two named addresses read the kid count from the tag instead — a re-proof, not
a redesign.

**D2 — the laws once, over an interface of relations.** State `Cases`/`Inj`/`Disjoint`/`Induction`
once with `Code`, `Kids/2`, `Unshift/2`, `Rank/2` as schematic parameters and the interface as
`given`s, and prove them once in a checked file. Blocked in part by §3's first bullet: the
constructor-cases statement has to be *derived* from the relation-based one per shape, so D2 shrinks
the per-shape work to that bridge; it does not delete it. What it buys is that the induction-over-rank
mass (`Node`/`Ok`/`Level`/`Block`, 111 of the tree's 252 lemmas) is written once, not three times.

**D3 — a fold, so arity is not a case.** `rank_c` is `1 + Σ(kids)`, and a sum is written by listing
summands, so the statement is arity-shaped. A first-order fold relation would let one statement say
`1 + Σ(k ∈ Kids)` for any arity: the only route to arity 3 and beyond, and it needs the definitional
extension §3 describes plus a trust decision. Not part of this plan's acceptance.

**D4 — re-found the measure on cardinality, and arity leaves the induction.** The rank the tree's
induction runs on *is* `Card(Domain(t))`: the script reads it through `Card_of(Domain(t), xs, m)` and
`Card_length`. The induction needs no arithmetic decomposition, only that each kid's subtree is
strictly smaller — `Domain(Unshift(t, k))` a proper subset of `Domain(t)`, hence
`Card(Domain(Unshift(t, k))) < Card(Domain(t))` by the cardinality library's own subset and `Card`
facts. That statement is arity-free and first-order: it names a kid, not a summand list. So
`X_rank_c`'s sum identity is not what the induction consumes, and a shape with three recursive fields
has an induction whose measure is available — the sum identity stays as a per-shape convenience where
a consumer wants it (`std/data/tree.ledger`'s `Tree_rooted` reads `Domain` only, never the sum).
Not blocked, no new surface, and it is the first-order answer to what D3 was for.

Ranked: **D1** (mechanical, one encoding) → **D4** (the measure change that makes arity a parameter,
not a case) → **D2** (the shared proof mass) → **D3 only if** a stated sum identity for arbitrary
arity is ever required. D3 is the only one that adds trust.

## 5. The plan

**S1 — measure the mass.** Classify every declaration of the three scripts by role: (a) a `Seq`/`Card`/
`Range` fact that mentions no generated name, (b) a definitional read (unfold `Ok`, `Domain`, `Kids`,
`nth`, `Card_of`), (c) the proof's own vocabulary (`Block`, `Im`, `Tiled`, `Junk`, `Spine`), (d) one of
the six laws, (e) the measure (`Rank`, `rank_c`, the induction). Deliverable: the table, with counts
per class and the citations each class supplies. Acceptance: every declaration has exactly one class,
counts sum to the script's total, and class (e) is separable from (a)–(c) — which is what decides
whether D4 alone lifts the arity guard. No code change.

**S2 — the vocabulary to the library.** Whatever S1 classes as (a) moves to `std/seq`, `std/set` or
`std/int` once and leaves the scripts; whatever is (c) but shape-free joins them. Acceptance: the
measured declarations leave the scripts, `std/main.ledger` still checks 0 refused, counts updated.

**S3 — D1, one encoding.** Emit the four-field record for every shape, kid count from the tag;
re-prove the 13 definitions and the six laws once; delete two of the three scripts and the `Variant`
dispatch, replacing it with two parameters of one text builder read from the declaration (record width,
kid predicate). Acceptance: one script; `rg 'Variant::' crates/kernel/src/data.rs` = 0; the three
shapes certify; an arity-1-with-payload declaration and an arity-0 one both exercise the same text.

**S4 — D4, the measure.** Replace `X_rank_c` as the induction's step with the proper-subset fact
`X_smaller(t, k)`: `k in Kids(t, root) => Domain(Unshift(t, k)) ⊂ Domain(t)`, and run
`X_induction`'s proof on `Card(Domain)` well-founded by `Induction` alone. Acceptance: the induction's
proof cites the cardinality library and no sum; the six statements are unchanged for the shapes that
state a sum; and a declaration with three recursive fields — today `data_three_recursive_fields.ledger`
refused by the width guard — is accepted by `Shape::of` and proves `X_smaller` first. The width guard
is deleted only when that fixture's replacement checks.

**S5 — D2, the interface.** State `Cases`/`Inj`/`Disjoint`/`Induction` once over `Code`/`Kids`/
`Unshift`/`Rank`, prove them once, and emit per declaration the bridge and the six citations.
Acceptance: the generated law proofs are six citations plus the bridge; the interface is ordinary
`std/` text, counted like any other lemma; every `given` of the interface is discharged by the
emitted bridge or the declaration is refused.

**S6 — delete the script.** `data_script*.ledger` gone; the generator carries names, the encoding
schema and the six citations. Acceptance: `rg 'lemma ' crates/kernel/src/data*.rs` = 0; an arity-3
datatype certifies from a one-line declaration with no generator edit; a datatype differing only in
name and payload set produces emission text differing only there.

## 6. Acceptance for the whole

- `data X = …` plus its `use` lines certifies a datatype of any admitted shape with no hand-written
  definition and no hand-written proof in the file.
- The generator holds no lemma text and no shape branch: the structural tests in S3/S6 are the test.
- Nothing is weakened and nothing leaves first-order: the six statements are byte-identical to
  `tests/data/{tree,list,nat}.ledger`, which stay as the cross-check; a law may not lose a conjunct or
  a premise; a law may not quantify over a function or a relation.
- The audit of a generated law still names only `arith`/`ring`/`nlinarith` and prints
  `backend: check`; no `unbacked` line.

## 7. What must not move

65 rules, 5 primitives, no `axiom`, no `source: lean:`/`from: lean:`, `std/` 0 refused. The refusals
that exist stay pinned: two payload sorts, generated name the file already spells, forward use, two
field arguments, two instantiations, the recursion width — the last until S4's fixture proves the
measure covers it. A per-datatype-name branch in the generator stays a defect, not a shortcut.

## 8. Stop conditions

- **A design needs a function or a higher-order parameter.** Stop: that is the boundary of §3, not a
  preference.
- **S4 measures class (e) as inseparable from the arithmetic.** If `X_smaller` cannot carry the
  induction without the sum, the arity guard stays, D1 + D2 are still worth landing, and the count
  that shows it is the record.
- **D3's fold.** Needs a definitional extension and a decision; never smuggled in as a `def`.

## 9. Order and cost

S1 is a day's measurement and decides S2's size. S3 is the largest single piece: one re-proof over a
unified encoding, with the tree's 8,118 lines as the reference. S4 is a proof edit against measured
fixtures and is what lifts the arity guard — the one acceptance criterion today met by refusal. S5 is
only worth starting if S1 separates the law mass from the bridge. S6 is small once S5 lands.
