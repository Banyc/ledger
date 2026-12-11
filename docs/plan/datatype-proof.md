# A datatype's proof, self-contained

`data Tree(A) = leaf | node(Tree(A), A, Tree(A))` generates its encoding, its constructors and the six
laws. It does not generate their proofs: `crates/kernel/src/data.rs` splices one of three hand-written
scripts, renamed onto the declaration's names. This is the plan for removing that.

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
declarations are cited at most once. This is what decides which of the designs below is worth its
cost, and it is the first thing to measure properly (§4, S1).

## 3. Three designs, and what blocks each

**D1 — one encoding for every shape.** Always the four-field record `[address, level, tag, payload]`,
kids `{p in Domain(t): p = 2q || p = 2q + 1}`, and the count of a record's kids read from the tag
through the already generated `Arity`/`Arity_of`. Arity 0 then has no kids and arity 1 has one, both
by the same text; the level field is what excludes the stray chain (`3, 6, 12`) that forced the
successor arithmetic for arity 1 in the first place. Three scripts become one, 17 `Variant::` sites
become parameters of one text builder, and the payload slot exists for a shape that records no payload
(the conjunct is vacuous rather than absent). Not blocked. Cost: the binary script's steps that unfold
`Kids = {2q, 2q+1}` into two named addresses need the kid count from the tag instead — the statements
are already per-constructor, so this is a re-proof, not a redesign.

**D2 — the laws once, over an interface.** State `Cases`, `Inj`, `Disjoint`, `Induction` once as a
lemma over parameters (`Code`, `Kids/2`, `Rank/2`, `Im/3`), with the interface as `given`s, and prove
them once in a checked file. **Blocker measured in the language, not assumed:** a law statement cites
the constructor as a term — `P(Tree_node(l, x, r))` — and a lemma that never names the constructor
cannot prove it. The language has no function parameter (no function sort; a lemma's parameters are
sets and relations), so the nearest shape-generic statement is induction over `Kids` and `Unshift`:
`all t in Code: (all k in Kids(t, root): P(Unshift(t, k))) => P(t)`. The constructor-cases statement
then has to be *derived* from it, per shape — a bridge that mentions the constructors and reads
`Kids` for a node. D2 therefore does not delete the per-shape work; it shrinks it to the bridge. What
D2 buys is that the induction-over-rank proof (the `Node`/`Ok`/`Level`/`Block` mass) is written once
instead of three times.

**D3 — a fold, so arity is not a case at all.** `rank_c` is `1 + Σ(kids)`, and a sum is written by
listing summands, so the statement is arity-shaped. A `def` here has a non-recursive body, and the
language has no recursion (induction is a rule, not a definition form). A relational fold over a `Seq`
witness — `Fold(xs, s)` with the two equations of a structural recursion — would be a **new
definitional form**, with its own soundness argument (`Seq` is inductive and `seq_induction` is
already a rule). That is new trust, so D3 needs a decision, not a commit. It is the only route past
arity 2: with it the width guard goes and `[Field::Recur, …]` any count is provable.

Ranked: D1 is a re-proof with no new surface. D2 is a factorisation whose size S1 must measure. D3 is
the general answer and the only one that adds trust.

## 4. The plan

**S1 — measure the mass.** Classify every declaration of the three scripts by role: (a) a `Seq`/`Card`/
`Range` fact that mentions no generated name, (b) a definitional read (unfold `Ok`, `Domain`, `Kids`,
`nth`, `Card_of`), (c) the proof's own vocabulary (`Block`, `Im`, `Tiled`, `Junk`, `Spine`), (d) one of
the six laws. Deliverable: the table, with counts per class and the citations each class supplies.
Acceptance: every declaration has exactly one class, and the counts sum to the script's declaration
count. No code change.

**S2 — the vocabulary to the library.** Whatever S1 classes as (a) moves to `std/seq`, `std/set` or
`std/int` once and leaves the scripts; whatever is (c) but shape-free joins them. Acceptance: the
declarations leave the scripts, the three scripts shrink by the measured count, and `std/main.ledger`
still checks 0 refused with the counts updated.

**S3 — D1, one encoding.** Emit the four-field record for every shape, with kid count from the tag;
re-prove the six laws and the 13 definitions once; delete two of the three scripts and the `Variant`
dispatch, replacing it with two parameters of one text builder (record width and the kid predicate),
both read from the declaration. Acceptance: one script; `rg 'Variant::' crates/kernel/src/data.rs` = 0;
the three shapes still certify; a declaration that writes arity 1 with a payload and one that writes
arity 0 exercise the same text.

**S4 — D2, the interface.** State `Cases`/`Inj`/`Disjoint`/`Induction` once over `Code`/`Kids`/
`Unshift`/`Rank`, prove them once, and emit per declaration only the bridge and the six citations.
Acceptance: the generated law proofs are six citations plus the bridge; the interface file is ordinary
`std/` text, counted like any other lemma; no `given` of the interface is left undischarged anywhere
(the generator emits the bridge that discharges it, or the declaration is refused).

**S5 — delete the script.** `data_script*.ledger` gone; the generator carries names, the encoding
schema and the six citations. Acceptance: `rg 'lemma ' crates/kernel/src/data*.rs` = 0; a fourth
datatype (arity 1 with a payload, or `Count`) certifies with no edit; a datatype whose only difference
is its name and payload set produces emission text that differs only there.

**S6 — D3, if taken.** The fold as a definitional form, then the width guard's deletion and an arity-3
datatype certified from a one-line declaration. Needs the decision named in §3 before any of it is
written.

## 5. Acceptance for the whole

- `data X = …` plus its `use` lines certifies a datatype of any admitted shape with no hand-written
  definition and no hand-written proof in the file.
- The generator holds no lemma text and no shape branch: the two structural tests above are the test.
- Nothing is weakened: the six statements are byte-identical to `tests/data/{tree,list,nat}.ledger`,
  which stay as the cross-check, and a law may not lose a conjunct or a premise.
- The audit of a generated law still names only `arith`/`ring`/`nlinarith` and prints
  `backend: check`; no `unbacked` line.

## 6. What must not move

65 rules, 5 primitives, no `axiom`, no `source: lean:`/`from: lean:`, `std/` 0 refused. The refusals
that exist stay pinned: two payload sorts, generated name the file already spells, forward use, two
field arguments, two instantiations, the recursion width. A per-datatype-name branch in the generator
stays a defect, not a shortcut.

## 7. Stop conditions

- **S6/D3 needs a new definitional form.** Stop and ask; a recursive definition is new trust.
- **S1 measures the mass as bridge.** If (c) and (b) are most of the lines and (a) is small, the
  scripts are mostly the constructor↔relation bridge, D2 saves little, and the plan's answer is D1
  plus S5's residue: one script, per shape, schema-generated. Record the count that shows it.
- **D2's interface cannot state `Induction` without naming a constructor.** Then the interface is
  stated per shape and only its proof body is shared; measure whether the three bodies are one text.

## 8. Order and cost

S1 is a day's measurement and decides S2's size. S3 is the largest single piece: one re-proof over a
unified encoding, with the tree's 8,118 lines as the reference. S4 is only worth starting if S1 shows
the law mass is separable from the bridge. S5 is small once S4 lands. S6 is a design with a trust
decision, and is not part of this plan's acceptance.
