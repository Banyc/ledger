# A datatype's proof, self-contained

`data Tree(A) = leaf | node(Tree(A), A, Tree(A))` generates its encoding, its constructors and the six
laws. It does not generate their proofs: `crates/kernel/src/data.rs` splices one of three hand-written
scripts, renamed onto the declaration's names. This is the plan for removing that, inside first-order
logic.

## 1. What is generated and what is carried

| carried by the generator | carried as text |
|---|---|
| the record encoding, `1`/`2q`/`2q+1` | 13 definitions (`Ok`, `Label`, `Domain`, `Kids`, `Shift`, `Unshift`, `Arity`, `Arity_of`, `Level`, `X`, `X_leaf`, `X_node`, `X_rank`) |
| the six law statements, from the constructors | `data_script.ledger` 8,343 lines / 241 declarations (arity 2) |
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
is deleted only when that fixture's replacement checks. `Measured: the measure on cardinality` is the
half that landed: the induction cites the library and no sum, and the third address is what is left.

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

## Measured: the 494 declarations

The three scripts held 494 declarations when measured, each a `lemma` or a `def` at column 0: 263,
118 and 113. Every one of them is assigned exactly one of the five classes, and each script's counts
sum to its total.

| script | (a) library fact | (b) definitional read | (c) proof vocabulary | (d) law | (e) measure | sum |
|---|---|---|---|---|---|---|
| `data_script.ledger` (arity 2) | 36 | 157 | 61 | 6 | 3 | **263** |
| `data_script_unary.ledger` (arity 1) | 16 | 82 | 10 | 6 | 4 | **118** |
| `data_script_nullary.ledger` (arity 0) | 16 | 77 | 10 | 6 | 4 | **113** |

The totals: 263 = 36 + 157 + 61 + 6 + 3, 118 = 16 + 82 + 10 + 6 + 4, 113 = 16 + 77 + 10 + 6 + 4, and
`rg -c '^(lemma|def) ' crates/kernel/src/data_script*.ledger` printed 263, 118 and 113 before the
class (a) declarations left them (`Measured: the move to the library`).

The five classes, as the rule below reads them:

- (a) a library fact: the statement names no generated name and no `def` of the script, so the
  declaration is about `Seq`, `Card`, `Range` or `Int` and would move to `std/seq`, `std/set` or
  `std/int` unchanged. 36 / 16 / 16.
- (b) a definitional read: the statement names a generated name — `Ok`, `Label`, `Domain`, `Kids`,
  `Shift`, `Unshift`, `Level`, `Arity`, `Arity_of` or the declaration's own `X`, `X_leaf`, `X_node`,
  `X_rank` — and no `def` of the script, so the declaration states what the encoding means. 157 / 82 /
  77.
- (c) the proof's vocabulary: the 11 / 3 / 3 `def` lines (`Extra`, `Junk`, `Spine_le4`, `Tiled`, `Im`,
  `Level_of`, `Block_level`, `Block_in`, `Block_keep`, `Block_seq`, `Rooted`; `Spine3`, `Above_keep`,
  `Unshift_seq`; `Spine2`, `Above_keep`, `Unshift_seq`) and every lemma whose statement names one, with
  `filter` counted as vocabulary: 50 of the tree's lemmas and 7 of each successor script's. 61 / 10 /
  10.
- (d) a law: the six the generator states, 6 in each script (`Tree_leaf_mem`, `Tree_inj`,
  `Tree_disjoint`, `Tree_rank_c`, `Tree_cases`, `Tree_induction`; `List_nil_mem`, `List_inj`,
  `List_disjoint`, `List_rank_c`, `List_cases`, `List_induction`; `Nat_zero_mem`, `Nat_inj`,
  `Nat_disjoint`, `Nat_rank_c`, `Nat_cases`, `Nat_induction`).
- (e) the measure: `Leaf_rank`, `Kids_rank`, `Tree_rank_unique`; `List_nil_rank`, `List_rank_exists`,
  `List_rank_nonneg`, `List_rank_unique`; `Nat_zero_rank`, `Nat_rank_exists`, `Nat_rank_nonneg`,
  `Nat_rank_unique`. 3 / 4 / 4.

Laws and measure lemmas are named rather than matched on their text, because their statements look like
their neighbours': `Tree_rank_c` is (d) and `Kids_rank` is (e), and what separates the two is that the
generator emits the first and the proof invents the second.

### The method

Two awk programs and one `rg` for the totals. The first splits a script at `/^(lemma|def) /`, keeps
the text up to `  proof:` as the statement, and assigns the class in this order: the declaration is a
law (d); it is in the measure list (e); it is a `def` (c); its statement names a `def` of the script or
`filter` (c); its statement names a generated name (b); otherwise (a). The `def` names, the six law
names and the measure names are the only per-script inputs.

```awk
# classify.awk: -v X='Tree|Tree_leaf|Tree_node|Tree_rank'
#   -v laws='Tree_leaf_mem=d Tree_inj=d ...'  -v meas='Leaf_rank Kids_rank Tree_rank_unique'
#   -v defs='Extra Junk Spine_le4 Tiled Im Level_of Block_level Block_in Block_keep Block_seq Rooted'
# prints: name <TAB> kind <TAB> class
BEGIN {
  n = split(laws, l, " ")
  for (i = 1; i <= n; i++) { p = index(l[i], "="); law[substr(l[i], 1, p - 1)] = substr(l[i], p + 1) }
  nmeas = split(meas, ml, " ")
  gen = "(^|[^A-Za-z0-9_])(Ok|Label|Domain|Kids|Shift|Unshift|Level|Arity|Arity_of|" X ")([^A-Za-z0-9_]|$)"
}
/^(lemma|def) / {
  if (name != "") emit()
  kind = ($0 ~ /^lemma /) ? "lemma" : "def"
  rest = (kind == "lemma") ? substr($0, 7) : substr($0, 5)
  name = rest
  if (match(rest, /[(: =]/)) name = substr(rest, 1, RSTART - 1)
  gsub(/ /, "", name); stmt = ""; body = 0
  next
}
/^  proof:/ { body = 1; next }
{ if (name != "" && !body) stmt = stmt " " $0 }
END { if (name != "") emit() }
function emit() { printf "%s\t%s\t%s\n", name, kind, class() }
function class(   i, nd, d) {
  if (name in law) return law[name]
  for (i = 1; i <= nmeas; i++) if (ml[i] == name) return "e"
  if (kind == "def") return "c"
  nd = split(defs, d, " ")
  for (i = 1; i <= nd; i++) if (word(stmt, d[i])) return "c"
  if (word(stmt, "filter")) return "c"
  if (stmt ~ gen) return "b"
  return "a"
}
function word(text, w,   s, k, p, b, a) {
  s = text; k = length(w)
  while (k > 0 && (p = index(s, w)) > 0) {
    b = (p == 1) ? "" : substr(s, p - 1, 1)
    a = substr(s, p + k, 1)
    if (b !~ /[A-Za-z0-9_]/ && a !~ /[A-Za-z0-9_]/) return 1
    s = substr(s, p + k)
  }
  return 0
}
```

```sh
s=crates/kernel/src
awk -v X='Tree|Tree_leaf|Tree_node|Tree_rank' \
    -v laws='Tree_leaf_mem=d Tree_inj=d Tree_disjoint=d Tree_rank_c=d Tree_cases=d Tree_induction=d' \
    -v meas='Leaf_rank Kids_rank Tree_rank_unique' \
    -v defs='Extra Junk Spine_le4 Tiled Im Level_of Block_level Block_in Block_keep Block_seq Rooted' \
    -f classify.awk $s/data_script.ledger > tree.cls
awk -v X='List|List_nil|List_cons|List_rank' \
    -v laws='List_nil_mem=d List_inj=d List_disjoint=d List_rank_c=d List_cases=d List_induction=d' \
    -v meas='List_nil_rank List_rank_exists List_rank_nonneg List_rank_unique' \
    -v defs='Spine3 Above_keep Unshift_seq' \
    -f classify.awk $s/data_script_unary.ledger > unary.cls
awk -v X='Nat|Nat_zero|Nat_succ|Nat_rank' \
    -v laws='Nat_zero_mem=d Nat_inj=d Nat_disjoint=d Nat_rank_c=d Nat_cases=d Nat_induction=d' \
    -v meas='Nat_zero_rank Nat_rank_exists Nat_rank_nonneg Nat_rank_unique' \
    -v defs='Spine2 Above_keep Unshift_seq' \
    -f classify.awk $s/data_script_nullary.ledger > nullary.cls
```

A **citation** is a whole-token occurrence of another declaration's name in a declaration's statement or
proof: `Name(` for a proof step or an applied `def`, and bare `Name` for a `def` of no parameters. Each
occurrence is one call site, so a lemma cited twice in one proof supplies two. The second program reads
the class file and the script, and counts both directions.

```awk
# cite.awk class.tsv crates/kernel/src/<script>.ledger
BEGIN { FS = "\t" }
FNR == NR { cls[$1] = $3; next }
/^(lemma|def) / {
  if (name != "") { n++; nm[n] = name; tx[n] = text }
  kind = ($0 ~ /^lemma /) ? "lemma" : "def"
  rest = (kind == "lemma") ? substr($0, 7) : substr($0, 5)
  name = rest
  if (match(rest, /[(: =]/)) name = substr(rest, 1, RSTART - 1)
  gsub(/ /, "", name); text = ""
  next
}
{ if (name != "") text = text " " $0 }
END {
  if (name != "") { n++; nm[n] = name; tx[n] = text }
  for (i = 1; i <= n; i++) {
    for (j = 1; j <= n; j++) {
      if (i == j) continue
      c = count(tx[j], nm[i])
      if (c) { indeg[nm[i]] += c; sites[cls[nm[i]]] += c; pair[cls[nm[j]] "->" cls[nm[i]]] += c }
    }
    k = cls[nm[i]]
    decls[k]++; if (indeg[nm[i]] <= 1) once[k]++
  }
  split("a b c d e", o, " ")
  for (i = 1; i <= 5; i++) {
    printf "class %s\t%d\t%d\t%d\n", o[i], decls[o[i]], sites[o[i]] + 0, once[o[i]]
    d += decls[o[i]]; s += sites[o[i]]; w += once[o[i]]
  }
  printf "total\t%d\t%d\t%d\n", d, s, w
  for (k in pair) printf "edge %s\t%d\n", k, pair[k]
}
function count(hay, needle,   s, k, p, c, b, a) {
  c = 0; s = hay; k = length(needle)
  while (k > 0 && (p = index(s, needle)) > 0) {
    b = (p == 1) ? "" : substr(s, p - 1, 1)
    a = substr(s, p + k, 1)
    if (b !~ /[A-Za-z0-9_]/ && a !~ /[A-Za-z0-9_]/) c++
    s = substr(s, p + k)
  }
  return c
}
```

### Citations per class

Declarations, the call sites the whole script makes into them, and how many of them are cited at most
once:

| script | class | declarations | call sites | cited at most once |
|---|---|---|---|---|
| arity 2 | (a) | 36 | 84 | 18 |
| | (b) | 157 | 428 | 83 |
| | (c) | 61 | 964 | 33 |
| | (d) | 6 | 3 | 5 |
| | (e) | 3 | 2 | 3 |
| | **total** | **263** | **1481** | **142** |
| arity 1 | (a) | 16 | 28 | 11 |
| | (b) | 82 | 185 | 49 |
| | (c) | 10 | 156 | 7 |
| | (d) | 6 | 5 | 4 |
| | (e) | 4 | 7 | 1 |
| | **total** | **118** | **381** | **72** |
| arity 0 | (a) | 16 | 28 | 11 |
| | (b) | 77 | 170 | 45 |
| | (c) | 10 | 153 | 7 |
| | (d) | 6 | 5 | 4 |
| | (e) | 4 | 7 | 1 |
| | **total** | **113** | **363** | **68** |

The mass is (c): 964 of the tree's 1481 call sites, 156 of 381 and 153 of 363 in the successor scripts,
in 61, 10 and 10 declarations — `Junk` (292 sites), `Block_keep` (213) and `Im` (159) carry 664 of the
tree's 1481 between them. The library facts are thin and used once: 84 call sites over 36
declarations, half of them cited at most once. §2's "51 of the 263 declarations are cited at most
once" does not reproduce under this rule: whole-token mentions give 142, and a mention inside a `by`
clause 148. The count this measurement stands on is 142.

The class-to-class edges, as call sites from the row's class into the column's:

| into | (a) | (b) | (c) | (d) | (e) |
|---|---|---|---|---|---|
| from (a), arity 2 | 18 | 0 | 3 | 0 | 0 |
| from (b), arity 2 | 47 | 362 | 59 | 1 | 0 |
| from (c), arity 2 | 11 | 46 | 874 | 0 | 0 |
| from (d), arity 2 | 8 | 17 | 28 | 2 | 2 |
| from (e), arity 2 | 0 | 3 | 0 | 0 | 0 |
| from (a), arity 1 | 1 | 0 | 3 | 0 | 0 |
| from (b), arity 1 | 23 | 160 | 8 | 1 | 0 |
| from (c), arity 1 | 3 | 6 | 145 | 0 | 0 |
| from (d), arity 1 | 0 | 17 | 0 | 4 | 7 |
| from (e), arity 1 | 1 | 2 | 0 | 0 | 0 |
| from (a), arity 0 | 1 | 0 | 3 | 0 | 0 |
| from (b), arity 0 | 23 | 149 | 8 | 1 | 0 |
| from (c), arity 0 | 3 | 6 | 142 | 0 | 0 |
| from (d), arity 0 | 0 | 13 | 0 | 4 | 7 |
| from (e), arity 0 | 1 | 2 | 0 | 0 | 0 |

### The measure is separable

**Class (e) is separable from (a)–(c), and the number is 0.** No declaration in (a), (b) or (c) of any
of the three scripts cites one of the 11 declarations of (e): the (e) column is 0 in the six rows from
(a), (b) and (c). The 16 call sites into (e) — 2, 7 and 7 — are all inside the induction law. The
dependency runs the other way: (e) cites (b) or (a) at 3 call sites in each script (`Leaf_rank` into
`Leaf_card_of`, `Kids_rank` into `Ok_finite`; `List_nil_rank` into `Nil_card_of`, `List_rank_exists`
into `Ok_finite_of`, `List_rank_nonneg` into `Card_nonneg`; `Nat_zero_rank` into `Zero_card_of`,
`Nat_rank_exists` into `Ok_finite_of`, `Nat_rank_nonneg` into `Card_nonneg`). A measure lemma consumes
the encoding's facts and supplies the induction alone. `Leaf_rank`, `List_nil_rank` and
`Nat_zero_rank` are cited by nothing at all.

**The induction's step cites the sum.** `Tree_induction` calls `Tree_rank_c` at
`data_script.ledger:8046`, then `Tree_rank_unique` at `:8049` turns it into `m = 1 + m1 + m2`, and
`Card_nonneg` at `:8051` and `:8065` with `ring` at `:8054`, `:8057`, `:8068` and `:8071` gives
`m1 < m` and `m2 < m`. The decrease the induction consumes is the sum and the nonnegativity of each
kid's rank, not a subset of `Domain(t)`: no declaration in the three scripts states
`Domain(Unshift(t, k)) ⊂ Domain(t)`. The successor scripts have the same step — `List_rank_c` at
`data_script_unary.ledger:2979` and `:3023`, `Nat_rank_c` at `data_script_nullary.ledger:2569` and
`:2608`, each discharged by that script's `X_rank_unique` and `ring`.

That is the answer S4 is gated on: (e) can be replaced without touching (a)–(c), and the edit is
`X_induction`'s step — one site in the tree script, two in each successor script — plus
`Node_ok_finite` at `data_script.ledger:4131`, the tree script's only (b) → (d) edge (the successor
scripts' are `Cons_law` into `List_cases` and `Succ_law` into `Nat_cases`). Deleting the 11 measure
declarations and rewriting those 4 leaves 479 of the 494 with their statement and proof unchanged.

### Spot check

Fourteen borderline declarations, read by hand rather than matched by the rule's first hit:

- `Spine_read` (a, arity 2) — `length(xs) = 4 => xs = [nth(xs, 0..3)]`, a `Seq` fact with no generated
  name in its statement, although its proof cites `Spine_le4` (c) and its name spells the vocabulary.
  Class from the statement, which is what the class definition reads.
- `Spine_four` and `Spine_five` (a) — `length([q, lv, g, y]) = 4` and `= 5`, `Seq` facts.
- `Kid_low` and `Kid_high` (a) — `Int` inequalities over `d = 2*b || d = 2*b + 1`; the dyadic kid
  relation is not a name in the statement, so the fact is a library one.
- `Two_is_a_slot` (a) — `2 = 1 || 2 = 2`, arithmetic.
- `Block_apart` (a) — a contradiction from five `Int` hypotheses; it exists only for `Block_seq`'s
  distinctness, and its statement names no `def`.
- `Im_low_one` (a) — `a = q + 1*L`, `L < q + 1` implies `2*L < a + 1`: a bound named for `Im` that
  does not mention it.
- `Rank_append` (a) — `Card(P, m) && Card(Q, n) && P, Q apart => Card(P | Q, m + n)`, which serves
  `Tree_rank_c` and is still a `Card` fact by its statement.
- `Level_tiling` (b) — the tiling property stated pointwise over `Domain` and `Level`, so it is about
  the encoding; the `Tiled` `def` it unfolds is (c).
- `Domain_node` (c) — `Domain(Tree_node(l, x, r)) = {1} | Im(l, 1) | Im(r, 2)`: a generated name read
  through the proof's `Im`, which the (c) rule takes over (b).
- `Node_root_mem` (c) — membership in a union built from `Im`, although the statement is otherwise a
  `Node` fact.
- `Unshift_card` (a) — `Card` commutes with the `-1` image; library-shaped under both successor
  scripts.
- `Node_ok_finite` (b) — an `Ok` fact that cites `Tree_rank_c`, and the tree script's one (b) → (d)
  edge, as `Cons_law` into `List_cases` and `Succ_law` into `Nat_cases` are the other two.

## Measured: the move to the library

S2 executed the class (a) column and left five of its 68 declarations in place, four of them deleted
instead of moved. The scripts hold 229, 103 and 98 declarations;
`rg -c '^(lemma|def) ' crates/kernel/src/data_script*.ledger` prints those three.

| script | (a) measured | moved | deleted | stayed | left |
|---|---|---|---|---|---|
| `data_script.ledger` (arity 2) | 36 | 30 | 4 | 2 | **229** |
| `data_script_unary.ledger` (arity 1) | 16 | 15 | 0 | 1 | **103** |
| `data_script_nullary.ledger` (arity 0) | 16 | 15 | 0 | 1 | **98** |

- The move needs nothing but the statement. No class (a) declaration of any of the three scripts cites
  a (b), (d) or (e) declaration — the edge table's (a) rows are 18 and 3 for the tree script and 1 and
  3 for each successor, and the 3 are class (c) — so the only thing that keeps a library fact in a
  script is the proof's vocabulary.
- `Spine_read`, `Spine_read3` and `Spine_read2` stay: each states a `Seq` read of a literal spine
  whose proof is the script's `Spine_le4`/`Spine3`/`Spine2` lemma set (class (c)), which states the
  read at every length the constructor writes. `Spine_transfer` stays with `Spine_read`.
- `Record_inj`, `Level_lt_of_the_negated_cut`, `Level_lt_of_the_negated_cut_by_hand` and
  `Pow_two_between` are cited by nothing and reach nothing from the six laws, so they are deleted
  rather than moved. `Level_lt_of_the_negated_cut` and its `_by_hand` twin state one proposition.
- The 60 moved declarations are 42 lemmas: 3 stated in all three scripts (`Rank_append`,
  `Card_nonneg`, `Card_zero_empty`), 12 in the two successor scripts, and 27 in the tree script alone.
  `Card_nonneg` and `Card_zero_empty` had a second proof in the tree script; the successor script's
  is the one kept.
- Where they landed, and the per-file count each file reports before and after: `std/set/cardinality`
  58 → 73, `std/seq/mod` 22 → 24, `std/int/order` 32 → 53, `std/int/binary` 25 → 29. The datatypes
  lose what they lost: `std/data/tree` 277 → 243, `list` 139 → 124, `nat` 133 → 118.
- A datatype file `use`s what its block cites, so the tree fixtures gain 27 lines and the successor
  fixtures 15: `std/data/{tree,list,nat}.ledger`, `tests/data/{tree,list,nat}.ledger` and
  `tests/data/generated_{tree,bin,list,nat}.ledger`. Nothing else in them changed and each `data` line
  is still one line.
- No statement moved: the six laws of each shape are the bytes they were, `std/main.ledger` checks
  with 0 refused, `report` prints 0 attributed, and the rule and primitive lists are 65 and 5.

## Measured: the measure on cardinality

S4 is done and the induction no longer reads a sum. The step that ran `X_rank_c` and `X_rank_unique`
into `m = 1 + m1 + m2` is replaced by a per-kid decrease, which is the statement an arity-3 shape can
also make: a kid's own count is the count of an image inside its parent's domain that the root is not
in, so it is strictly below the parent's.

- **The library lemma.** `Card_proper_subset(D, C, n, m, c)` in `std/set/cardinality.ledger`:
  `Card(D, n)`, `Card(C, m)`, `all x in C: x in D`, `c in D`, `!(c in C)` give `m < n`. The count loses
  the witness: the enumeration extended by it is repeat-free and covers one member more, and
  `Distinct_bound` refuses a repeat-free sequence longer than the count. Both sides are lifted to the
  sets-of-singletons sort — `Distinct_singletons` and `Singleton_entries`, in the same file — which is
  where that bound is stated, so the lemma is the `Set Int` count's own reading of the pigeonhole and
  no second notion of size. `Distinct_cons` in `std/seq/mod.ledger` is the other half of the lift: the
  converse of `Distinct_cons_head`/`Distinct_cons_tail`, `Distinct(xs)` and an entry `xs` never reads
  give `Distinct(cons(x, xs))`.
- **The statement, and the letter of S4.** `Domain(Unshift(t, k))` is the kid's own address set — the
  script proves `Unshift(Tree_node(l, x, r), 1) = l` — and it is *not* a subset of `Domain(t)`: the
  parent holds the kid's addresses shifted, at `q + k*lv`. The subset S4 names is the kid's image,
  `Im(kid, k)`, which `Domain(t)` does hold and the root is not in, and `Card(Domain(kid))` is that
  image's count (`Im_count`, `Card_image_shift`). The decrease is stated there, so nothing is weakened
  and the arity-3 shape reads the same three facts per slot.
- **The decrease, per kid.** The tree script states it at each slot: `Im_left_domain` and
  `Im_right_domain` put a kid's image inside the node's domain, and `Kid_rank_left`/`Kid_rank_right`
  read `Card_proper_subset` at that image with the root as the witness. The successor scripts state it
  in one lemma each, `Kid_rank_cons` and `Kid_rank_succ`: the kid's image is the translation `q + 1` of
  its domain (`Card_image_shift`), which is inside the cons's or successor's domain and never `1`.
  `Kid_rank_exists` is the tree's per-kid form of `Ok_finite`, and the successor scripts' `List_rank_exists`
  and `Nat_rank_exists` are theirs.
- **The inductions.** `Tree_induction`, `List_induction` and `Nat_induction` keep their shape —
  `Induction` at the bound `all t: all m: X_rank(t, m) => m < n + 1 => P(t)` — and their step now cites
  `Kid_rank_left`/`Kid_rank_right`, `Kid_rank_cons`, `Kid_rank_succ` instead of `X_rank_c` and
  `X_rank_unique`. The tree's step turned from trichotomy against `No_gap` to `Lt_succ_inv`, and the
  successor scripts' from an exact-rank family to the bounded one, because a strictly smaller kid count
  is under the cut's bound and not at the parent's own rank.
- **Deleted, and what survived.** The 11 declarations of class (e) that only the induction cited:
  `Leaf_rank`, `Kids_rank`, `Tree_rank_unique`; `List_nil_rank`, `List_rank_unique`, `List_rank_nonneg`;
  `Nat_zero_rank`, `Nat_rank_unique`, `Nat_rank_nonneg`. `List_rank_exists` and `Nat_rank_exists`
  survive because the inductions still cite them for a kid's rank, and `X_rank_c` survives because it
  is one of the six statements and its proof cites nothing of (e).
- **Counts.** The scripts hold 241, 101 and 96 declarations (`rg -c '^(lemma|def) '`), against 229, 103
  and 98 before. `std/main.ledger` checks 0 refused, `report` prints 0 attributed, the rule and
  primitive lists are 65 and 5, and the six law statements are unchanged. `std/data/tree` reports 255
  checked, `list` 122 and `nat` 116; the hand files `tests/data/{tree,list,nat}.ledger` are the same
  blocks and moved with them, so the fixture cross-check compares the statements it compared before.
- **What the width guard waits for.** `Shape::of` still refuses a third recursive field:
  `tests/refusals/data_three_recursive_fields.ledger` refuses for the address reason it always did — the
  binary `Kids` holds two addresses and a third has none — so the guard is not deleted here. The
  decrease is now arity-free, which was S4's condition for the *induction*; what an arity-3 acceptance
  still needs is the encoding's own answer to the third address (a `Kids` of three, and the `Unshift`
  slot that names it), and that is the stage after this one. The `Im_left_domain`/`Im_right_domain`
  pair is where a third slot's membership lemma joins.

## Measured: one script body per law name, and the statements are per shape

Milestone 2's premise — that the slot-indexed script would serve arity 0, 1 and 2 — does not hold, and
the measurement is the point of this section.

`expand` splices one script body per law **name** onto the generator's statement
(`crates/kernel/src/data.rs:78-92`), and the six statements are declaration-specific by construction:

| law | `Tree` | `List` | `Nat` |
|---|---|---|---|
| `_inj` | `l = l2 && x = x2 && r = r2` | `l = l2 && x = x2` | `l = l2` |
| `_rank_c` | `(1 + m1) + m2` | `1 + m` | `1 + m` |
| `_cases` | three binders | two | one |
| `_induction` step | `P(l) => P(r) => P(node)` | `P(l) => P(cons)` | `P(l) => P(succ)` |

The rule set has no shape abstraction — no function parameter, no relation parameter over the six
statements — so one body cannot be parametric in binder count, rank-sum arity, or payload presence.
Forcing an arity-1 declaration through the binary variant measures it: **165 checked, 89 refused of
254**, in 15 root causes — 11 name the fielded constructor's three fields (`Node_root`, `Node_left`,
`Node_right`, `Junk_not_node`, `Node_label_cases`, `Unshift_in_power`, `Node_member_length`,
`Node_member_in`, `Root_record`, `Block_case`, `Node_law_out`), 4 read the binary arity row
(`Arity_zero`, `Arity_one`, `Leaf_arity`, `Tag_one`), and the other 74 cascade, the six law bodies
included. Of the script's 241 declarations and 5,248 steps, **70 declarations / 528 steps name a
constructor**; the rest already read the shape through `Kids` and `Arity`.

Consequences, and they change the order of §5:

- **S3's "one script remains" is not reachable as written.** A shape with one recursive field has a
  different `_inj`, `_rank_c`, `_cases` and `_induction`, so the script stays per shape as long as the
  *proof* is text. What is reachable — and was measured green in milestone 1 — is one **encoding** for
  every shape, which is what this stage delivered.
- **The slot map is not a term.** "One lemma family parameterised by the slot" exists only if the
  child is a lemma *parameter* and the node's decomposition a *given*: that is S5, the interface plus a
  generated bridge, not a rename. A half-recast script cannot be emitted either, because the script is
  spliced whole — so there is no intermediate commit that keeps the tree green.
- **The enabling move for S5** is an empty set in a kid slot the declaration does not fill
  (`Shift({u in Seq Int: false}, 5)`), the same device that already makes a payload-free shape spend a
  payload slot: the node's union then has a fixed arity whatever the constructor writes, and the six
  statements can be stated once over `Kids`/`Arity` with the constructor as a parameter.

So the order is S5 (interface and bridge), then S6 (delete the scripts), then the arity-3 acceptance.
S3 is complete as "one encoding"; its proof half is S5's, and the measurement above is why.

## Measured: the bridge, and the five givens that restate their own law

`kernel::data::expand` emits the bridge for a shape whose node constructor has two recursive fields
and a payload — the arity `C1/4` and the rank law take — and nothing for a shape of one kid:

```
def Tree_leaf_graph(t : Set Seq Int) = t = Tree_leaf
def Tree_node_graph(l : Set Seq Int, x : Int, r : Set Seq Int, t : Set Seq Int) = t = Tree_node(l, x, r)
def Rank(t : Set Seq Int, n : Int) = Tree_rank(t, n)
```

The names are the declaration's (`Bin` emits `Bin_tip_graph`, `Bin_fork_graph`, `Rank`), so two
declarations differing only in their constructors emit the three definitions differing only there.
`Tree_induction` is then one citation, `Data_induction(…, Code = Tree, C0 = Tree_leaf_graph(u), u = u,
C1 = Tree_node_graph(l, x, r, w), l = l, x = x, r = r, w = w, P = P(t), t = t, Rank = Rank(s, m),
s = s, m = m)`, and its six givens are the facts the shape proves anyway:

| given | discharged by |
|---|---|
| 1 `all u in Code: C0(u) => P(u)` | the shape's `given 1`, `P(X_leaf)`, through `eq_subst` |
| 2 the node's step, in graph form | the shape's `given 2`, `all_elim` three times and `eq_subst` |
| 3 the closure | `X_cases` at each `u in Code` |
| 4 a rank per code | `Kid_rank_exists` at `Ok(u)` from `comprehend_out` |
| 5 every rank is positive | `Ok_root` puts `1 in Domain(u)`; `Card_nonneg` and `Card_zero_empty` at `0 = m` |
| 6 each kid's rank is below the node's | `Kid_rank_left` and `Kid_rank_right` at the node's own rank |

Counts: `data_script.ledger` loses `Tree_induction` (240 declarations, 101 and 96 for the successor
scripts), `std/data/tree.ledger` checks 258, `std/main.ledger` 1544 with 1325 proved, and the term
emits as `data.principle.Data_induction …` with the four lambda arguments the interface declares.

The other five laws are not citable: the given each takes *is* the shape's own statement, or the
conclusion is weaker than the one the shape states:

| law | given that restates it | what it needs |
|---|---|---|
| `Data_mem` | 1 is its own conclusion | nothing to discharge; it derives nothing |
| `Data_cases` | 2 is the closure, `X_cases`' own statement in forall form | the split that proves `X_cases`, which is the law |
| `Data_inj` | 7 is `X_inj` in forall form | the field readbacks `Unshift_left_eq`/`_right_eq`, i.e. a re-proof of `X_inj` |
| `Data_disjoint` | 1 is the forall form of `X_disjoint`, derivable from `X_leaf_apart`/`X_node_apart` | its conclusion is quantified over `Code`, and `X_disjoint` has no membership premises: `l`, `x`, `r` are terms, so the citation proves less |
| `Data_rank_c` | 6 is `X_rank_c` in forall form | the `Im_count`/`Root_card`/`Rank_append` count, i.e. a re-proof |

So five of the six law bodies stay the script's, and only `Data_induction` is the interface's. At arity
one the interface cannot be instantiated at all: `C1/4`'s fourth hole is a code the constructor does
not write, and `Data_rank_c` concludes `(1 + m1) + m2` where `List_rank_c` states `1 + m` — `m2` would
have to be `0`, and `Data_induction`'s given 5 is `Rank(u, m) => 0 < m`. The empty kid slot above is
what closes that, and it changes the statements.

The interface's `use` line is the file's, not the expansion's: `certify` builds the import graph from
the `use` lines of the file *as parsed*, so a `use` an expansion emitted would import nothing, and a
fresh `data` file states `use crate::data::principle::Data_induction;` for itself.
