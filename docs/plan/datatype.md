# Datatypes as code sets: one elaboration, no new rule

This plan is built. `tests/data/tree.ledger` is the encoding written by hand — 242 checked
declarations, all certified by Lean — and `Decl::Data`, the kernel expansion, the three refusals, the
emit and `std/data` are the mechanism below. Every section headed `Measured:` is a defect the plan
carried and the build corrected; the last one records what shipped.

`docs/plan/structural.md` gives a file a carrier and imported laws, so a group's first-order
consequences are statable. It does not give it a datatype: a `symbol` is trusted and never unfolded,
so `cons` carries no injectivity, no disjointness and no induction, and a file that assumes them in
`axiom`s is unchecked — a `nil = cons(a, xs)` among them proves everything. Four things are missing:
the axioms are unchecked, there is no recursor, nothing checks positivity, and there is no
polymorphism.

Each repair offered so far crosses the line this tool draws. A kernel datatype costs one rule per
datatype — `Seq` costs twenty, `seq_induction` through `cond_neg` — and a positivity check beside
them. A declared parametric datatype costs a sort-of-sorts, since the sort language would need an
environment of formers and every rule would become parametric in the signature.

The mechanism below gets all four and adds no rule, no sort variant, no axiom, and no row in
`ast::sort::ROWS`. A datatype is a **set of codes** — a comprehension over `power_set(Seq Int *
(Int * Seq A))`, a set the ambient axioms already construct — with its constructors as total `def`s
and its laws as generated lemmas. `Seq` needs a rule because it is a least fixed point; a code set
needs none because it is a definition.

The consequence worth the blast radius is that **induction is proved, not declared**.
`Tree_induction` is a lemma generated from the declaration and replayed by the kernel through
`std/int/induction.ledger`'s `Induction` over a rank the same declaration defines. A negative or
non-well-founded declaration has no rank that decreases, so its induction lemma does not check:
positivity becomes a proof obligation rather than a guard, and a `data` declaration adds nothing to
the trusted base.

The generator is **untrusted**. A wrong proof is a refusal, not a false acceptance, exactly as a
wrong Lean term is (`docs/plan/lcf.md`). A wrong statement is the hazard, and the constructor laws
carry it: injectivity, disjointness, rank decomposition and no-junk are each generated, and a weak
induction principle cannot prove no-junk.

## Decisions

- `data Tree(A) = leaf | node(Tree(A), A, Tree(A))` declares a **set former**, not a sort: `Tree` is
  a `def` with a set parameter, `Tree(Z)` is a term of sort `Set (Seq Int * (Int * Seq Z))`, and
  `all t in Tree(Z)` is the set-bounded quantifier the language already has. No `SortName` variant,
  no `Sort` variant, no arm in `well_sorted`, and no change to `Sorts`.
- One payload sort per datatype, carried as `Seq A`: a payload-free constructor writes `nil`, a
  constructor with three fields of `A` writes a three-element sequence. Mixed-sort payloads need a
  sum sort, which `docs/plan/product-sort.md` puts out of scope; that is the one shape this
  declaration refuses.
- The code set's finiteness is a conjunct of well-formedness, in `Card`'s shape: a `some` over a
  sequence that enumerates the domain. That conjunct is what makes the rank total and `Induction`
  applicable, and it introduces no `card` term, keeping `docs/plan/expressiveness.md`'s decision.
- The rank is a **relation** in `Card`'s and `Count`'s style, not a term. `Tree_rank(A, t, n)` is the
  finiteness witness's count, and the generated induction reads it through `some` elimination, as
  `std/set/cardinality.ledger` reads `Card`.
- `Decl::Data` joins the wire format, so the printer round-trips it and `tests/parse/roundtrip.rs`
  covers it. The replay never sees it: `kernel::data::expand` turns one `Decl::Data` into the
  `Vec<Decl>` of §2 and `schedule::build` splices that block in before ordering, so `check` and
  `certify` read defs and lemmas only.
- The expansion refuses a generated name the file already spells, by the invented-name rule a `def`
  and a citation already obey (`base?index`), and refuses a declaration whose recursion does not
  decrease — by the generated block failing to check, not by a guard: the block is instantiated at the
  set the field writes, the script is written for the declaration's own parameter, and the kernel
  refuses the first step that reads a payload at the other one (`Measured: the decrease`).
- `certify` emits the expansion as it stands, so Lean's kernel checks the same statements the replay
  checks and the two backends agree by construction. A `from: lean:Tree` clause writes the Lean
  `inductive` beside it, so a file may cite the type's own lemmas, and an encoding that disagrees
  with the named type is refused by Lean at the gate.

## 1. The encoding

For `data Tree(A) = leaf | node(Tree(A), A, Tree(A))`, with `S` abbreviating `Seq Int * (Int * Seq A)`
and every binder written over the set constant of its sort:

```
def Prefix(q, k) = of_fn(k, λi. nth(q, i))
def Domain(t) = {q in Seq Int: some l in pair_set(Z, Seq A): pair(q, l) in t}
def Kids(t, q) = {q' in Seq Int: q' in Domain(t) && length(q') = length(q) + 1
                                && Prefix(q', length(q)) = q}
def Shift(t, j) = {u in pair_set(Seq Int, pair_set(Z, Seq A)):
                     some q in Domain(t): some l in pair_set(Z, Seq A):
                       u = pair(cons(j, q), l) && pair(q, l) in t}
def Arity(g) = cond(g = 0, 0, 2)
def Ok(A, t) =
  (some g in Z: some s in Seq A: pair(nil, pair(g, s)) in t && g = 0) &&
  all q in Domain(t): all k in Z: 0 < k && k <= length(q) => Prefix(q, k) in Domain(t) &&
  all q in Domain(t): some g in Z: some s in Seq A:
    pair(q, pair(g, s)) in t && Card(Seq (Seq Int), Kids(t, q), Arity(g)) &&
  some n in Z: some xs in Seq (Seq Int): Card_of(Domain(t), xs, n)
def Tree(A) = {t in power_set(pair_set(Seq Int, pair_set(Z, Seq A))): Ok(A, t)}
def Tree_leaf(A) = {u in pair_set(Seq Int, pair_set(Z, Seq A)): u = pair(nil, pair(0, nil))}
def Tree_node(A, l, x, r) = {u in pair_set(Seq Int, pair_set(Z, Seq A)):
                              u = pair(nil, pair(1, cons(x, nil))) || u in Shift(l, 0)
                              || u in Shift(r, 1)}
def Tree_rank(A, t, n) = some xs in Seq (Seq Int): Card_of(Domain(t), xs, n)
```

Every term named is landed: `of_fn` with `of_fn_length`/`of_fn_nth`, `nth` and `cons` at `Seq Int`,
`pair`/`pair_set` with `pair_in`/`pair_out`, `cond` with `cond_pos`/`cond_neg`, comprehension with
`comprehend_in`/`comprehend_out`, `power_set`, and `Card`/`Card_of` from
`std/set/cardinality.ledger`. A label is unique per address for free, because `t` is a set and
`pair(q, l) = pair(q, l')` gives `l = l'` by `pair_out`; the encoding is therefore canonical, and `=`
on two trees is `=` on their values. This sketch fixes the shapes; D1 fixes the exact text, because
the hand-written file is the falsification test.

## 2. The expansion

For `data X(A₁…Aₙ) = c₁(…) | … | cₘ(…)` the expansion emits one block, in this order:

| generated | what it is |
| --- | --- |
| `def Prefix`, `def X_domain`, `def X_kids`, `def X_shift`, `def X_arity` | the encoding's internals, `X_`-prefixed so no datatype's names collide |
| `def X_ok`, `def X_rank` | well-formedness and the rank relation |
| `def X(A…)` | the code set, a comprehension over `power_set` at the label sort |
| `def X_c₁` … `def X_cₘ` | each constructor, total: on arbitrary arguments it returns a code set, well-formed or not |
| `lemma X_c₁_mem` (`Tree_leaf_mem` at `data Tree(A)`) | `X_c₁ in X(A…)`: the nullary constructor's membership, proved at the code set's conjuncts; a fielded constructor's membership is one of the proof script's 257 auxiliaries, not a generated citation |
| `lemma X_inj` | per constructor, `X_c(a…) = X_c(b…) => a… = b…` on the payloads |
| `lemma X_disjoint` | `!(X_cᵢ(…) = X_cⱼ(…))` for `i ≠ j` |
| `lemma X_rank_c` | `X_rank(X_c(…), n)` from the recursive arguments' ranks and the sum |
| `lemma X_cases` | `t in X(A…) => t = X_c₁(…) \|\| … \|\| t = X_cₘ(…)` — no junk |
| `lemma X_induction(P/1)` | the principle, proved |

`Decl::Data` carries the name, the set parameters, and the constructors with their fields — `Recur`
for a recursive argument and `Payload(i)` for parameter `i` — plus an optional `from`. `Display`
writes the surface line back.

`Shape` states every row; the proofs are one script, `crates/kernel/src/data_script.ledger`. A
row's proof is not a citation: `X_c₁_mem` alone reads the code set's nine conjuncts at a constructed
set, which is the 257 auxiliary declarations `tests/data/tree.ledger` writes between the encoding
and the six laws. The script is that text, renamed to the declaration's own names, so the expansion
of `Tree` is 242 declarations and not 19 (`Measured: the splice and the proofs`).

## 3. The induction lemma

```
lemma Tree_induction(A, P/1):
  given 1: P(Tree_leaf(A))
  given 2: all l in Tree(A): all x in A: all r in Tree(A):
             P(l) => P(r) => P(Tree_node(A, l, x, r))
  prove: all t in Tree(A): P(t)
```

The generated proof is `Induction` at `Q(n) = all t in Tree(A): Tree_rank(A, t, n) => P(t)`, its base
discharged because no code set has rank zero but the leaf, and its step by `X_rank_c` and the
children's memberships. Nothing in that shape is new to the kernel: `Induction` takes a predicate
parameter, and a citation supplies one — `std/int/induction.ledger` is the precedent.

## 4. certify

The expansion is emitted as it stands — the code set, the constructors, and every generated lemma —
so Lean's kernel checks the same statements the replay does, through the `Set`/`×`/`List` emissions
the emitter already writes. A `from: lean:Tree` clause writes the `inductive Tree (α : Type)` the
file names, and `X_inj`, `X_disjoint` and `X_cases` are then checkable against Lean's own
constructors, so an encoding that disagrees with the named type is refused at the gate.

## Stages

| id | item | expected files | cluster |
| --- | --- | --- | --- |
| D1 | the encoding written by hand for one datatype | `tests/data/tree.ledger` new, `crates/cli/tests/data.rs` new | falsification |
| D2 | `Decl::Data`, the surface production, the printer, the ordering | `crates/ast/src/decl.rs`, `crates/parse/src/{decl,lexeme}.rs`, `crates/parse/tests/roundtrip.rs`, `crates/kernel/src/schedule.rs`, `crates/cli/src/{output,renumber}.rs` | surface |
| D3 | the expansion: the code set, the constructors, the generated lemmas | `crates/kernel/src/data.rs` new, `crates/kernel/src/lib.rs`, `crates/kernel/src/schedule.rs` | kernel |
| D4 | refusals: two payload sorts, a recursion that does not decrease, a generated name the file spells | `crates/kernel/src/data.rs`, `tests/refusals/data_*.ledger` new, `crates/cli/tests/refusals.rs` | kernel |
| D5 | the emit: the expansion, plus the `from:` `inductive` | `crates/certify/src/emit/structure.rs`, `crates/certify/src/translate.rs`, `crates/certify/tests/data.rs` new | certify |
| D6 | the library: `Tree` as the worked datatype | `std/data/{mod,tree}.ledger` new, `std/main.ledger`, `crates/cli/tests/tree.rs` | library |
| D7 | the design records the declaration, the encoding, the generated laws and the audit line | `docs/shape.md` §2.1, §2.2, §2.4, §4, §5, §6, §8 | docs |

D1 is first and alone. It is the falsification test: if the generated shapes cannot be written by
hand for one datatype over `Z` with the sixty rules, the mechanism is wrong and D2–D7 are not built. D2 and D3 are serial on `schedule.rs`; D4 follows D3; D5 is disjoint from D3 after D2 and runs
beside D4; D6 needs D3 and D5; D7 is last.

## Acceptance

- D1: `tests/data/tree.ledger` checks and certifies by hand — the code set, `Tree_leaf`, `Tree_node`
  and every generated shape for `Tree(Z)`, with no `axiom` and no rule beyond the sixty.
- D2: the declaration parses, prints identically and round-trips; a file that spells `Ok` is
  refused, and so is a source line above the declaration that names a generated name
  (`Measured: the forward use`).
- D3: the same file with the declaration and no hand-written definitions checks, and each generated
  lemma states what D1's hand-written lemma states — the expansion and the hand proof differ only in
  how they are written.
- D3: `--audit` on the tree file names the rules the generated lemmas read and prints no `unbacked`
  line; `opaque` plus one `axiom` prints one, so the two are distinguishable in the output.
- D4: each refusal prints its message and names the declaration; `data X(A, B) = c(A, B)` is refused
  for two payload sorts, and so is a declaration whose recursion does not decrease — by the block the
  field's argument instantiates, which the script's proofs at the declaration's own parameter do not
  discharge (`Measured: the decrease`).
- D5: `certify` of the tree file passes under the pin, and a `from: lean:` file cites `Tree.rec` and
  certifies.
- D6: `std/data/tree.ledger` is reached from `std/main.ledger`; `check` green.
- Gates: `cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D warnings`,
  `cargo nextest run --test-threads 50`, `ax comments .`, `ax gate`, and `certify: run` — the change
  touches `std/` and the emitter, and `std/data/*.lean` must be built before
  `the_release_gate_certifies_std_main`.

## Out of scope

- Retiring `Seq` and its twenty rules. The encoding subsumes them in principle; the migration would
  re-prove twenty rules' worth of laws in `std/`, and nothing asks for it.
- A sum sort `A + B`, and with it mixed-sort payloads (`docs/plan/product-sort.md`).
- Mutual recursion: two declarations that cite each other, which would need the ordering to admit a
  cycle.
- Infinitary and coinductive types: a datatype with no rank into `Z>=0` has no induction, and
  `Induction` is the one principle the encoding rests on.
- A recursor term — a function space with lambdas. Computation stays a relation plus the two proved
  facts, as `docs/plan/expressiveness.md` §3 has it.
- `∀ α` over sorts, `funext`, typeclasses, and a declared parametric sort former. A declared set
  former needs none of them.

## Risks

- **Canonicity.** `=` on two code sets must be the datatype's equality. Addresses make it canonical
  and `X_inj` is the lemma that says so; if `X_inj` does not check, the encoding is wrong and D1 finds
  it before any Rust exists.
- **A generated statement that is too weak.** The generator is untrusted for proofs and authoritative
  for statements, so a weak `X_induction` would be accepted. `X_cases` and `X_inj` are the guards: a
  principle too weak to prove no-junk cannot be the one that is emitted.
- **The finiteness conjunct is expensive.** Every induction instance re-derives the rank through
  `Card_of`, whose four conjuncts `std/set/cardinality.ledger` already carries. The price is
  wall-clock in the gate, not trust; the time a `Tree` lemma takes is a measurement D1 reports.
- **The emitter's `Seq`/`×`/`Set` translation** carries the label sort `Seq Int * (Int * Seq A)`; an
  arm that drops a sort makes Lean refuse the file rather than `check`, which is the direction the
  gate already tolerates.
- **Expansion order.** A generated def names another generated def, so `expand` emits `Prefix`,
  `X_domain`, `X_kids`, `X_shift`, `X_arity`, `X_ok`, `X(A…)` before the constructors and the lemmas,
  and `schedule::build` must take the expansion as one block rather than interleaving it with the
  file's own declarations.

## Measured: D1 fails

D1 was run before D2–D7, and it failed. The ten `def`s of §1 are statable — `Prefix`, `Domain`,
`Kids`, `Shift`, `Arity`, `Ok`, `Tree`, `Tree_leaf`, `Tree_node`, `Tree_rank` check over `Z`, with
two surface corrections: `k <= length(q)` is written `0 < k && k < length(q) + 1`, and at `A = Z`
the payload reads `Seq Int`. The generated families are not: `X_c_in`, `X_inj`, `X_disjoint`,
`X_rank_c`, `X_cases` and `X_induction` all read `Domain`, `Kids` and `Shift`, and every one of those
reads needs a pair's components back out of `pair(address, label)`. No rule gives them. The missing
law is

```
lemma Pair_fst(a : Int, b : Int, c : Int, d : Int):
  given 1: pair(a, b) = pair(c, d)
  prove: a = c
```

`pair_in` needs both components before the pair exists, and `pair_out` turns a *membership* into
`some a in A: some b in B: t = pair(a, b)` — a witness no step identifies with the components in
hand. `eq_subst` cannot help: a statement naming `pair(q, l)` on one side of an equality reduces the
other occurrence before there is an occurrence to rewrite. Fourteen rules were cited against the
step; every one refuses. `cons` has the same gap while a label is read by inverting a constructor
step, and no such inversion is needed: the next section reads the label by a `nth` condition instead.
The plan's decision "no projection terms" and its claim that "`pair(q, l) = pair(q, l')`
gives `l = l'` by `pair_out`" are what D1 measured false.

Three further defects, found by the same run:

- `Ok`'s first conjunct ends `&& g = 0`, which forces every well-formed tree's root to the nullary
  constructor, so `Tree_node(l, x, r) in Tree` is false and `X_c_in` contradicts `X_ok`.
- `Tree_rank` as §1 defines it is not cumulative: a node's children have ranks `m₁, m₂` with
  `1 + m₁ + m₂ = n + 1`, so the induction's `Q(n)` cannot reach `P(l)` at `m₁`. The rank must be a
  sum over the subtree, not a count of the code set alone.
- A file at `tests/data/tree.ledger` resolves no `use` lines, so it cannot cite `Card`, `Card_of` or
  `Induction`; the fixture needs a crate root and a `mod` tree, as `crates/cli/tests/generic.rs`
  already installs one.

## Measured: the relational label

`tests/data/tree.ledger` is the encoding that inverts no constructor equality: 92 declarations,
`check`ed and certified under the pin, installed by `crates/cli/tests/data.rs` as `std/tree.ledger`
beside a copy of `std` with a `mod tree;` line in the root. A record is four `Int`s
`[address, level, tag, payload]` and a label is the membership `[q, lv, g, y] in t`, read by
`Label(t, q, lv, g, y)`. Each field is a `nth` equation at a literal index, so `comprehend_out` on a
spine already in hand yields the field as an equation: `Leaf_read` reads a leaf's four fields and no
projection rule is cited.

Four defects the sketch carried, and one re-encoding:

- The label is `[address, level, tag, payload]`, four `Int`s, so a record is one `Seq Int` and no sum
  sort is needed; the payload at `A = Z` is an `Int`. This replaces §1's `pair(address, label)`.
- `Ok`'s root conjunct no longer ends `&& g = 0`; a leaf's payload is zeroed by
  `Label(...) && g = 0 => y = 0`, so a node's root is well formed.
- The rank counts the whole address set, so a node's rank is `1 + m₁ + m₂`.
- The fixture has a crate root: `crates/cli/tests/data.rs` copies `std`, installs the file, and
  appends the `mod` line, so `Card`, `Card_of` and the `use` lines resolve.
- The level is carried, not derived from the address — the one defect the two measurements above did
  not reach. `Shift(t, k)` moves a label to `q + k*lv` and doubles its level, so `2*(q + lv)` is the
  shift of `2*q` at level `2*lv` and a node's two slots are `k = 1` and `k = 2`. Without a level
  field a shift re-roots a subtree one level deep: a node at `2*a` has children at `4*a` and
  `4*a + 1`, its parent's sibling at `2*a + 1` has them at `4*a + 2` and `4*a + 3`, and
  `Tree_node(l, x, r)` gives a node one kid where it declares two.

Proved there: a record's four fields read back, both halves of each constructor, the arity relation's
two rows, every `Ok` conjunct of the leaf, `Tree_leaf in Tree`, the leaf's rank, `Leaf_node_apart`,
and `Node_kids_in` — a child's kid is a kid of the node a level down. Measured in a scratch copy of
the fixture: the left child of `Tree_node(Tree_leaf, 0, Tree_leaf)` is at address 2 and a kid of the
root, address 4 is no kid, a leaf code with payload 5 is no label, and a shifted label's address
reads back off `Shift`'s own comprehension.

What still blocks the generated families:

- `X_cases` needs the address set characterized by `set_ext`: every label of a node is its root or a
  shifted label of a child. Every rule is landed; the proof is unbuilt.
- `X_rank_c` needs `Card` over a node's three disjoint address blocks. `Card_append_at` is landed and
  generic in the element sort, so an address block of `Set Int` instantiates it; `Rank_append` is the
  fixture's instance, and the decomposition itself is unbuilt.
- `X_induction` rests on both: `Induction` at `Q(n) = all t in Tree: Tree_rank(t, n) => P(t)` needs
  `X_cases` to reach a node's children and `X_rank_c` to shrink the rank.
- `X_inj` is untouched, and `Leaf_node_apart` is the one `X_disjoint` instance proved.

## Measured: the spine rule

`X_inj` needs no datatype: two `cons` spines are equal exactly when their heads and their tails are,
which is one rule, `cons_inj`, reading `cons(a, xs) = cons(b, ys)` as `a = b && xs = ys`. It is
kernel rule 29 — [`docs/shape.md`](../shape.md) §2.4 — and `certify` emits it as
`Eq.mp (List.cons.injEq _ _ _ _)`, Lean's own constructor law, so the replay and Lean check one
statement. The fixture's `Record_inj` is `X_inj` at the label sort: `[q, lv, g, y] = [q', lv', g', y']`
gives `q = q' && (lv = lv' && (g = g' && y = y'))`, four layers of the rule.

The other half of the spine law is not `cons_inj`'s, and it is written: `Spine_le4`,
`Spine_le4_nil`, `Spine_le4_step`, `Spine_le4_all` and `Spine_read` in the fixture.

- `length(xs) = 4 => xs = [nth(xs, 0), nth(xs, 1), nth(xs, 2), nth(xs, 3)]` needs
  `nth(xs, i) = a` from `xs = cons(a, ys)`. The reducer keeps `nth` at a variable sequence, and
  `eq_subst` reads `nth(xs, 0) = a` off the proved `nth(cons(a, ys), 0) = a`; a symbolic index is
  still stuck, since `nth(cons(a, ys), i)` reduces nothing. A sequence therefore reads back through
  `nth` only where it is already a spine or at a literal index, so the law is four literal reads at
  four lengths and not one read at a variable index.
- `seq_induction` states it only over a predicate carrying all five lengths: the step at length `k`
  reads `cons`'s tail at `k - 1`, and `P(xs) = (length(xs) = 4 => …)` states nothing at `k - 1 = 3`.
  `Spine_le4` is the five-length conjunction, and its step is one implication per length: the
  length-zero case carries the tail to `nil`, and the four others rewrite the tail by the conjunct
  one length down.
- The step's arithmetic is at the length, so it reads the length through a parameter: `arith` reads
  the terms it is given, and `length(xs)` is a call whose argument is a sequence, so `1 + length(xs)
  = 1` is not a constraint it decides. `Spine_le4_step` takes `d = length(xs)` and moves every
  premise across with `eq_subst`, the shape `Rank_append` reads its count at.
- A five-length conjunction writes the empty sequence as `repeat(0, 0)`: at the base case a bare
  `nil` beside a `nil` leaves the element sort unsolved, and `repeat`'s entry writes the `Seq Int`.

## Measured: the level's tiling

The four laws left — `Tree_cases`, `Tree_inj`, `Tree_node(l, x, r) in Tree` and `Tree_rank_c` — now
stop at one lemma, and it is the same lemma for all four: the level is the depth's power of two,
`all q in Domain(t): all lv in Z: Level(t, q, lv) => some d in Nonneg: lv = Pow(2, d)`, so the
intervals `[2^d, 2^{d+1})` tile the addresses and one address is in one block at one level.

The fixture lands the level canonicity this rests on, so the gap is exactly the tiling and no longer
the conjuncts: `Ok_root`, `Ok_closure`, `Ok_level_range` and `Ok_levels` name `Ok`'s first, second,
fourth and sixth conjunct; `Domain_pos` reads the range conjunct to `0 < q`; `Level_root` reads the
root's level as one; `Level_unique` reads two levels at one address as one value; and `Level_address`
and `Level_above` are the two cases that make the last of them. The tiling is what they do not give:
conjunct 6 hands one step of the parent chain and conjunct 2 hands the parent, but the chain's length
is not a term, so no step of the kernel composes them.

- `Tree_node(l, x, r) in Tree` stops at the sixth conjunct's cross-block case. A label of
  `Shift(l, 1)` at level `2*lv` and a label of `Shift(r, 2)` at level `2*lv2` with the same kid
  relation (`q = 2*p || q = 2*p + 1`) make the node's conjunct read `lv2 = 2*lv`; the child ranges
  (`lv <= q < 2*lv`) give `lv < lv2 < 2*lv`, which is no contradiction until two levels strictly
  between one power of two are impossible. The third conjunct, one label per address and level, stops
  at the same tiling: two blocks can only collide at two levels.
- `Tree_cases`' leaf case stops at the address set. The root's tag is zero, so
  `Card(Seq Int, Kids(t, 1), 0)` reads `Kids(t, 1)` empty, and a label at any other address reaches
  address 1 only by iterating the parent closure.
- `Tree_cases`' node case and `Tree_inj` also stop at the two halves: `l` and `r` are not fields, so
  a proof needs `Unshift(t, k)` and `Ok(Unshift(t, k))`, which re-proves the nine conjuncts.
- `Tree_rank_c` stops at a counted image. A block of a node's address set is the image of a child's
  address set under `p ↦ p + c`, not a union, and `Card_append_at` sums disjoint unions while
  `Card_bijection` is stated at `Set (Set Int)`. The image's count — `Card(Seq Int, {x in Z: some p in
  D: x = p + c}, m)` from `Card(Seq Int, D, m)`, read at `of_fn(length(xs), i, nth(xs, i) + c)` — is
  a lemma no landed law carries. The root's own block is the singleton `{1}`, which `Card_of` reads.
- `Tree_induction` stops at both laws it needs: `Induction` at `Q(n) = all t in Tree: Tree_rank(t, n)
  => P(t)` names a node's children only through `Tree_cases` and shrinks the rank only through
  `Tree_rank_c`.

## Measured: the two lemmas the five laws named

`std/int/binary.ledger` proves the increase: `Pow_two_lt_step` (`Pow(2, k) < Pow(2, k + 1)` at a
non-negative `k`), `Pow_two_below_zero`/`_step`/`_all` (its `Induction`, `P(n) = all j in Nonneg:
j < n => Pow(2, j) < Pow(2, n)`), `Pow_two_lt_at` (the forward law), `Pow_two_lt_inv` (the same read
backwards, `Pow(2, j) < Pow(2, k) => j < k`) and `Pow_two_inj` (`Pow(2, j) = Pow(2, k) => j = k`).
`std/int/order.ledger` gains the three order laws those read: `Lt_lt`, `Lt_irrefl` and `Lt_asym` — a
chain of two strict inequalities at both ends of one term needs the polynomial solver, and the
solver reads three variables where the interval solver reads one.

The fixture gains the shift's inverse. `Unshift(t, k)` is the pre-image `Shift` does not have as a
term: a four-field record at `(q, lv)` whose shifted image `(q + k*lv, 2*lv)` is a label of `t`, and
whose own level puts its address in its block (`lv <= q < 2*lv`). The range conjunct is what makes
the two blocks separate: at `k = 1` a label of `Shift(l, 1)` unshifts to its own address, and a label
of `Shift(r, 2)` at the same level unshifts to `q + lv`, outside the block. `Unshift_in` and
`Unshift_out` read a block both ways without inverting a constructor equality, and `Unshift_range`
carries the range out. `Level_between` closes `Tree_node(l, x, r) in Tree`'s sixth conjunct: a level
strictly between a level and its double is impossible, since both are powers of two and `No_gap`
refuses an exponent strictly between `d` and `d + 1`.

What the five laws still stop at:

- `Tree_cases`' leaf case needs `Domain(t) = {1}`: `Induction` at `d` along the parent chain, whose
  length is stateable only as the address bound `< n + 1` the tiling's own induction reads.
- `Tree_cases`' node case, and `Tree_inj`, need `Ok(Unshift(t, k))`: the nine conjuncts of the
  unshifted set. Its parent closure is the shift's arithmetic (`q < 2*p` moves to
  `q + lv < 2*(p + lv)`), its fourth conjunct is `Unshift_range`, and its ninth is the field-by-field
  read `Unshift_out` already gives; the counted conjunct is `Tree_rank_c`'s.
- `Tree_node(l, x, r) in Tree` needs the node's own nine conjuncts; the sixth is closed by
  `Level_between`, and the counted one is the block decomposition below.
- `Tree_rank_c` needs the level-indexed sum: a child's block at level `2*lv` is the image
  `p ↦ p + k*lv` of the child's address set at level `lv`, `Card_image` counts one level of it and
  `Card_append_at` sums two, so the block's count is an `Induction` at `d` joining them.
- `Tree_induction` needs the first and the fourth.

## Measured: the level-indexed sum

`Tree_rank_c`'s block count lands, and it is not the `Induction` at `d` the section above predicted:
an enumeration carries its own levels, so no partial sum is ever needed.

- `Level_seq(t, xs)` reads one level per enumerated address into a sequence of the enumeration's own
  length, by `seq_induction` on the enumeration. Its step appends the head's level, which `Domain`'s
  comprehension hands as a `some`, so the choice is a constructor step and not a principle.
- `Shift_count(t, c, m, xs, ls)` counts the shifted block, `Im(t, c) = {x in Z: some q in Z: some lv
  in Z: Level(t, q, lv) && x = q + c*lv}`, at the child's own count `m`, by enumerating it as
  `of_fn(m, h, nth(xs, h) + c*nth(ls, h))`. Membership is `Card_in` and `of_fn_nth`; covering is
  `Card_covers` plus `Level_unique`, which reads the entry's level as the witness's; distinctness is
  `Block_apart`.
- `Block_apart` is the one dyadic fact: `q < 2*lv`, `2*lv < lv2 + 1`, `lv2 < q2 + 1` and
  `q + c*lv = q2 + c*lv2` are no four facts, because the two images are the intervals
  `[(1+c)*lv, (2+c)*lv)` and `[(1+c)*lv2, (2+c)*lv2)` and only the second half of the first meets
  the first half of the second. The kernel's oracles read the rationals, where `a < b` and `b < a +
  1` are one interval with room in it, so the integer step is `Lt_succ_inv` (`a < b + 1` gives
  `a < b || a = b`) and `No_gap`.

Five kernel readings the block cost, each measured rather than assumed:

- `ring` and `arith` refuse a formula naming a `Seq`, so no oracle reads `nth(xs, h) < nth(ls, h)`.
  The arithmetic is at integer variables and the facts move across `eq_subst`; `Lt_one` and
  `Eq_lt_one` are the two shapes that kept a `nth` in the statement.
- `arith` decides a constraint on one integer: `0 < k` and `k < m` do not give `0 < m`, which is
  `Lt_lt`'s chain or `ring`'s.
- `nlinarith` reads a premise only as `t = 0`, `0 < t`, `t < 0` or `!(t = 0)`, so an equality reaches
  it through `ring`'s difference. It also multiplies non-negative premises and does not divide: the
  sign of `c * (lv2 - lv)` is `0 < c` and `0 < lv2 - lv` at once, and the equality is rewritten after.
- `i` is a literal suffix (`0/1 i`), so `some i in Range(m): …` does not parse; the index is `k`.
- A cited lemma's `some` binder is not alpha-equivalent to the step's: `Card_covers` concludes
  `some k in Range(n)` and the step must write `k`, not the name the caller wants.

What `Tree_rank_c` still needs, in the order it needs them:

1. `Domain_node(l, x, r)`: `Domain(Tree_node(l, x, r)) = ({u in Z: u = 1} | Im(l, 1)) | Im(r, 2)`.
   The converse half is `Node_left`/`Node_right` and `Node_root` read through `Domain_in`; the
   forward half reads a label of the node through the code set's comprehension, and both shifted
   cases need only the record's `nth` fields. The `some` chain the comprehension hands is four deep
   and the level a shifted label carries must be rebuilt as `Level(l, q, lv2)` from
   `Label(l, q, lv2, g2, y2)`, which is three `some_intro`s per case.
2. The three disjointness instances. `{1}` against either block is `Domain_pos` and
   `Pow(2, d) >= 1`: a shifted address is at least two. `Im(l, 1)` against `Im(r, 2)` is
   `Block_apart`'s two-coefficient form, which the lemma above does not state: the intervals are
   `[2*lv, 3*lv)` and `[3*lv2, 4*lv2)`, so the premise is `3*lv < 3*lv2 + 1` at `2*lv < lv2 + 1`,
   and the one-coefficient statement is not it.
3. Two `Rank_append`s: `Card(Seq Int, {1}, 1)`, then `{1} | Im(l, 1)`, then the three together.

`Tree_cases`, `Tree_inj`, `Tree_node(l, x, r) in Tree` and `Tree_induction` are unchanged by this:
their stops are the ones the previous section measured, and `Tree_rank_c` is still the counted
conjunct of the second and the shrink of the fourth.

## Measured: the level function

The encoding now proves eight of the nine conjuncts of `Ok(Unshift(t, k))`, all nine of `Ok` for a
constructed `Tree_node`, `Tree_rank_c`, `Domain_node`, `Tree_inj`, `Spine_read`, `Level_tiling` and
`Card_image` — 234 declarations in `tests/data/tree.ledger`, all checked, all certified by Lean.

The ninth conjunct, and with it `Tree_cases` and `Tree_induction`, stops on one missing term. The
unshifted block's address set is the source's under `A ↦ A − k·L(A)`, where `L(A)` is the label's
level: `Domain(t)` holds addresses, the level is `some lv in Z: Level(t, q, lv)`, and the moved
enumeration a count needs is

```
of_fn(length(ys), j, nth(ys, j) - k*L(nth(ys, j)))
```

No term names `L(A)`: there is no function space, no term-level `some`, and `Card_image` carries one
constant `c` (or one doubling), not a shift that varies with the level. An enumeration of a block
therefore cannot be built from the set, which is what a subtree's rank and hence no-junk need.

So the mechanism's last step needs a **level function on a domain** — a function space, or a term
former that reads a `some` under a bound variable. The first is `docs/plan/expressiveness.md`'s
deferred first-class function sort; the second is the witness former the last pin's `Card_partition`
turned out not to need. Neither is in this plan, so `Decl::Data`, the expansion, the refusals, the
emit and `std/data` stay unbuilt, and this document records why rather than proposing them again.

## Measured: the description, not the function space

The level function the section above needed is a term: `the(lv, P)` is the one `Int` the formula
holds of, and its whole reading is one rule,

```
term  the(lv, P)
rule  the_intro:  some lv in Z: P(lv) && (all lv2 in Z: P(lv2) => lv2 = lv)  ⊢  P(the(lv, P))
```

The premise carries existence and uniqueness together, so the value the term names is the only one
`P` holds of: the description is definite, and no choice principle is added. The rule refuses each
half missing — `some lv in Z: lv = 1` states that a value exists and not that it is one, and the
uniqueness conjunct alone names nothing — and it refuses a `some` over another sort, because `Int` is
the only sort whose `some` the language reads, and a `P` with no free `lv`, which would describe a
value at large. `crates/kernel/src/rules/the.rs` is the rule, `ast::term::FBind::described` is the
premise's shape (one authority: the rule compares against it and the emitter tests it), and the rule
count is 65. `certify` emits the term as the closed Lean form
`if h : ∃ lv ∈ Z, P(lv) ∧ ∀ lv2 ∈ Z, P(lv2) → lv2 = lv then Classical.choose h else 0` and the step
as `dite_eq_left` on the premise plus `Classical.choose_spec`'s existence half, so Lean's own
`choose` stands where the pin has no new constant, and the pin is unchanged.

`tests/data/tree.ledger` lands the level as a term and its reading — `def Level_of(t, q) =
the(lv, Level(t, q, lv))`, `Level_at` (`q in Domain(t) => Level(t, q, Level_of(t, q))`, from the
domain's `some` and `Level_unique`), `def Block_level(t, k, y)`, `Block_unique` and `Block_at` — 239
declarations, `check`ed and certified. `Block_level` is the level a source address carries *in one
block*: `the(lv, Level(t, y, 2*lv) && (lv < y - k*lv + 1 && y - k*lv < 2*lv))`, so the term names
which of a node's two blocks an address belongs to, and `Block_at` reads the source relation there.

What that does not finish, and each stop names the fact it needs:

- `Ok(Unshift(t, k))`'s counted conjunct. `Level_of` names a source level, and a block address is
  `A - k*(L/2)` — the source level is the block level doubled, so the enumeration the earlier
  section predicted, `of_fn(length(ys), j, nth(ys, j) - k*L(nth(ys, j)))`, is not the block's: the
  source addresses that contribute are those at an even level whose range lands in this block, so
  the block's enumeration is `of_fn` over `filter(ys, y, Block_in(t, k, y))` and its entries are
  moved by `Block_level`. The four conjuncts of `Card_of` at that enumeration are what is unbuilt;
  `Block_at` reads the level and the range at the description, which is the half a moved entry
  needs, and the covering and distinctness conjuncts are not written.
- `Tree_cases`' leaf case needs `Domain(t) = {1}`, an `Induction` at the address bound, and
  `Tree_induction` rests on `Tree_cases`; the level is no longer what stops either.

## Measured: the last two laws

`Tree_cases` and `Tree_induction` are proved, and the hand-written encoding is closed: 242
declarations in `tests/data/tree.ledger`, all checked, all certified. D2 has nothing left to wait on.

- `Tree_cases` splits on the root label's tag. At zero a tag-zero arity row counts zero kids, a count
  of zero covers nothing, so no address above the root has a parent and `Induction` at the address
  bound `u < n + 1` walks every member down to the root; its four fields are the leaf's record. At
  one `Root_tag_one` names a level-two label at each kid address, `Unshift_tree` reads each block as a
  tree, and the union identity `t = {[1,1,1,x]} ∪ Shift(Unshift(t,1),1) ∪ Shift(Unshift(t,2),2)`
  holds: a label above the root has a parent whose level halves its own, so `a` against `3*lv` picks
  exactly one block.
- `Tree_induction` is `Induction` at `Q(n) = all t in Tree: all m in Z: Tree_rank(t, m) => m < n + 1
  => P(t)`, not at the exact rank: `Tree_rank_c` reads a node's rank as `1 + m1 + m2` and
  `Tree_rank_unique` reads that as its own, so each child's rank is under the cut's bound, and the
  exact rank `Q(n)` would name the children not at all. The base is vacuous, since a tree's address
  set holds the root. `Tree_cases` bounds the children by `Tree`, which is what the step's `P(l)` and
  `P(r)` need: `Tree_node` is not injective on arbitrary arguments.

Two kernel facts the step cost, both recorded here because D3's generated proof reads them, and both
since fixed in the kernel:

- A citation's predicate argument is a formula whose one free variable is the hole, and a `def`'s name
  was a term that formula read as free, so an argument could not name `Tree`. The fixture spelled the
  code set's comprehension out (`{t in power_set(Seq Int): Ok(t)}`) and unfolded it. `predicate_hole`
  now filters its candidates by what the tree defines (`crates/kernel/src/subst.rs`), so a definition
  the argument names is one of its fixed names and the code set can be named.
- Def unfolding renames a comprehension's binder to the name of the variable the enclosing formula
  binds, so a citation compared two alpha-equivalent statements as two. The citation's comparison is
  now the engine's own (`crates/kernel/src/check.rs`'s `same` compares `canonical_formula`), so the
  spelled-out comprehension's binder need not be that name. `docs/plan/lcf.md`'s predicate-argument
  reading is the one that decides both; no rule changed.

## Measured: the splice and the proofs

The block is spliced: `schedule::build` replaces a `data` declaration with `kernel::data::expand`'s
declarations before it orders anything, so `Order.declarations` is the replay's list and not the
file's, and `check` prints one line per generated declaration. `tests/data/tree.ledger` and
`tests/data/generated_tree.ledger` both report 242 checked, 0 refused. A refused expansion keeps the
declaration in the block with its reason, so the report still reads `FAIL data   Tree: …` and a use
of it reads `depends on Tree, which was refused`.

The proofs are a script and not a derivation. `crates/kernel/src/data_script.ledger` is
`tests/data/tree.ledger`'s declarations below the thirteen definitions — 11 definitions and 218
lemmas — with the hand file's names; `Shape::script` renames `Tree_leaf`, `Tree_node`, `Tree_rank`
and `Tree` to the declaration's own. `expand` emits the thirteen definitions, the script's
definitions and other 246 lemmas, then the six laws with `Shape`'s statements and the script's
proofs, refusing when the script's statement for one of them disagrees with the generator's. The
expansion of `Tree` is 242 declarations: 13 + 223 + 6.

- The statements stay the generator's authority: one test pins the six to the hand file's, and
  another pins all 242, so the script cannot drift from the fixture by a name or a step.
- The shape's guard is the hand file's: a nullary constructor at index 0, then one constructor whose
  fields are `[Recur, Payload(0), Recur]`. The script reads the tag literals 0 and 1, the field order
  `(l, x, r)` and the slots 1 and 2, so another order is refused rather than checked against a proof
  that does not apply, and a second datatype in one file is refused on a name the first block wrote.
- A file `use`s what the block cites: the encoding names `Card_of` and the proofs name `Card`,
  `Induction`, `Lt_succ`, `Pow` and the rest, so `tests/data/generated_tree.ledger` carries the hand
  file's sixty-seven `use` lines and one `data` line. A datatype file that imports nothing refuses with
  `Card is in no table`.
- The acceptance file checks and certifies: `the_generated_tree_checks` is 242 checked, 0 refused,
  and `the_generated_tree_certifies` passes under the pin in 329 s. The emitted module is 218
  theorems and no axiom.
- No citation gathers `Ok`'s nine conjuncts at a constructed set: the hand file's 229 auxiliaries
  are the proof of a fielded constructor's membership and the script carries them, so the generated
  lemma is the nullary constructor's alone (§2).

Two acceptance lines are now measurements of the built thing:

- D2's "a use of `Tree` before its declaration is refused" was false when the splice landed: the
  order is dependency-based and the splice makes the block the declaration a use site names, so
  `def Uses = Tree_leaf` above `data Tree(A) = …` checked, at 243 declarations. `Measured: the
  forward use` makes the line true; only a use below the declaration is a use site now.
- D4's non-decrease refusal had no instance: `data Chain(A) = stop | step(Chain(A))` was refused by
  the shape's decrease guard, and the two-field shape is structurally decreasing by construction, so
  the induction lemma had nothing to fail on. Positivity is the same: a field is the datatype itself
  or the one payload sort. `Measured: the decrease` admits the declaration that is not the
  structurally smaller one, removes the guard, and records what refuses it.

D5's `from:` inductive is written at the head of an accepted block; `std/data` (D6) and this record
(D7) land what the two sections below measure.

## Measured: the shape boundary

`tests/data/generated_bin.ledger` is the same sixty-seven `use` lines and one `data Bin(A) = tip |
fork(Bin(A), A, Bin(A))` — `tip` and `fork` in place of `leaf` and `node`, the payload between two
recursive fields as the shape reads it. It reports 242 checked, 0 refused, and no line of the
generator moved to accept it: `Shape::of` reads constructors and fields, never names, and
`Shape::script` renames `Tree` and the hand file's three other names onto whatever the declaration
spells, so `Bin_tip_pow` and `Bin_fork_leaf_apart` are the script's `Tree_leaf_pow` and
`Tree_node_leaf_apart`.
`the_generated_bin_checks` runs it in the fast suite; `the_generated_bin_certifies` emits its 218
theorems under those names.

The three shapes the guard refuses, as measured:

- `data D(A) = base | step(D(B))`: the record has no payload slot, so
  `2 constructors and fields are not one of the three shapes the expansion's proofs cover: …` — the
  width's refusal, not the decrease's (`Measured: the decrease` measures that one). A bare name is a
  field at no arguments, so `data Nat = zero | succ(Nat)` parses and is the payload-free shape
  (`Measured: the payload-free shape`), and `data Chain(A) = stop | step(Chain(A))` is refused by the
  same line for the same reason: a payload field where the record has none.
- `data Tern(A) = tip | fork(Tern(A), A, Tern(A), Tern(A))`: `fork has 3 recursive fields: …`, and
  there the arithmetic is the whole reason: the binary `Kids(t, q)` holds `2*q` and `2*q + 1` and the
  successor shapes hold `q + 1`, so a third recursive field has no address.

A unary recursion is not refused: it is the second shape, and `Measured: the successor address` is
its encoding. What the three shapes share is the nullary constructor at tag zero; what separates them
is what the record spends on the address's level and on the payload — four fields with a `Level`
conjunct, three fields with no level, or two fields with neither, since a spine's level is its
address and a declaration of no parameters has no payload to carry.

A third measurement of the same boundary: the payload's position is the declaration's, so
`data Pair(A) = tip | dup(A, Pair(A), Pair(A))` is refused with `2 constructors and fields are not one
of the three shapes the expansion's proofs cover: a nullary constructor first, then `dup` with a
recursive field, the payload and a recursive field, or with the payload last, or with the recursive
field alone when the datatype takes no parameter`. The scripts read `l`
before `x`, which is `cons(List(A), A)`'s order.

## Measured: the library

D6 and D7 landed as `std/data/mod.ledger`, `std/data/tree.ledger`, `mod data;` in `std/main.ledger`,
the six sections of `docs/shape.md` and this record.

- `std/data/tree.ledger` is the hand file's sixty-seven `use` lines and one `data` line, and the expansion
  splices 242 declarations in its place: 24 `def`s and 218 proved lemmas, the thirteen definitions of
  §1, the script's eleven further definitions, and the six laws. `check std/main.ledger` reports
  `std/data/tree.ledger: 243 checked, 0 refused` — the 242 and `Tree_rooted`, the one law the library
  reads off the datatype, proved by the generated `Tree_induction` at the predicate
  `1 in Domain(t)`. `crates/cli/tests/tree.rs` pins the count and the lemma.
- The byte identity to the hand file holds where §2 claims it: the thirteen definitions the expansion
  writes print the same text as `tests/data/tree.ledger`'s, and `the_generated_encoding_is_the_hand_written_one`
  compares them declaration for declaration. The proofs differ in nothing either —
  `the_proof_script_states_what_the_hand_written_file_states` compares all 242 statements — so the
  generated file and the hand file are one block under two spellings.
- The supported shapes are exactly three: `[Recur, Payload(0), Recur]` with one nullary constructor
  at tag 0, `[Recur, Payload(0)]` under the successor address, and `[Recur]` on a declaration of no
  parameters, all with the nullary constructor first. The boundaries are the ones `Measured: the
  shape boundary` names: a ternary recursion has `Kids`' two addresses and no slot for a third.
  `std/data/nat.ledger` is the third shape and ships (`Measured: the payload-free shape`).
- Two statements of §1 and §2 are measured false and this record keeps the measurement: `def Tree`
  takes no parameter (`Tree(A)`'s `A` is syntax the shape guard reads, and the code set is written at
  `Z`, so `Tree(Z)` is the one payload sort a declaration reaches), and the internals carry fixed
  names (`Label`, `Level`, `Domain`, `Kids`, `Shift`, `Unshift`, `Arity`, `Arity_of`, `Ok`) rather
  than `X_`-prefixed ones — so a second `data` in one file is refused on the first block's `Label`,
  not on an arithmetic collision.
- One defect D6 found: `data` is a keyword, and `lexeme::ident` refused it as a module component, so
  `mod data;` and `use crate::data::tree::…` were both no declaration at all. `lexeme::component`
  reads the one keyword a path may name, after `mod` and after a `::`, and the library's own
  directory is nameable again.

## Measured: the unary shape

The counts below are the block as this attempt met it, before the library facts left the three
scripts (`Measured: the move to the library`); `tests/data/tree.ledger` holds 242 declarations now.

`data List(A) = nil | cons(List(A), A)` was carried as the shape above `Tree`'s, and the measurement
is that the four statements are not what refuses it. They cost what the shape boundary says, and
nothing more: `List_rank_c` reads `1 + m1`, `List_cases` one recursive binder, `List_induction` one
premise, and `Arity`'s fielded row `nth(u, 2) = 1`. 147 of `tests/data/tree.ledger`'s 276
declarations replay under them before the shape changes statement — `Label` through `Cons_left_label`,
which is the leaf and its nine conjuncts, the junk refusal, `Ok_*`, `Level_*`, `Unshift_*`, the arity
rows, `Block_*` and `Cons_left_label`'s block readback.

What refuses the unary recursion is the kid relation, and that is a statement defect no arithmetic
shows. `Kids(t, q) = {p in Domain(t): p = 2*q || p = 2*q + 1}` with `Ok`'s closure
`q = 2*p || q = 2*p + 1` admits a set whose root stands at tag one with its left kid at 2 — the arity
row counts one kid, so `Card(Kids(t, 1), 1)` forces 2 — and whose right slot carries a stray chain
3, 6, 12, …: address 3 is `2*1 + 1`, so the closure gives it the parent 1, the sixth conjunct gives
it the level 2, and each of its labels writes its own arity row. No conjunct refuses it, and it is no
`List_cons(l, x)`, whose address set is `{1} | Im(l, 1)`. `X_cases` is false on it and `X_induction`
with it. So the unary shape pins the slot in two definitions, not in the six laws:

    def Kids(t, q) = {p in Z: p in Domain(t) && p = 2*q}
    Ok's second and sixth conjuncts read `q = 2*p` and nothing else.

The pin costs the record's level field. A label's address doubles with its level and both start at
one, so `lv = q` at every label, `Level` is a function of the address, and `Shift(t, k)`'s
`q + k*lv` is `(1 + k)*q`. The binary script's hardest quarter reads that field and not the shape:
`Level_tiling`, `Level_between`, `Two_blocks_apart`, `Shift_count`, `Block_apart`, `Block_seq_card_of`
and `Ok_unshift_*` are 170 of the 276 declarations, and under the pin each is either an identity or
has no unary statement at all. So the unary script is a new proof rather than the binary one renamed,
and the substitution attempt measures where:

- 65 of the 276 declarations name a right child in their header and 275 lines read `x = 2*p ||
  x = 2*p + 1`, which the pin rewrites to `x = 2*p`. `Kids`, `Ok`, `Domain_node`, `List_rank_c` and
  every lemma that unfolds `Kids`'s comprehension therefore change statement as well as proof, and
  each `or_elim` on the disjunction loses a branch — so the work is a rewrite of the statement layer,
  not of the steps under it.
- 16 declarations are the right block's alone and are dropped: `Cons_right_label`,
  `Cons_right_domain`, `Cons_right_mem`, `Unshift_right_in`, `Unshift_right_out`, `Unshift_right_eq`,
  `Ok_unshift_right`, `Two_blocks_apart`, `Im_apart`, `Cross_apart`, `Right_half_unique`,
  `Kids_right_card`, `Kid_shift_in_r`, `Kid_shift_out_r`, `Cons_right_level`, `Kid_three_in`.
  `Two_three_card`, `Root_tag_one`, `Kids_root`, `Kids_left_card`, `List_rank_c` and the fourteen
  `Cons_ok_*` conjunct lemmas keep a declaration and lose a half.
- The adaptation stops inside `Cons_ok_closure`. Its sixth conjunct reads a label's parent block, and
  under `q = 2*p` a parent *is* the block: the 91-line three-way split at `3*lv` collapses to one
  case, and the steps it names — `Block_parent`, `Cross_apart`, `Two_is_a_slot`'s second slot — are
  lemmas the shape no longer states. `Cons_ok_closure` is where a rename becomes a proof, and
  `Cons_law_out`, `Block_case` and `List_cases` follow it.

The next attempt should not reuse the binary script. A spine needs no level, so the unary record is
three fields `[address, tag, payload]`, `Level`, `Unshift(t, k)`, `Im(t, k)`, `Block_level`,
`Block_seq` and the `Pow` tiling all disappear, `Shift(t)` is `q ↦ 2*q`, `List_cons(l, x)` is
`{[1, 1, x]} | Shift(l)`, `List_rank_c` is `1 + m1` by `Card_image` at the doubling, and
`List_induction` is `Induction` at the rank. That script is the fifty-odd declarations `Card`,
`Shift`, `Unshift`, `Ok` and `List_cases` need — smaller than the adaptation above, and it is the
one that would let the generator emit a unary shape without a second copy of the block machinery.

## Measured: the successor address

The pin above costs the dyadic arithmetic more than the levels. A record is `[address, tag, payload]`,
the root record sits at address 0, `Domain(t)` holds the addresses strictly above it,
`Kids(t, q) = {p in Domain(t): p = q + 1}`, `Ok`'s closure conjunct reads `q = p + 1`, and the arity
row counts one kid for the fielded tag. Address 3 has no integer parent, so the stray chain that
refutes `X_cases` under `{2q, 2q + 1}` has no member and the pin needs no second slot.

A linear address is what makes both re-rootings a `Card_image`:

- The child of a cons is `Unshift(t)`, the labels above the root one address down, whose address set
  is `{p - 1: p in Domain(t)}` — the whole domain's image under one constant, so `Card_image` at
  `c = -1` counts it. The cons's address set is `{1} | (Domain(l) + 1)`, counted at `1 + m`.
- A cons's kid set at `q + 1` is its child's kid set at `q` moved by `+1`:
  `Kids(List_cons(l, x), d + 1) = {p in Z: some q in Kids(l, d): p = q + 1}`, so `Card_image` at
  `c = 1` counts it.
- The level is the address, so there is no level field: `Level`, `Unshift(t, k)` for positive `k`,
  `Im(t, k)`, `Block_level` and the `Pow` tiling have no unary statement, and the range conjunct
  alone gives `0 < p` at a shifted address.

`tests/data/list.ledger` is that encoding written by hand: 123 declarations, `check`ed with 0 refused
and pinned by `crates/cli/tests/list.rs`. Proved there, in the order the expansion reads them:

| proved | statement |
| --- | --- |
| the definitions | `Label`, `Domain`, `Kids`, `Shift`, `Unshift`, `Arity`, `Arity_of`, the eight `Ok_*` conjuncts, `Ok`, `List`, `List_nil`, `List_cons`, `List_rank` |
| readback | a label of a nil, a label of a shifted tree at `q + 1`, a label of an unshifted tree at `q`, the arity rows, `Shift_range`, `Spine_read3` |
| the nil | all eight `Ok` conjuncts, `List_nil in List`, `List_nil_rank` |
| the cons's address set | `Domain_cons` (`{1} | (Domain(l) + 1)`), `Domain_cons_in`, `Domain_cons_one`, `Domain_cons_shift`, `Domain_cons_card` (`Card(Domain(cons), 1 + m)`) |
| the cons's kid sets | `Kids_cons_root`, `Kids_cons_step`, `Kids_cons_card_one`, `Kids_cons_card_step` |
| the cons's `Ok` | `Ok_root_cons`, `Ok_range_cons`, `Ok_closure_cons`, `Ok_unique_cons`, `Ok_payload_cons`, `Ok_arity_cons`, `Ok_finite_cons`, `Ok_length_cons`, `Ok_cons`, `List_cons_mem` |
| the counts | `Card_single`, `Card_one`, `Card_empty_e`, `Card_nonneg`, `Card_image_shift`, `Rank_append`, `Card_member`, `Card_zero_empty` |
| the child's `Ok` | `Ok_unshift`: the root, range, closure, uniqueness, payload, arity and length conjuncts at `Unshift(t)`, and the eighth from `Unshift_seq`'s filtered enumeration |
| the five laws | `List_rank_c`, `List_cases`, `List_inj`, `List_disjoint`, `List_induction` |

So both constructors are code sets and every law of the expansion's table is proved. The shapes they
measured:

- `List_rank_c` is `Domain_cons_card` read at `List_rank`, with no auxiliary lemma.
- `List_cases` splits on the root's arity row. Its nil branch is `Induction` at `all u in Domain(t): u
  < n => false` over the address, not the bound `u < n + 1`: the gap between `n` and `n + 1` needs an
  integrality `arith` does not decide. Its cons branch needs `Ok(Unshift(t))` and the identity `t =
  List_cons(Unshift(t), y)`.
- `List_inj` needs two `Ok` premises, not four: the unary record has no level, so one readback per
  side suffices (`Unshift(List_cons(l, x)) = l`, `Cons_unshift`).
- `List_disjoint` is the cons's root record read as a nil record: one address and one tag.
- `List_induction` runs at `Q(n) = all t in {t in power_set(Seq Int): Ok(t)}: List_rank(t, n) => P(t)`,
  not at the `m < n + 1` cut: `Ok_finite` gives every list a rank and `List_rank_unique` pins it, so
  the step reads the child's rank off `List_rank_c` and the base splits a rank-zero list by
  `List_cases`. The predicate hole counts a def's name as a free name, so the code set must be
  spelled as the comprehension it is.
- The eighth conjunct at `Unshift(t)` is the one that is not a translation: the address 1 leaves the
  domain, so the source enumeration is kept to the addresses above it (`Above_keep`) before the entry
  moves by `-1`.
- `arith` and `ring` read an integer and refuse a term with a sequence under it, so the offsets on
  `nth` entries are stated at the term: `Succ_pred`, `Pred_succ`, `Succ_pos`, `Pred_cancel`.

The generator's second shape landed on that base, and it lands whole: `Shape::of` reads the field list
and takes `Variant::Unary` for `[Recur, Payload(0)]`, `kernel::data::expand` splices the twenty
definitions, `tests/data/list.ledger`'s 100 proofs, its three auxiliary definitions and the six laws,
and `std/data/list.ledger` is 124 checked — the 123 and `List_rooted`, proved by the generated
`List_induction`. No per-datatype-name branch was added: `data Chain(A) = stop | step(Chain(A), A)`
in `tests/data/generated_list.ledger` reports 123 checked under names nothing in the generator spells.

The four deviations the expansion's statements take from the sketch:

- `X_inj` takes two `Ok` premises, not four: the three-field record has no level, so one readback per
  side suffices (`Unshift(X_c(l, x)) = l`).
- `X_cases`' nil branch is `Induction` at the cut `u < n`, not at the bound `u < n + 1`: the gap
  between them needs an integrality no `arith` decides, and the rank is an address count.
- `X_induction` runs at `Q(n) = all t in {t in power_set(Seq Int): Ok(t)}: X_rank(t, n) => P(t)`, not
  at the `m < n + 1` cut: `Ok_finite` gives every value a rank and `X_rank_unique` pins it, so the step
  reads the child's rank off `X_rank_c` and the base splits a rank-zero value by `X_cases`. The
  predicate hole counts a def's name as a free name, so the code set is spelled as the comprehension
  it is.
- `Ok_finite(Unshift(t))` needs a filter, not a translation: the address 1 leaves the domain, so the
  source enumeration is kept to the addresses above it (`Above_keep`) before the entry moves by `-1`.

`X_inj`'s two premises and `X_cases`' split are the statements `tests/data/list.ledger` proves by hand
and `the_generated_unary_lemmas_state_what_the_hand_written_ones_state` compares byte for byte, with
the two constructor names the declaration gives; `the_generated_unary_encoding_is_the_hand_written_one`
does the same for the twenty definitions.

## Measured: the forward use

`docs/shape.md` §3 stated order was free and §2.2 read the splice as the whole of the reading, so a
source line above the declaration that named a generated name checked. The order sorts the block; a
source line is read as the file is written, and the two are not the same question. `schedule::build`
reads each `data` declaration's block for the names it writes, and a declaration already spliced above
it that names one is refused in place:

```
tests/refusals/data_forward_use.ledger: FAIL def   Uses: Tree_leaf comes before its declaration: `data
Tree(A) = leaf | node(Tree(A), A, Tree(A))` introduces it below this line
```

- The message names the generated name and the declaration that introduces it, which is the
  declaration's own surface line.
- The names are the block's, so `Tree`, `Tree_leaf`, `Tree_rank_c` and the 242's internals are one
  set: no list of generated names is written a second time, and `data::names` is not called here.
- A use below the declaration still checks: `a_use_of_a_generated_name_below_the_declaration_checks`
  appends `def Uses = Tree_leaf` to the acceptance file and reads 243 checked, 0 refused, and the
  above-declaration copy reads 242 checked, 1 refused with `FAIL def   Uses`.
- The general order is unchanged: `tests/refusals/{forward_ref,self_ref,sibling}.ledger` and the rest
  of §3's order tests read what they read.

## Measured: the decrease

D4 promised a recursion that does not decrease, refused by the generated block failing to check
rather than by a guard. The guard is gone: `Shape::of` no longer compares a field's arguments with the
declaration's parameters, and `tests/refusals/data_non_decreasing.ledger` is
`data Deck(A) = base | step(Deck(S), A)` with `def S = {n in Z: 0 < n}` above it — a shape the
expansion accepts, refused by its own block.

The expansion reads the declaration's parameter in exactly one place: the payload slot's set
constant, which is `Z`, because a record's payload is an `Int`. A field that writes another name
therefore instantiates the whole block at that name — `Domain`, `Ok` and the `_cases`/`_induction`
payload binders read `S` — and the script, which is the hand file's and is written at the
declaration's own parameter, does not discharge it. `expand` no longer compares a script statement
with the generated one: the statement is the generator's, the script supplies the steps, and a step
that does not discharge it is the kernel's refusal. As measured, in a copy of the library:

```
tests/refusals/data_non_decreasing.ledger: FAIL lemma Domain_in step 9: the expansion of Deck: the
condition is `0 < q && (some g in Z: some y in {n in Z: 0 < n}: [q, g, y] in t)`, and the step says
`0 < q && (some g in Z: some y in Z: [q, g, y] in t)`
```

`a_recursion_that_does_not_decrease_is_refused_by_the_proof` pins that line and the two that follow
it — `Deck_rank_c` and `Deck_cases` refused through it, `Deck_induction` through `Deck_rank_c` — and
pins that no `FAIL data` line is printed, since the shape accepted the declaration. The refusal names
the declaration, the lemma and the step: `Order.expansions` marks every position of a block, and a
refused member's reason is prefixed `the expansion of <X>: `.

Three counts, from the same fixture with the declaration's field varied:

- `step(Deck(A), A)`: 123 checked, 0 refused — the unary hand file's block, unchanged.
- `step(Deck(S), A)` with `def S = Z`: 124 checked, 0 refused. The block is the same block, and the
  124th is `def S`; `a_field_that_writes_another_name_for_z_is_the_declaration_s_own_parameter`
  pins it. The proof therefore distinguishes the set the block is at, not the name a field writes.
- `step(Deck(S), A)` with `def S` a proper subset of `Z`: 74 checked, 65 refused, from `Domain_in`
  step 9.

The residual is the one `Measured: the library` records and this passes on: the code set carries no
parameter, so `Deck(S)` and `Deck(A)` denote one set and no statement can say the child is at another
set than the parent. What the field's argument moves is which set the *block* is at, and the
declaration's own payload field reads `Z`, so a block instantiated anywhere else contradicts it and
the kernel says so at the first payload read. A parameter that reached the record — `Seq A` — would
put the argument in the `_rank_c` and `_induction` statements themselves; that is
`docs/plan/product-sort.md`'s sum sort, not this generator.

The criterion is therefore met for the set a field writes and not for its spelling: the shape accepts
the declaration and the block refuses it, and a field writing another name for `Z` is accepted because
the block it instantiates is the same block. The first refusal is a script lemma's step — `Domain_in`
step 9 — and `Deck_induction` is refused through the chain `Ok` → `Deck_rank_c`, so the induction is
refused rather than reached: the statement it was generated at is one the script does not prove.

Two refusals the arguments need now that they are read, both at the expansion and before any proof:

- a field writing two names where the declaration takes one (`data Deck(A) = base | step(Deck(A, A),
  A)`): `the block is one instantiation, so a recursive field writes the declaration's own arguments
  or the one set the block is instantiated at` — `tests/refusals/data_field_arguments.ledger`;
- two recursive fields writing different names (`data Two(A) = tip | fork(Two(S), A, Two(T))`):
  `the block is one instantiation, and the parameter is instantiated at one set` —
  `tests/refusals/data_two_instantiations.ledger`.

A payload-free field on a parametered declaration is neither: `data Chain(A) = stop | step(Chain(A))`
writes a payload field where a two-field record has no payload slot, so the shape refuses it, and
`[Recur([])]` is `Variant::Nullary` only when the declaration takes no parameter
(`Measured: the payload-free shape`).

`arith` and `ring` are untouched: no term, no rule and no primitive moved, and the refusal is a
`Result` the expansion returns, or a step the replay refuses, before it parses a declaration.

## Measured: the payload-free shape

`data Nat = zero | succ(Nat)` ships. It is the third shape, and the surface half of what refused it is
main's (`Measured: the decrease`): `Field::Recur` carries the arguments the field writes, a bare name
is `Recur([])`, and `ast::decl::Data::constructor_text` writes that back as the bare name. What this
record adds is the record itself and the shape, not the declaration.

- **The record.** A nat's members are two-field records `[address, tag]`: the three-field unary record
  minus the payload slot, with the same successor address (root at 0, the one kid at `q + 1`) and no
  level field. `Label(t, q, g) = [q, g] in t`, `Shift(t)` and `Unshift(t)` carry an address and a tag,
  `Ok_length` reads `length(u) = 2`, and `Ok` carries **seven** conjuncts: `Ok_payload` has no
  statement, because there is no payload to zero. `Arity` keeps its three-slot row, which is a set of
  its own and not a label.
- **The shape.** `Shape::of` reads `[Recur([])]` as `Variant::Nullary` when the declaration takes no
  parameter: a record with no payload slot at all is the parameterless shape, and
  `data Chain(A) = stop | step(Chain(A))` writes a payload field on a record that has none, so it is
  refused by the shape (`Measured: the decrease` measures it). The payload-free shape is therefore the
  parameterless one, and the record's width is why it needs no refusal of its own.

`tests/data/nat.ledger` is the encoding written by hand: 117 declarations — the nineteen definitions,
the script's three auxiliaries and 95 proved lemmas — `check`ed at 0 refused, with every law of §2's
table proved. `std/data/nat.ledger` is 118 checked, the expansion's 117 and `Nat_rooted`, proved by the
generated `Nat_induction` at `some g in Z: Label(t, 0, g)`; `crates/cli/tests/tree.rs` pins the count
and the lemma.

What the statement set costs, which is the work and not a rename of the unary script:

- `X_inj` is `Nat_inj(l, l2)` and concludes **one** equality, `l = l2`: the unary `List_inj(l, x, l2,
  x2)` concludes `l = l2 && x = x2`, and the payload's half is a readback off the root record's third
  slot, which no longer exists. The two `Ok` premises stay.
- `X_cases` binds one child and no payload: `t = Nat_zero || some l in Nat: t = Nat_succ(l)`.
- `X_induction`'s step takes one premise, `all l in Nat: P(l) => P(Nat_succ(l))`, and the branch that
  reads a payload off the root has no statement.
- `Zero_law` (the zero branch of `X_cases`) ends at `t = Nat_zero` without the `Ok_payload_at` step the
  unary `Nil_law` needed to zero the root's payload; `Succ_law_in`'s root branch reads `nth(u, 1) = 1`
  from `Ok_unique_at` and nothing else.
- The remaining declarations are the unary script's, one label argument narrower.

The generator's third variant is `Variant::Nullary`, read by the same `Shape::of` from the field list
`[Recur([])]` — no name is spelled anywhere — with its own script,
`crates/kernel/src/data_script_nullary.ledger`, and its own `nullary_encoding_text`. The deviation from
`X_`-prefixing §2 records is the same one the other two shapes take: the internals keep fixed names.
`tests/data/generated_nat.ledger` is `data Count = stop | step(Count)` and reports 117 checked under
names the generator does not spell; `the_generated_nat_certifies` emits its 95 theorems under them.

## The proof's own text, which is still Rust

A declaration generates its encoding, its six statements and its names, but not their proofs: three
hand-written scripts (229, 103 and 98 declarations) are spliced in and renamed, chosen by shape,
because `X_rank_c` writes `1 + m1 + m2` or `1 + m` by listing summands and the language has no fold to
write it arity-generically. A `data` line is therefore self-contained up to the statement, not up to
the proof. `docs/plan/datatype-proof.md` is the plan for closing that: one encoding for every shape,
the measure re-founded on `Card(Domain)` so a kid's subtree being strictly smaller needs no summand
list, and the six laws stated once over relations — first-order throughout, with the fold only if a
stated sum identity for arbitrary arity is ever required.
