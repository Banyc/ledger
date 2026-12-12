//! A `data` declaration's expansion: its constructors are total `def`s over a code set and its
//! laws are generated lemmas, so nothing it emits adds a rule. `docs/plan/datatype.md` §2 gives the
//! block and the three hand files the three shapes, whose proofs are the scripts below.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Constructor, Data, Decl, Field, Lemma, LemmaBody, Name};

/// The binary shape's proofs, as `tests/data/tree.ledger` writes them: the auxiliary definitions and
/// lemmas the six laws read, with the hand file's names. Every declaration is a statement the hand
/// file proves, so a name the expansion mints is the only difference.
const SCRIPT: &str = include_str!("data_script.ledger");

/// The unary shape's proofs, as `tests/data/list.ledger` writes them: the same role, over the
/// successor address and the three-field record. The two scripts state different laws because the
/// two shapes do, so neither is a rename of the other.
const SCRIPT_UNARY: &str = include_str!("data_script_unary.ledger");

/// The payload-free shape's proofs, as `tests/data/nat.ledger` writes them: the successor address
/// over the two-field record, which carries no payload at all. It is a third statement set, not the
/// unary script with a slot erased: `X_inj` concludes one equality and there is no `Ok_payload`.
const SCRIPT_NULLARY: &str = include_str!("data_script_nullary.ledger");

/// The code set and the constructors: the definitions a `data` declaration contributes, in the order
/// §2 gives them. `spelled` holds every name the file already holds, so a generated name it cannot
/// take is refused rather than shadowing a declaration.
pub fn encoding(data: &Data, spelled: &BTreeSet<Name>) -> Result<Vec<Decl>, String> {
    let shape = Shape::of(data)?;
    shape.unclaimed(spelled)?;
    parse(
        &shape.encoding_text(),
        &format!("the expansion of {}", data.name),
    )
}

/// The generated lemmas, in the order §2 gives them, each a statement the script proves.
pub fn statements(data: &Data, spelled: &BTreeSet<Name>) -> Result<Vec<Lemma>, String> {
    let shape = Shape::of(data)?;
    shape.unclaimed(spelled)?;
    Ok(shape.statements())
}

/// Every name the expansion writes, so a caller can refuse one the file already spells and the order
/// can place a use of it after the declaration.
pub fn names(data: &Data) -> Result<Vec<Name>, String> {
    let shape = Shape::of(data)?;
    shape.names()
}

/// The expansion as one block: the encoding, the bridge, the script, then the six laws.
/// `schedule::build` splices this in the declaration's place.
pub fn expand(data: &Data, spelled: &BTreeSet<Name>) -> Result<Vec<Decl>, String> {
    let shape = Shape::of(data)?;
    shape.unclaimed(spelled)?;
    let mut block = encoding(data, spelled)?;
    let script = shape.script()?;
    let laws = shape.statements();
    let named: BTreeSet<Name> = laws.iter().map(|lemma| lemma.name.clone()).collect();
    block.extend(shape.bridge()?);
    let bridged = shape.bridged_induction()?;
    let mut proofs: BTreeMap<Name, Lemma> = BTreeMap::new();
    for declaration in script {
        match declaration {
            Decl::Lemma(held) if named.contains(&held.name) => {
                proofs.insert(held.name.clone(), held);
            }
            other => block.push(other),
        }
    }
    for stated in laws {
        if let Some(body) = bridged.get(&stated.name) {
            block.push(Decl::Lemma(Lemma {
                body: body.clone(),
                ..stated
            }));
            continue;
        }
        let Some(held) = proofs.remove(&stated.name) else {
            return Err(format!(
                "{}: the proof script holds no proof for it, so the block is not emitted",
                stated.name
            ));
        };
        // The statement is the generator's; the script supplies the steps that discharge it.
        block.push(Decl::Lemma(Lemma {
            body: held.body,
            ..stated
        }));
    }
    Ok(block)
}

fn parse(text: &str, what: &str) -> Result<Vec<Decl>, String> {
    parse::parse_file(text).map_err(|error| {
        format!(
            "{what} does not parse at byte {}: {}",
            error.offset, error.message
        )
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Variant {
    /// `[address, level, tag, payload]`, root at 1 and level 1, kids at `4*q + 1` and `4*q + 2`.
    Binary,
    /// `[address, tag, payload]`, root at 0, the one kid at `q + 1`, and no level field.
    Unary,
    /// `[address, tag]`: the successor address and no payload slot at all.
    Nullary,
}

/// The shape the encoding supports, read once so the defs, the constructors and the lemmas agree.
struct Shape<'a> {
    data: &'a Data,
    variant: Variant,
    /// The constructor that carries the recursive field, and the constructors of no fields.
    fielded: usize,
    plain: Vec<usize>,
    /// The set the block is instantiated at, when a recursive field writes another name.
    instantiation: Option<Name>,
}

/// The datatype applied to the names a field writes, as the surface spells it.
fn applied(data: &Data, names: &[Name]) -> String {
    if names.is_empty() {
        data.name.clone()
    } else {
        format!("{}({})", data.name, names.join(", "))
    }
}

/// The set one recursive field instantiates the block at: `None` while it writes the declaration's
/// own parameter or no arguments, and the one name it writes otherwise. Two names are refused,
/// because the block is one instantiation and the argument it cannot carry must not be dropped.
fn written(
    data: &Data,
    constructor: &Constructor,
    arguments: &[Name],
) -> Result<Option<Name>, String> {
    match (arguments, data.params.as_slice()) {
        ([], _) => Ok(None),
        ([name], [parameter]) if name == parameter => Ok(None),
        ([name], [_]) => Ok(Some(name.clone())),
        _ => Err(format!(
            "{}'s field writes {} and the declaration's recursion is {}: the block is one \
             instantiation, so a recursive field writes the declaration's own arguments or the one \
             set the block is instantiated at",
            constructor.name,
            applied(data, arguments),
            applied(data, &data.params),
        )),
    }
}

impl<'a> Shape<'a> {
    fn of(data: &'a Data) -> Result<Shape<'a>, String> {
        if data.params.len() > 1 {
            return Err(format!(
                "the payload sort is one parameter, and {} carries {} — a sum sort is out of scope \
                 (docs/plan/product-sort.md)",
                data.name,
                data.params.len()
            ));
        }
        if data.constructors.is_empty() {
            return Err("a datatype has a constructor".to_owned());
        }
        let mut instantiation: Option<Name> = None;
        let mut instanced: Option<(Name, Vec<Name>)> = None;
        for constructor in &data.constructors {
            for field in &constructor.fields {
                let Field::Recur(arguments) = field else {
                    continue;
                };
                let Some(name) = written(data, constructor, arguments)? else {
                    continue;
                };
                match &instanced {
                    None => {
                        instantiation = Some(name);
                        instanced = Some((constructor.name.clone(), arguments.clone()));
                    }
                    Some((_, first)) if *first == *arguments => {}
                    Some((holder, first)) => {
                        return Err(format!(
                            "{}'s field writes {} and {}'s field writes {}: the block is one \
                             instantiation, and the parameter is instantiated at one set",
                            holder,
                            applied(data, first),
                            constructor.name,
                            applied(data, arguments),
                        ));
                    }
                }
            }
        }
        let mut fielded = Vec::new();
        let mut plain = Vec::new();
        for (index, constructor) in data.constructors.iter().enumerate() {
            let recursive = constructor
                .fields
                .iter()
                .filter(|field| matches!(field, Field::Recur(_)))
                .count();
            let payload = constructor
                .fields
                .iter()
                .filter(|field| matches!(field, Field::Payload(_)))
                .count();
            if payload > 1 {
                return Err(format!(
                    "{} carries {payload} payload fields, and the record holds one",
                    constructor.name
                ));
            }
            for field in &constructor.fields {
                match field {
                    Field::Payload(index) if *index >= data.params.len() => {
                        return Err(format!(
                            "{} names a parameter the declaration does not take",
                            constructor.name
                        ));
                    }
                    _ => {}
                }
            }
            // The shape's guard: the field count and the payload, not the decrease.
            match (recursive, payload) {
                (0, _) => plain.push(index),
                (1, _) | (2, _) => fielded.push(index),
                (recursive, _) => {
                    return Err(format!(
                        "{} has {recursive} recursive fields: the binary address arithmetic is a \
                         root at address 1 and level 1 with kids at 4*q + 1 and 4*q + 2, so \
                         at most two recursive fields fit",
                        constructor.name
                    ));
                }
            }
        }
        // The two records are `[address, level, tag, payload]` and `[address, tag, payload]`: the
        // nullary constructor is the tag-zero root and the fielded one's fields are the declaration's.
        if fielded.len() != 1 {
            return Err(format!(
                "{} constructors carry recursive fields, and the arity relation writes one fielded \
                 row",
                fielded.len()
            ));
        }
        let fields = &data.constructors[fielded[0]].fields;
        let variant = match fields.as_slice() {
            [Field::Recur(_), Field::Payload(0), Field::Recur(_)] => Variant::Binary,
            [Field::Recur(_), Field::Payload(0)] => Variant::Unary,
            [Field::Recur(_)] if data.params.is_empty() => Variant::Nullary,
            _ => {
                return Err(format!(
                    "{} constructors and fields are not one of the three shapes the expansion's \
                     proofs cover: a nullary constructor first, then `{}` with a recursive field, \
                     the payload and a recursive field, or with the payload last, or with the \
                     recursive field alone when the datatype takes no parameter",
                    data.constructors.len(),
                    data.constructors[fielded[0]].name
                ));
            }
        };
        if fielded[0] != 1 || plain != [0] {
            return Err(format!(
                "{} constructors and fields are not one of the three shapes the expansion's proofs \
                 cover: the nullary constructor is the tag-zero root and `{}` is the tag-one one",
                data.constructors.len(),
                data.constructors[fielded[0]].name
            ));
        }
        Ok(Shape {
            data,
            variant,
            fielded: fielded[0],
            plain,
            instantiation,
        })
    }

    /// The proofs the expansion carries, renamed to the declaration's own names.
    fn script(&self) -> Result<Vec<Decl>, String> {
        // The code set's name is replaced last, so `X_zero` and `X_rank` are renamed whole first.
        let text = match self.variant {
            Variant::Binary => SCRIPT
                .replace("Tree_leaf", &self.code(self.plain[0]))
                .replace("Tree_node", &self.code(self.fielded))
                .replace("Tree_rank", &self.rank())
                .replace("Tree", &self.data.name),
            Variant::Unary => SCRIPT_UNARY
                .replace("List_nil", &self.code(self.plain[0]))
                .replace("List_cons", &self.code(self.fielded))
                .replace("List_rank", &self.rank())
                .replace("List", &self.data.name),
            Variant::Nullary => SCRIPT_NULLARY
                .replace("Nat_zero", &self.code(self.plain[0]))
                .replace("Nat_succ", &self.code(self.fielded))
                .replace("Nat_rank", &self.rank())
                .replace("Nat", &self.data.name),
        };
        parse(&text, "the expansion's proof script")
    }

    fn fielded_name(&self) -> String {
        format!("{}_{}", self.data.name, self.constructor(self.fielded))
    }

    fn constructor(&self, index: usize) -> String {
        self.data.constructors[index].name.clone()
    }

    /// The recursive fields one constructor declares: the arity table's kid count, read from the
    /// declaration rather than from the shape.
    fn recursive_fields(&self, index: usize) -> usize {
        self.data.constructors[index]
            .fields
            .iter()
            .filter(|field| matches!(field, Field::Recur(_)))
            .count()
    }

    fn code(&self, index: usize) -> String {
        format!("{}_{}", self.data.name, self.constructor(index))
    }

    fn rank(&self) -> String {
        format!("{}_rank", self.data.name)
    }

    /// Whether the node constructor has two recursive fields. That is the arity the interface's
    /// `C1/4` graph and its rank law take — a payload and two kids — so it is the shape the bridge serves.
    fn two_kids(&self) -> bool {
        matches!(self.variant, Variant::Binary)
    }

    /// The nullary constructor's graph: the code is the constructor's own value.
    fn leaf_graph(&self) -> String {
        format!("{}_graph", self.code(self.plain[0]))
    }

    /// The node constructor's graph: its fields in the declaration's order, the code last, which is
    /// the hole order the interface's `C1/4` applies.
    fn node_graph(&self) -> String {
        format!("{}_graph", self.code(self.fielded))
    }

    /// The bridge: one definition per constructor graph and the rank name, so a citation writes the
    /// interface's `C0/1`, `C1/4` and `Rank/2` as the declarations they name. A shape of one kid has
    /// no fourth hole for `C1/4` and its rank is `1 + m`, not `(1 + m1) + m2`, so it emits none.
    fn bridge(&self) -> Result<Vec<Decl>, String> {
        if !self.two_kids() {
            return Ok(Vec::new());
        }
        let text = format!(
            "def {}(t : Set (Seq Int)) = t = {}\n\n\
             def {}(l : Set (Seq Int), x : Int, r : Set (Seq Int), t : Set (Seq Int)) = t = {}(l, x, r)\n\n\
             def Rank(t : Set (Seq Int), n : Int) = {}(t, n)\n\n",
            self.leaf_graph(),
            self.code(self.plain[0]),
            self.node_graph(),
            self.code(self.fielded),
            self.rank(),
        );
        parse(&text, "the expansion's bridge")
    }

    /// The names the bridge writes, so a file that already spells one is refused rather than shadowed.
    fn bridge_names(&self) -> Vec<Name> {
        if !self.two_kids() {
            return Vec::new();
        }
        vec![self.leaf_graph(), self.node_graph(), "Rank".to_owned()]
    }

    /// `X_induction` as one citation of the interface's rank induction: its givens are the six facts
    /// the shape proves for other reasons, and the five laws whose given restates the shape's own
    /// statement stay the script's, because citing them would be a cycle.
    fn bridged_induction(&self) -> Result<BTreeMap<Name, LemmaBody>, String> {
        let mut bodies = BTreeMap::new();
        if !self.two_kids() {
            return Ok(bodies);
        }
        let stated = self.induction_statement();
        let mut text = ast::render(&[Decl::Lemma(stated.clone())]);
        text.push_str(&self.induction_steps());
        let held = self.lemma(&text);
        bodies.insert(stated.name, held.body);
        Ok(bodies)
    }

    /// The steps that discharge `Data_induction`'s givens at the bridge's graphs, then cite it.
    fn induction_steps(&self) -> String {
        let name = &self.data.name;
        let (leaf, node) = (self.code(self.plain[0]), self.code(self.fielded));
        let (rank, cases) = (self.rank(), format!("{name}_cases"));
        let (leaf_graph, node_graph) = (self.leaf_graph(), self.node_graph());
        format!(
            "\
    3. all u in {name}: u = {leaf} => P(u) by all_intro
\
      4. u in {name} by intro
\
      5. u = {leaf} => P(u) by imply_intro
\
        6. u = {leaf} by suppose
\
        7. P({leaf}) by hypothesis(1)
\
        8. P(u) by eq_subst(6, 7)
\
        end
\
      end
\
    9. all l in {name}: all x in Z: all r in {name}: all w in {name}: w = {node}(l, x, r) => P(l) => P(r) => P(w) by all_intro
\
      10. l in {name} by intro
\
      11. all x in Z: all r in {name}: all w in {name}: w = {node}(l, x, r) => P(l) => P(r) => P(w) by all_intro
\
        12. x in Z by intro
\
        13. all r in {name}: all w in {name}: w = {node}(l, x, r) => P(l) => P(r) => P(w) by all_intro
\
          14. r in {name} by intro
\
          15. all w in {name}: w = {node}(l, x, r) => P(l) => P(r) => P(w) by all_intro
\
            16. w in {name} by intro
\
            17. w = {node}(l, x, r) => P(l) => P(r) => P(w) by imply_intro
\
              18. w = {node}(l, x, r) by suppose
\
              19. P(l) => P(r) => P(w) by imply_intro
\
                20. P(l) by suppose
\
                21. P(r) => P(w) by imply_intro
\
                  22. P(r) by suppose
\
                  23. all x2 in Z: all r2 in {name}: P(l) => P(r2) => P({node}(l, x2, r2)) by all_elim(2, 10) [l]
\
                  24. all r2 in {name}: P(l) => P(r2) => P({node}(l, x, r2)) by all_elim(23, 12) [x]
\
                  25. P(l) => P(r) => P({node}(l, x, r)) by all_elim(24, 14) [r]
\
                  26. P(r) => P({node}(l, x, r)) by modus_ponens(20, 25)
\
                  27. P({node}(l, x, r)) by modus_ponens(22, 26)
\
                  28. P(w) by eq_subst(18, 27)
\
                  end
\
                end
\
              end
\
            end
\
          end
\
        end
\
      end
\
    29. all u in {name}: u = {leaf} || (some l in {name}: some x in Z: some r in {name}: u = {node}(l, x, r)) by all_intro
\
      30. u in {name} by intro
\
      31. u = {leaf} || (some l in {name}: some x in Z: some r in {name}: u = {node}(l, x, r)) by {cases}(30, t = u)
\
      end
\
    32. all u in {name}: some m in Z: Rank(u, m) by all_intro
\
      33. u in {name} by intro
\
      34. u in power_set(Seq Int) && Ok(u) by comprehend_out(33)
\
      35. Ok(u) by and_elim_r(34)
\
      36. some k in Z: {rank}(u, k) by Kid_rank_exists(35, l = u)
\
      37. some m in Z: Rank(u, m) by some_elim(36)
\
        38. k in Z && {rank}(u, k) by witness(36)
\
        39. k in Z by and_elim_l(38)
\
        40. {rank}(u, k) by and_elim_r(38)
\
        41. Rank(u, k) by hypothesis(40)
\
        42. some m in Z: Rank(u, m) by some_intro(39, 41) [k]
\
        end
\
      end
\
    43. all u in {name}: all m in Z: Rank(u, m) => 0 < m by all_intro
\
      44. u in {name} by intro
\
      45. all m in Z: Rank(u, m) => 0 < m by all_intro
\
        46. m in Z by intro
\
        47. Rank(u, m) => 0 < m by imply_intro
\
          48. Rank(u, m) by suppose
\
          49. u in power_set(Seq Int) && Ok(u) by comprehend_out(44)
\
          50. Ok(u) by and_elim_r(49)
\
          51. 1 in Domain(u) && Level(u, 1, 1) by Ok_root(50, t = u)
\
          52. 1 in Domain(u) by and_elim_l(51)
\
          53. Card(Seq Int, Domain(u), m) by hypothesis(48)
\
          54. 0 < m || 0 = m by Card_nonneg(D = Domain(u), m = m, 53)
\
          55. 0 < m by or_elim(54)
\
            56. 0 < m by suppose(54)
\
            end
\
            57. 0 = m by suppose(54)
\
            58. Card(Seq Int, Domain(u), 0) by eq_subst(57, 53)
\
            59. all p in Domain(u): false by Card_zero_empty(D = Domain(u), 58)
\
            60. false by all_elim(59, 52) [1]
\
            61. 0 < m by ex_falso(60)
\
            end
\
          end
\
        end
\
      end
\
    62. all a in {name}: all y in Z: all b in {name}: all w in {name}: all n in Z: all p in Z: all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
      63. a in {name} by intro
\
      64. all y in Z: all b in {name}: all w in {name}: all n in Z: all p in Z: all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
        65. y in Z by intro
\
        66. all b in {name}: all w in {name}: all n in Z: all p in Z: all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
          67. b in {name} by intro
\
          68. all w in {name}: all n in Z: all p in Z: all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
            69. w in {name} by intro
\
            70. all n in Z: all p in Z: all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
              71. n in Z by intro
\
              72. all p in Z: all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
                73. p in Z by intro
\
                74. all q in Z: w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by all_intro
\
                  75. q in Z by intro
\
                  76. w = {node}(a, y, b) => Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by imply_intro
\
                    77. w = {node}(a, y, b) by suppose
\
                    78. Rank(a, p) => Rank(b, q) => Rank(w, n) => p < n && q < n by imply_intro
\
                      79. Rank(a, p) by suppose
\
                      80. Rank(b, q) => Rank(w, n) => p < n && q < n by imply_intro
\
                        81. Rank(b, q) by suppose
\
                        82. Rank(w, n) => p < n && q < n by imply_intro
\
                          83. Rank(w, n) by suppose
\
                          84. {rank}({node}(a, y, b), n) by eq_subst(77, 83)
\
                          85. a in power_set(Seq Int) && Ok(a) by comprehend_out(63)
\
                          86. Ok(a) by and_elim_r(85)
\
                          87. b in power_set(Seq Int) && Ok(b) by comprehend_out(67)
\
                          88. Ok(b) by and_elim_r(87)
\
                          89. p < n by Kid_rank_left(86, 88, 79, 84, l = a, p = y, r = b, m = n, m1 = p)
\
                          90. q < n by Kid_rank_right(86, 88, 81, 84, l = a, p = y, r = b, m = n, m2 = q)
\
                          91. p < n && q < n by and_intro(89, 90)
\
                          end
\
                        end
\
                      end
\
                    end
\
                  end
\
                end
\
              end
\
            end
\
          end
\
        end
\
      end
\
    92. all t in {name}: P(t) by Data_induction(3, 9, 29, 32, 43, 62, Code = {name}, C0 = {leaf_graph}(u), u = u, C1 = {node_graph}(l, x, r, w), l = l, x = x, r = r, w = w, P = P(t), t = t, Rank = Rank(s, m), s = s, m = m)\n",
            name = name,
            leaf = leaf,
            node = node,
            rank = rank,
            cases = cases,
            leaf_graph = leaf_graph,
            node_graph = node_graph,
        )
    }

    /// The names the expansion writes, in the order it writes them: the encoding's own declarations,
    /// the laws, then the script's.
    fn names(&self) -> Result<Vec<Name>, String> {
        let mut names: Vec<Name> = self
            .encoding()
            .iter()
            .filter_map(|declaration| declaration.name().map(ToOwned::to_owned))
            .collect();
        names.extend(self.bridge_names());
        names.extend(self.statements().into_iter().map(|lemma| lemma.name));
        names.extend(
            self.script()?
                .iter()
                .filter_map(|declaration| declaration.name().map(ToOwned::to_owned)),
        );
        Ok(names)
    }

    /// The definitions the encoding writes, parsed once so `names` reads the same list `expand`
    /// emits.
    fn encoding(&self) -> Vec<Decl> {
        parse(&self.encoding_text(), "the expansion's encoding").expect("the generator writes it")
    }

    /// The membership lemma's name: the hand file spells the leaf's `Tree_leaf_mem`, and a
    /// constructor with fields has no hand counterpart to inherit a name from.
    fn membership(&self) -> String {
        format!("{}_mem", self.code(self.plain[0]))
    }

    /// The injectivity lemma's name: one fielded constructor is the one lemma `X_inj`, and a second
    /// one needs its own name.
    fn injectivity(&self) -> String {
        if self.constructors_of_fields() == 1 {
            format!("{}_inj", self.data.name)
        } else {
            format!("{}_inj", self.fielded_name())
        }
    }

    fn constructors_of_fields(&self) -> usize {
        self.data
            .constructors
            .iter()
            .filter(|constructor| !constructor.fields.is_empty())
            .count()
    }

    fn unclaimed(&self, spelled: &BTreeSet<Name>) -> Result<(), String> {
        for name in self.names()? {
            if name == self.data.name {
                continue;
            }
            if spelled.contains(&name) {
                return Err(format!(
                    "the expansion writes {name}, which the file already spells"
                ));
            }
        }
        Ok(())
    }

    /// The fields of one constructor, named as the hand file names them: the recursive arguments
    /// `l` and `r` in field order, the payload `x`, and a second copy of each suffixed `2`.
    fn fields(&self, index: usize) -> Vec<(Field, String)> {
        let mut recursive = 0;
        let mut payloads = 0;
        let mut named = Vec::new();
        for field in &self.data.constructors[index].fields {
            let name = match field {
                Field::Recur(_) => {
                    recursive += 1;
                    match recursive {
                        1 => "l".to_owned(),
                        _ => "r".to_owned(),
                    }
                }
                Field::Payload(_) => {
                    payloads += 1;
                    if payloads == 1 {
                        "x".to_owned()
                    } else {
                        "y".to_owned()
                    }
                }
            };
            named.push((field.clone(), name));
        }
        named
    }

    fn second(name: &str) -> String {
        format!("{name}2")
    }

    fn encoding_text(&self) -> String {
        match self.variant {
            Variant::Binary => self.binary_encoding_text(),
            Variant::Unary => self.unary_encoding_text(),
            Variant::Nullary => self.nullary_encoding_text(),
        }
    }

    /// The set the block reads the declaration's parameter as: the payload slot's set constant,
    /// which is `Z` — the record's payload is an `Int` — unless a recursive field names another one.
    fn payload(&self) -> &str {
        self.instantiation.as_deref().unwrap_or("Z")
    }

    /// The two-field record's definitions, as `tests/data/nat.ledger` writes them: no level field and
    /// no payload slot, the root at address 0, the one kid a successor, and seven `Ok` conjuncts —
    /// `Ok_payload` has no statement where there is no payload to zero.
    fn nullary_encoding_text(&self) -> String {
        let name = &self.data.name;
        let mut text = String::new();
        text.push_str("def Label(t, q, g) = [q, g] in t\n\n");
        text.push_str("def Domain(t) = {p in Z: 0 < p && some g in Z: Label(t, p, g)}\n\n");
        text.push_str("def Kids(t, q) = {p in Z: p in Domain(t) && p = q + 1}\n\n");
        text.push_str(
            "def Shift(t) = {u in Seq Int: length(u) = 2 &&\n\
             \x20                  (some ar in Z: some tg in Z:\n\
             \x20                   Label(t, ar, tg) && nth(u, 0) = ar + 1 && nth(u, 1) = tg)}\n\n",
        );
        text.push_str(
            "def Unshift(t) = {u in Seq Int: length(u) = 2 &&\n\
             \x20                   (some ar in Z: some tg in Z:\n\
             \x20                    0 < ar && Label(t, ar, tg) && nth(u, 0) = ar - 1 &&\n\
             \x20                    nth(u, 1) = tg)}\n\n",
        );
        text.push_str("def Arity = {u in Seq Int: ");
        let mut rows = Vec::new();
        for index in 0..self.data.constructors.len() {
            let kids = if index == self.fielded { 1 } else { 0 };
            rows.push(format!("(nth(u, 1) = {index} && nth(u, 2) = {kids})"));
        }
        text.push_str(&rows.join(" ||\n                           "));
        text.push_str("}\n\n");
        text.push_str("def Arity_of(q, g, n) = [q, g, n] in Arity\n\n");
        text.push_str("def Ok_root(t) = some g in Z: Label(t, 0, g)\n\n");
        text.push_str(
            "def Ok_range(t) = all q in Z: all g in Z: Label(t, q, g) => 0 < q || q = 0\n\n",
        );
        text.push_str(
            "def Ok_closure(t) = all q in Domain(t): some p in Z: (p in Domain(t) || p = 0) && \
             q = p + 1\n\n",
        );
        text.push_str(
            "def Ok_unique(t) = all q in Z: all g in Z: all h in Z:\n\
             \x20 Label(t, q, g) && Label(t, q, h) => g = h\n\n",
        );
        text.push_str(
            "def Ok_arity(t) = all q in Z: all g in Z: Label(t, q, g) =>\n\
             \x20 some n in Z: Arity_of(q, g, n) && Card(Seq Int, Kids(t, q), n)\n\n",
        );
        text.push_str(
            "def Ok_finite(t) = some n in Z: some xs in Seq Int: Card_of(Domain(t), xs, n)\n\n",
        );
        text.push_str("def Ok_length(t) = all u in t: length(u) = 2\n\n");
        text.push_str(
            "def Ok(t) = Ok_root(t) && Ok_range(t) && Ok_closure(t) && Ok_unique(t) &&\n\
             \x20 Ok_arity(t) && Ok_finite(t) && Ok_length(t)\n\n",
        );
        text.push_str(&format!(
            "def {name} = {{t in power_set(Seq Int): Ok(t)}}\n\n"
        ));
        for index in 0..self.data.constructors.len() {
            text.push_str(&self.constructor_text(index));
        }
        text.push_str(&format!(
            "def {}(t, n : Int) = some xs in Seq Int: Card_of(Domain(t), xs, n)\n\n",
            self.rank()
        ));
        text
    }

    /// The three-field record's definitions, as `tests/data/list.ledger` writes them: no level field,
    /// the root at address 0, the one kid a successor, and eight `Ok` conjuncts named not inlined.
    fn unary_encoding_text(&self) -> String {
        let name = &self.data.name;
        let payload = self.payload();
        let mut text = String::new();
        text.push_str("def Label(t, q, g, y) = [q, g, y] in t\n\n");
        text.push_str(&format!(
            "def Domain(t) = {{p in Z: 0 < p && some g in Z: some y in {payload}: \
             Label(t, p, g, y)}}\n\n"
        ));
        text.push_str("def Kids(t, q) = {p in Z: p in Domain(t) && p = q + 1}\n\n");
        text.push_str(&format!(
            "def Shift(t) = {{u in Seq Int: length(u) = 3 &&\n\
             \x20                  (some ar in Z: some tg in Z: some py in {payload}:\n\
             \x20                   Label(t, ar, tg, py) && nth(u, 0) = ar + 1 &&\n\
             \x20                   nth(u, 1) = tg && nth(u, 2) = py)}}\n\n"
        ));
        text.push_str(&format!(
            "def Unshift(t) = {{u in Seq Int: length(u) = 3 &&\n\
             \x20                   (some ar in Z: some tg in Z: some py in {payload}:\n\
             \x20                    0 < ar && Label(t, ar, tg, py) && nth(u, 0) = ar - 1 &&\n\
             \x20                    nth(u, 1) = tg && nth(u, 2) = py)}}\n\n"
        ));
        // One row per constructor, so a set rooted at a tag no constructor writes is no code set.
        let mut rows = Vec::new();
        for index in 0..self.data.constructors.len() {
            let kids = if index == self.fielded { 1 } else { 0 };
            rows.push(format!("(nth(u, 1) = {index} && nth(u, 2) = {kids})"));
        }
        text.push_str(&format!(
            "def Arity = {{u in Seq Int: {}}}\n\n",
            rows.join(" ||\n                           ")
        ));
        text.push_str("def Arity_of(q, g, n) = [q, g, n] in Arity\n\n");
        text.push_str(&format!(
            "def Ok_root(t) = some g in Z: some y in {payload}: Label(t, 0, g, y)\n\n"
        ));
        text.push_str(&format!(
            "def Ok_range(t) = all q in Z: all g in Z: all y in {payload}: Label(t, q, g, y) => \
             0 < q || q = 0\n\n"
        ));
        text.push_str(
            "def Ok_closure(t) = all q in Domain(t): some p in Z: (p in Domain(t) || p = 0) && \
             q = p + 1\n\n",
        );
        text.push_str(&format!(
            "def Ok_unique(t) = all q in Z: all g in Z: all h in Z: all y in {payload}: all z in \
             {payload}:\n\
             \x20 Label(t, q, g, y) && Label(t, q, h, z) => g = h && y = z\n\n"
        ));
        text.push_str(&format!(
            "def Ok_payload(t) = all q in Z: all g in Z: all y in {payload}: Label(t, q, g, y) && \
             g = 0 => y = 0\n\n"
        ));
        text.push_str(&format!(
            "def Ok_arity(t) = all q in Z: all g in Z: all y in {payload}: Label(t, q, g, y) =>\n\
             \x20 some n in Z: Arity_of(q, g, n) && Card(Seq Int, Kids(t, q), n)\n\n"
        ));
        text.push_str(
            "def Ok_finite(t) = some n in Z: some xs in Seq Int: Card_of(Domain(t), xs, n)\n\n",
        );
        text.push_str("def Ok_length(t) = all u in t: length(u) = 3\n\n");
        text.push_str(
            "def Ok(t) = Ok_root(t) && Ok_range(t) && Ok_closure(t) && Ok_unique(t) &&\n\
             \x20 Ok_payload(t) && Ok_arity(t) && Ok_finite(t) && Ok_length(t)\n\n",
        );
        text.push_str(&format!(
            "def {name} = {{t in power_set(Seq Int): Ok(t)}}\n\n"
        ));
        for index in 0..self.data.constructors.len() {
            text.push_str(&self.constructor_text(index));
        }
        text.push_str(&format!(
            "def {}(t, n : Int) = some xs in Seq Int: Card_of(Domain(t), xs, n)\n\n",
            self.rank()
        ));
        text
    }

    fn binary_encoding_text(&self) -> String {
        let name = &self.data.name;
        let payload = self.payload();
        let mut text = String::new();
        text.push_str("def Label(t, q, lv, g, y) = [q, lv, g, y] in t\n\n");
        text.push_str(&format!(
            "def Level(t, q, lv) = some g in Z: some y in {payload}: Label(t, q, lv, g, y)\n\n"
        ));
        text.push_str("def Domain(t) = {q in Z: some lv in Z: Level(t, q, lv)}\n\n");
        text.push_str(
            "def Kids(t, q) = {p in Z: p in Domain(t) && (p = 4*q + 1 || p = 4*q + 2 || p = 4*q + 3)}\n\n",
        );
        text.push_str(&format!(
            "def Shift(t, k) = {{u in Seq Int: length(u) = 4 &&\n\
             \x20                   (some q in Z: some lv in Z: some g in Z: some y in {payload}:\n\
             \x20                   Label(t, q, lv, g, y) &&\n\
             \x20                   nth(u, 0) = q + k*lv && nth(u, 1) = 4*lv &&\n\
             \x20                   nth(u, 2) = g && nth(u, 3) = y)}}\n\n"
        ));
        text.push_str(&format!(
            "def Unshift(t, k) = {{u in Seq Int: length(u) = 4 &&\n\
             \x20                   (some q in Z: some lv in Z: some g in Z: some y in {payload}:\n\
             \x20                   Label(t, q + k*lv, 4*lv, g, y) && lv < q + 1 && q < 2*lv &&\n\
             \x20                   nth(u, 0) = q && nth(u, 1) = lv &&\n\
             \x20                   nth(u, 2) = g && nth(u, 3) = y)}}\n\n"
        ));
        // One row per constructor, so a set rooted at a tag no constructor writes is no code set.
        let mut rows = Vec::new();
        for index in 0..self.data.constructors.len() {
            let kids = self.recursive_fields(index);
            rows.push(format!("(nth(u, 1) = {index} && nth(u, 2) = {kids})"));
        }
        text.push_str(&format!(
            "def Arity = {{u in Seq Int: {}}}\n\n",
            rows.join(" ||\n                           ")
        ));
        text.push_str("def Arity_of(q, g, n) = [q, g, n] in Arity\n\n");

        let mut conjuncts: Vec<String> = vec![
            "1 in Domain(t) && Level(t, 1, 1)".to_owned(),
            "(all q in Domain(t): 1 < q => some p in Domain(t): \
             q = 4*p + 1 || q = 4*p + 2 || q = 4*p + 3)"
                .to_owned(),
            format!(
                "(all q in Z: all lv in Z: all g in Z: all h in Z: all y in {payload}: all z in \
                 {payload}:\n\
                 \x20    Label(t, q, lv, g, y) && Label(t, q, lv, h, z) => g = h && y = z)"
            ),
            "(all q in Domain(t): all lv in Z: Level(t, q, lv) => lv < q + 1 && q < 2*lv)"
                .to_owned(),
        ];
        // A constructor of no payload writes a zeroed payload, so a label with its tag is zeroed too.
        for index in &self.plain {
            conjuncts.push(format!(
                "(all q in Domain(t): all lv in Z: all g in Z: all y in {payload}:\n\
                 \x20    Label(t, q, lv, g, y) && g = {index} => y = 0)"
            ));
        }
        conjuncts.push(
            "(all p in Domain(t): all lv in Z: Level(t, p, lv) =>\n\
             \x20    all q in Domain(t): all lv2 in Z: Level(t, q, lv2) =>\n\
             \x20      (q = 4*p + 1 || q = 4*p + 2 || q = 4*p + 3) => lv2 = 4*lv)"
                .to_owned(),
        );
        conjuncts.push(format!(
            "(all q in Domain(t): all lv in Z: all g in Z: all y in {payload}:\n\
             \x20    Label(t, q, lv, g, y) =>\n\
             \x20      some n in Z: Arity_of(q, g, n) && Card(Seq Int, Kids(t, q), n))"
        ));
        conjuncts.push("(some n in Z: some xs in Seq Int: Card_of(Domain(t), xs, n))".to_owned());
        conjuncts.push("(all u in t: length(u) = 4)".to_owned());
        // The kid slots: a shift sends `4*p + s` to `4*(p + k*lv) + s`, so a kid sits in slot one or two.
        conjuncts.push(
            "(all p in Domain(t): all q in Kids(t, p):\n\
             \x20    q = 4*p + 1 || q = 4*p + 2)"
                .to_owned(),
        );
        text.push_str(&format!("def Ok(t) =\n  {}\n\n", conjuncts.join(" &&\n  ")));
        text.push_str(&format!(
            "def {name} = {{t in power_set(Seq Int): Ok(t)}}\n\n"
        ));

        for index in 0..self.data.constructors.len() {
            text.push_str(&self.constructor_text(index));
        }
        text.push_str(&format!(
            "def {}(t, n : Int) = some xs in Seq Int: Card_of(Domain(t), xs, n)\n\n",
            self.rank()
        ));
        text
    }

    /// One constructor's code set: the root record at address 1 and level 1 carrying its tag and its
    /// payload, then each recursive argument's shift at its own slot.
    fn constructor_text(&self, index: usize) -> String {
        let fields = self.fields(index);
        let params: Vec<String> = fields.iter().map(|(_, name)| name.clone()).collect();
        let payload = fields
            .iter()
            .find(|(field, _)| matches!(field, Field::Payload(_)))
            .map(|(_, name)| name.clone())
            .unwrap_or_else(|| "0".to_owned());
        let mut slot = 0;
        let (record, arity) = match self.variant {
            Variant::Binary => (
                format!(
                    "(nth(u, 0) = 1 && nth(u, 1) = 1 && nth(u, 2) = {index} && nth(u, 3) = {payload})"
                ),
                4,
            ),
            Variant::Unary => (
                format!("(nth(u, 0) = 0 && nth(u, 1) = {index} && nth(u, 2) = {payload})"),
                3,
            ),
            Variant::Nullary => (format!("(nth(u, 0) = 0 && nth(u, 1) = {index})"), 2),
        };
        let mut members = vec![record];
        for (field, name) in &fields {
            if matches!(field, Field::Recur(_)) {
                slot += 1;
                members.push(match self.variant {
                    Variant::Binary => format!("u in Shift({name}, {})", 3 + slot),
                    Variant::Unary | Variant::Nullary => format!("u in Shift({name})"),
                });
            }
        }
        let head = if params.is_empty() {
            format!("def {}", self.code(index))
        } else {
            format!("def {}({})", self.code(index), params.join(", "))
        };
        format!(
            "{head} = {{u in Seq Int: length(u) = {arity} &&\n  ({})}}\n\n",
            members.join(" ||\n  ")
        )
    }

    fn statements(&self) -> Vec<Lemma> {
        vec![
            self.membership_statement(),
            self.injectivity_statement(),
            self.disjointness_statement(),
            self.rank_statement(),
            self.cases_statement(),
            self.induction_statement(),
        ]
    }

    /// The code set's own well-formedness, as a lemma's premise reads it.
    fn ok_of(&self, argument: &str) -> String {
        format!("Ok({argument})")
    }

    fn application(&self, index: usize, suffix: &str) -> String {
        let params: Vec<String> = self
            .fields(index)
            .iter()
            .map(|(_, name)| {
                if suffix.is_empty() {
                    name.clone()
                } else {
                    Shape::second(name)
                }
            })
            .collect();
        if params.is_empty() {
            self.code(index)
        } else {
            format!("{}({})", self.code(index), params.join(", "))
        }
    }

    /// A lemma from its surface spelling: the name, the parameters, the premises and the conclusion,
    /// with an empty proof, which is the statement the file would hold.
    fn lemma(&self, text: &str) -> Lemma {
        let mut declarations = parse(text, "a generated lemma").expect("the generator writes it");
        match declarations.pop() {
            Some(Decl::Lemma(lemma)) => lemma,
            _ => unreachable!("the generator writes a lemma"),
        }
    }

    fn membership_statement(&self) -> Lemma {
        let index = self.plain[0];
        self.lemma(&format!(
            "lemma {}:\n  prove: {} in {}\n  proof:\n",
            self.membership(),
            self.code(index),
            self.data.name
        ))
    }

    fn injectivity_statement(&self) -> Lemma {
        let index = self.fielded;
        let fields = self.fields(index);
        let mut params: Vec<String> = fields.iter().map(|(_, name)| name.clone()).collect();
        params.extend(fields.iter().map(|(_, name)| Shape::second(name)));
        let mut givens = Vec::new();
        for (field, name) in &fields {
            if matches!(field, Field::Recur(_)) {
                givens.push(self.ok_of(name));
            }
        }
        for (field, name) in &fields {
            if matches!(field, Field::Recur(_)) {
                givens.push(self.ok_of(&Shape::second(name)));
            }
        }
        givens.push(format!(
            "{} = {}",
            self.application(index, ""),
            self.application(index, "2")
        ));
        let equalities: Vec<String> = fields
            .iter()
            .map(|(_, name)| format!("{name} = {}", Shape::second(name)))
            .collect();
        let mut text = format!("lemma {}(", self.injectivity());
        text.push_str(&params.join(", "));
        text.push_str("):\n");
        for (number, given) in givens.iter().enumerate() {
            text.push_str(&format!("  given {}: {given}\n", number + 1));
        }
        text.push_str(&format!("  prove: {}\n  proof:\n", equalities.join(" && ")));
        self.lemma(&text)
    }

    fn disjointness_statement(&self) -> Lemma {
        let index = self.fielded;
        let params: Vec<String> = self
            .fields(index)
            .iter()
            .map(|(_, name)| name.clone())
            .collect();
        let mut conjuncts = Vec::new();
        for left in 0..self.data.constructors.len() {
            for right in 0..self.data.constructors.len() {
                if left == right {
                    continue;
                }
                // The binary shape states both orders because its root carries a level and a payload
                // the second readback reads; the other two state the fielded constructor's root
                // record read as a nullary one — one address and one tag — so one direction.
                if self.variant != Variant::Binary && left != self.plain[0] {
                    continue;
                }
                conjuncts.push(format!(
                    "!({} = {})",
                    self.application(left, ""),
                    self.application(right, "")
                ));
            }
        }
        let mut text = format!("lemma {}_disjoint", self.data.name);
        if params.is_empty() {
            text.push_str(":\n");
        } else {
            text.push_str(&format!("({}):\n", params.join(", ")));
        }
        text.push_str(&format!("  prove: {}\n  proof:\n", conjuncts.join(" && ")));
        self.lemma(&text)
    }

    /// The rank of a recursive field, as the hand file names it: the binary shape numbers its two
    /// `m1` and `m2`, and the one-recursion shapes' one rank is `m`, which is `List_rank_c`'s and
    /// `Nat_rank_c`'s header.
    fn rank_variable(&self, position: usize) -> String {
        match self.variant {
            Variant::Binary => format!("m{}", position + 1),
            Variant::Unary | Variant::Nullary => "m".to_owned(),
        }
    }

    fn rank_statement(&self) -> Lemma {
        let index = self.fielded;
        let fields = self.fields(index);
        let mut params: Vec<String> = fields.iter().map(|(_, name)| name.clone()).collect();
        let recursive: Vec<String> = fields
            .iter()
            .filter(|(field, _)| matches!(field, Field::Recur(_)))
            .map(|(_, name)| name.clone())
            .collect();
        for (position, _) in recursive.iter().enumerate() {
            params.push(format!("{} : Int", self.rank_variable(position)));
        }
        let mut givens = Vec::new();
        for name in &recursive {
            givens.push(self.ok_of(name));
        }
        for (position, name) in recursive.iter().enumerate() {
            givens.push(format!(
                "{}({name}, {})",
                self.rank(),
                self.rank_variable(position)
            ));
        }
        let sum = format!(
            "1 + {}",
            recursive
                .iter()
                .enumerate()
                .map(|(position, _)| self.rank_variable(position))
                .collect::<Vec<String>>()
                .join(" + ")
        );
        let mut text = format!("lemma {}_rank_c(", self.data.name);
        text.push_str(&params.join(", "));
        text.push_str("):\n");
        for (number, given) in givens.iter().enumerate() {
            text.push_str(&format!("  given {}: {given}\n", number + 1));
        }
        text.push_str(&format!(
            "  prove: {}({}, {sum})\n  proof:\n",
            self.rank(),
            self.application(index, "")
        ));
        self.lemma(&text)
    }

    fn cases_statement(&self) -> Lemma {
        let mut clauses = Vec::new();
        for index in 0..self.data.constructors.len() {
            let fields = self.fields(index);
            if fields.is_empty() {
                clauses.push(format!("t = {}", self.code(index)));
                continue;
            }
            let mut binders = Vec::new();
            for (field, name) in &fields {
                match field {
                    Field::Recur(_) => {
                        binders.push(format!("some {name} in {}:", self.data.name));
                    }
                    Field::Payload(_) => {
                        binders.push(format!("some {name} in {}:", self.payload()))
                    }
                }
            }
            clauses.push(format!(
                "{} t = {}",
                binders.join(" "),
                self.application(index, "")
            ));
        }
        let text = format!(
            "lemma {}_cases(t):\n  given 1: t in {}\n  prove: {}\n  proof:\n",
            self.data.name,
            self.data.name,
            clauses.join(" || ")
        );
        self.lemma(&text)
    }

    fn induction_statement(&self) -> Lemma {
        let mut givens = Vec::new();
        for index in 0..self.data.constructors.len() {
            let fields = self.fields(index);
            let mut body = format!("P({})", self.application(index, ""));
            if fields.is_empty() {
                givens.push(body);
                continue;
            }
            let mut premises = Vec::new();
            for (field, name) in &fields {
                if matches!(field, Field::Recur(_)) {
                    premises.push(format!("P({name})"));
                }
            }
            for premise in premises.iter().rev() {
                body = format!("{premise} => {body}");
            }
            let mut binders = String::new();
            for (field, name) in &fields {
                match field {
                    Field::Recur(_) => {
                        binders.push_str(&format!("all {name} in {}: ", self.data.name))
                    }
                    Field::Payload(_) => {
                        binders.push_str(&format!("all {name} in {}: ", self.payload()))
                    }
                }
            }
            givens.push(format!("{binders}{body}"));
        }
        let mut text = format!("lemma {}_induction(P/1):\n", self.data.name);
        for (number, given) in givens.iter().enumerate() {
            text.push_str(&format!("  given {}: {given}\n", number + 1));
        }
        text.push_str(&format!(
            "  prove: all t in {}: P(t)\n  proof:\n",
            self.data.name
        ));
        self.lemma(&text)
    }
}
