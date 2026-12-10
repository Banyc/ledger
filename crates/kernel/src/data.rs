//! A `data` declaration's expansion: its constructors are total `def`s over a code set and its
//! laws are generated lemmas, so nothing it emits adds a rule. `docs/plan/datatype.md` §2 gives the
//! block and `tests/data/tree.ledger` the shape, whose proofs are the script below.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Data, Decl, Field, Lemma, Name};

/// The proofs of the one shape `Shape::of` admits, as `tests/data/tree.ledger` writes them: the
/// auxiliary definitions and lemmas the six laws read, with the hand file's names. Every declaration
/// is a statement the hand file proves, so a name the expansion mints is the only difference.
const SCRIPT: &str = include_str!("data_script.ledger");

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

/// The expansion as one block: the encoding, the script, then the six laws the script proves.
/// `schedule::build` splices this in the declaration's place.
pub fn expand(data: &Data, spelled: &BTreeSet<Name>) -> Result<Vec<Decl>, String> {
    let shape = Shape::of(data)?;
    shape.unclaimed(spelled)?;
    let mut block = encoding(data, spelled)?;
    let script = shape.script()?;
    let laws = shape.statements();
    let named: BTreeSet<Name> = laws.iter().map(|lemma| lemma.name.clone()).collect();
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
        let Some(held) = proofs.remove(&stated.name) else {
            return Err(format!(
                "{}: the proof script holds no proof for it, so the block is not emitted",
                stated.name
            ));
        };
        // The statement is the generator's; the script supplies the steps that discharge it.
        if held.params != stated.params || held.given != stated.given || held.prove != stated.prove
        {
            return Err(format!(
                "{}: the proof script states another statement than the one this declaration gives",
                stated.name
            ));
        }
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

/// The shape the encoding supports, read once so the defs, the constructors and the lemmas agree.
struct Shape<'a> {
    data: &'a Data,
    /// The constructor of two recursive fields, by declaration order.
    fielded: usize,
    /// The constructors of no fields.
    plain: Vec<usize>,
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
        let mut fielded = Vec::new();
        let mut plain = Vec::new();
        for (index, constructor) in data.constructors.iter().enumerate() {
            let recursive = constructor
                .fields
                .iter()
                .filter(|field| matches!(field, Field::Recur))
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
            // The shape's guard, not a decrease check.
            match (recursive, payload) {
                (0, 0) => plain.push(index),
                (2, _) => fielded.push(index),
                (1, _) => {
                    return Err(format!(
                        "{} has 1 recursive field: the six laws the expansion emits read two \
                         recursive arguments, in `rank_c`'s `1 + m1 + m2`, `cases`' two binders, \
                         `induction`'s two premises and the arity relation's two-kid row, and a \
                         one-field shape pins the kid slot and drops the record's level as well, \
                         which is a second script and not a second shape \
                         (docs/plan/datatype.md, `Measured: the unary shape`)",
                        constructor.name
                    ));
                }
                (recursive, _) => {
                    return Err(format!(
                        "{} has {recursive} recursive fields: the address arithmetic is the binary \
                         node's, a root at address 1 and level 1 with kids at 2*q and 2*q + 1, so at \
                         most two recursive fields fit",
                        constructor.name
                    ));
                }
            }
        }
        // The record is `[address, level, tag, payload]`. The script proves one shape and no other:
        // the nullary constructor at tag zero, then `Tree_node(l, x, r)`'s fields in that order.
        if fielded.len() != 1 {
            return Err(format!(
                "{} constructors carry recursive fields, and the arity relation reads one tag as the \
                 two-kid row",
                fielded.len()
            ));
        }
        let fields = &data.constructors[fielded[0]].fields;
        let node = fielded[0] == 1
            && plain == [0]
            && matches!(
                fields.as_slice(),
                [Field::Recur, Field::Payload(0), Field::Recur]
            );
        if !node {
            return Err(format!(
                "{} constructors and fields are not the one shape the expansion's proofs cover: a \
                 nullary constructor first, then `{}` with a recursive field, the payload and a \
                 recursive field",
                data.constructors.len(),
                data.constructors[fielded[0]].name
            ));
        }
        Ok(Shape {
            data,
            fielded: fielded[0],
            plain,
        })
    }

    /// The proofs the expansion carries, renamed to the declaration's own names: `Tree_leaf`,
    /// `Tree_node`, `Tree_rank` and `Tree` are the hand file's, and every other name is the script's.
    fn script(&self) -> Result<Vec<Decl>, String> {
        let text = SCRIPT
            .replace("Tree_leaf", &self.code(self.plain[0]))
            .replace("Tree_node", &self.code(self.fielded))
            .replace("Tree_rank", &self.rank())
            .replace("Tree", &self.data.name);
        parse(&text, "the expansion's proof script")
    }

    fn fielded_name(&self) -> String {
        format!("{}_{}", self.data.name, self.constructor(self.fielded))
    }

    fn constructor(&self, index: usize) -> String {
        self.data.constructors[index].name.clone()
    }

    fn code(&self, index: usize) -> String {
        format!("{}_{}", self.data.name, self.constructor(index))
    }

    fn rank(&self) -> String {
        format!("{}_rank", self.data.name)
    }

    /// The names the expansion writes, in the order it writes them.
    fn names(&self) -> Result<Vec<Name>, String> {
        let mut names: Vec<Name> = [
            "Label".to_owned(),
            "Level".to_owned(),
            "Domain".to_owned(),
            "Kids".to_owned(),
            "Shift".to_owned(),
            "Unshift".to_owned(),
            "Arity".to_owned(),
            "Arity_of".to_owned(),
            "Ok".to_owned(),
            self.data.name.clone(),
        ]
        .into_iter()
        .collect();
        for index in 0..self.data.constructors.len() {
            names.push(self.code(index));
        }
        names.push(self.rank());
        names.push(self.membership());
        names.push(self.injectivity());
        names.push(format!("{}_disjoint", self.data.name));
        names.push(format!("{}_rank_c", self.data.name));
        names.push(format!("{}_cases", self.data.name));
        names.push(format!("{}_induction", self.data.name));
        names.extend(
            self.script()?
                .iter()
                .filter_map(|declaration| declaration.name().map(ToOwned::to_owned)),
        );
        Ok(names)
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
                Field::Recur => {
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
        let name = &self.data.name;
        let mut text = String::new();
        // A record is a membership: a field reads by `nth` at a literal index, never by inverting `cons`.
        text.push_str("def Label(t, q, lv, g, y) = [q, lv, g, y] in t\n\n");
        text.push_str("def Level(t, q, lv) = some g in Z: some y in Z: Label(t, q, lv, g, y)\n\n");
        text.push_str("def Domain(t) = {q in Z: some lv in Z: Level(t, q, lv)}\n\n");
        text.push_str("def Kids(t, q) = {p in Z: p in Domain(t) && (p = 2*q || p = 2*q + 1)}\n\n");
        text.push_str(
            "def Shift(t, k) = {u in Seq Int: length(u) = 4 &&\n\
             \x20                   (some q in Z: some lv in Z: some g in Z: some y in Z:\n\
             \x20                   Label(t, q, lv, g, y) &&\n\
             \x20                   nth(u, 0) = q + k*lv && nth(u, 1) = 2*lv &&\n\
             \x20                   nth(u, 2) = g && nth(u, 3) = y)}\n\n",
        );
        text.push_str(
            "def Unshift(t, k) = {u in Seq Int: length(u) = 4 &&\n\
             \x20                   (some q in Z: some lv in Z: some g in Z: some y in Z:\n\
             \x20                   Label(t, q + k*lv, 2*lv, g, y) && lv < q + 1 && q < 2*lv &&\n\
             \x20                   nth(u, 0) = q && nth(u, 1) = lv &&\n\
             \x20                   nth(u, 2) = g && nth(u, 3) = y)}\n\n",
        );
        // One row per constructor, so a set rooted at a tag no constructor writes is no code set.
        let mut rows = Vec::new();
        for index in 0..self.data.constructors.len() {
            let kids = if index == self.fielded { 2 } else { 0 };
            rows.push(format!("(nth(u, 1) = {index} && nth(u, 2) = {kids})"));
        }
        text.push_str(&format!(
            "def Arity = {{u in Seq Int: {}}}\n\n",
            rows.join(" ||\n                           ")
        ));
        text.push_str("def Arity_of(q, g, n) = [q, g, n] in Arity\n\n");

        let mut conjuncts: Vec<String> = vec![
            "1 in Domain(t) && Level(t, 1, 1)".to_owned(),
            "(all q in Domain(t): 1 < q => some p in Domain(t): q = 2*p || q = 2*p + 1)".to_owned(),
            "(all q in Z: all lv in Z: all g in Z: all h in Z: all y in Z: all z in Z:\n\
             \x20    Label(t, q, lv, g, y) && Label(t, q, lv, h, z) => g = h && y = z)"
                .to_owned(),
            "(all q in Domain(t): all lv in Z: Level(t, q, lv) => lv < q + 1 && q < 2*lv)"
                .to_owned(),
        ];
        // A constructor of no payload writes a zeroed payload, so a label with its tag is zeroed too.
        for index in &self.plain {
            conjuncts.push(format!(
                "(all q in Domain(t): all lv in Z: all g in Z: all y in Z:\n\
                 \x20    Label(t, q, lv, g, y) && g = {index} => y = 0)"
            ));
        }
        conjuncts.push(
            "(all p in Domain(t): all lv in Z: Level(t, p, lv) =>\n\
             \x20    all q in Domain(t): all lv2 in Z: Level(t, q, lv2) =>\n\
             \x20      (q = 2*p || q = 2*p + 1) => lv2 = 2*lv)"
                .to_owned(),
        );
        conjuncts.push(
            "(all q in Domain(t): all lv in Z: all g in Z: all y in Z:\n\
             \x20    Label(t, q, lv, g, y) =>\n\
             \x20      some n in Z: Arity_of(q, g, n) && Card(Seq Int, Kids(t, q), n))"
                .to_owned(),
        );
        conjuncts.push("(some n in Z: some xs in Seq Int: Card_of(Domain(t), xs, n))".to_owned());
        conjuncts.push("(all u in t: length(u) = 4)".to_owned());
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
        let mut members = vec![format!(
            "(nth(u, 0) = 1 && nth(u, 1) = 1 && nth(u, 2) = {index} && nth(u, 3) = {payload})"
        )];
        let mut slot = 0;
        for (field, name) in &fields {
            if matches!(field, Field::Recur) {
                slot += 1;
                members.push(format!("u in Shift({name}, {slot})"));
            }
        }
        let head = if params.is_empty() {
            format!("def {}", self.code(index))
        } else {
            format!("def {}({})", self.code(index), params.join(", "))
        };
        format!(
            "{head} = {{u in Seq Int: length(u) = 4 &&\n  ({})}}\n\n",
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
            if matches!(field, Field::Recur) {
                givens.push(self.ok_of(name));
            }
        }
        for (field, name) in &fields {
            if matches!(field, Field::Recur) {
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

    fn rank_statement(&self) -> Lemma {
        let index = self.fielded;
        let fields = self.fields(index);
        let mut params: Vec<String> = fields.iter().map(|(_, name)| name.clone()).collect();
        let recursive: Vec<String> = fields
            .iter()
            .filter(|(field, _)| matches!(field, Field::Recur))
            .map(|(_, name)| name.clone())
            .collect();
        for (position, _) in recursive.iter().enumerate() {
            params.push(format!("m{} : Int", position + 1));
        }
        let mut givens = Vec::new();
        for name in &recursive {
            givens.push(self.ok_of(name));
        }
        for (position, name) in recursive.iter().enumerate() {
            givens.push(format!("{}({name}, m{})", self.rank(), position + 1));
        }
        let sum = format!(
            "1 + {}",
            recursive
                .iter()
                .enumerate()
                .map(|(position, _)| format!("m{}", position + 1))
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
                    Field::Recur => {
                        binders.push(format!("some {name} in {}:", self.data.name));
                    }
                    Field::Payload(_) => binders.push(format!("some {name} in Z:")),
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
                if matches!(field, Field::Recur) {
                    premises.push(format!("P({name})"));
                }
            }
            for premise in premises.iter().rev() {
                body = format!("{premise} => {body}");
            }
            let mut binders = String::new();
            for (field, name) in &fields {
                match field {
                    Field::Recur => {
                        binders.push_str(&format!("all {name} in {}: ", self.data.name))
                    }
                    Field::Payload(_) => binders.push_str(&format!("all {name} in Z: ")),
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
