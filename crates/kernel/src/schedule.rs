//! The order a file's declarations take: a use site may come before what it uses, a source line may
//! not name a generated name above the declaration that writes it, and only a declaration that
//! reaches itself is refused. One authority, because Lean has no forward reference either.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Atom, Body, Data, Decl, Formula, Justification, LemmaBody, Name, Term, Value};

/// Which declaration a report is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Def,
    Lemma,
    Symbol,
    Opaque,
    /// A `data` declaration whose expansion was refused: the report names the declaration and the
    /// mechanism, and nothing replays it. An accepted one is spliced into its block.
    Data,
}

/// A file's declarations as the replay sees them: each `data` declaration spliced into its expansion
/// block, so no rule and no replay meets one.
pub struct Order {
    pub declarations: Vec<Decl>,
    pub blocks: Vec<Option<Name>>,
    /// The datatype whose expansion wrote this declaration, at every position of a block.
    pub expansions: Vec<Option<Name>>,
    pub names: Vec<Name>,
    pub kinds: Vec<Kind>,
    pub uses: Vec<BTreeSet<usize>>,
    pub refused: Vec<Option<String>>,
    pub sequence: Vec<usize>,
    pub datatypes: Vec<Data>,
}

/// Order a file's declarations by what each one names, refusing the ones that sit on a cycle. A
/// `data` declaration is spliced into its expansion block first.
pub fn build(file: &[Decl]) -> Order {
    let mut spelled: BTreeSet<Name> = file
        .iter()
        .filter_map(|declaration| declaration.name().map(ToOwned::to_owned))
        .collect();
    let mut declarations: Vec<Decl> = Vec::new();
    let mut blocks: Vec<Option<Name>> = Vec::new();
    let mut expansions: Vec<Option<Name>> = Vec::new();
    let mut refused: Vec<Option<String>> = Vec::new();
    let mut datatypes: Vec<Data> = Vec::new();
    let mut withheld: Vec<(Name, usize)> = Vec::new();
    for declaration in file {
        if matches!(declaration, Decl::Module(_) | Decl::Use(_)) {
            continue;
        }
        let Decl::Data(data) = declaration else {
            declarations.push(declaration.clone());
            blocks.push(None);
            expansions.push(None);
            refused.push(None);
            continue;
        };
        let name = data.name.clone();
        // A refusal refuses its uses, and a source line above the declaration may not name its block.
        match crate::data::expand(data, &spelled) {
            Ok(block) => {
                let generated: BTreeSet<Name> = block
                    .iter()
                    .filter_map(|declaration| declaration.name().map(ToOwned::to_owned))
                    .collect();
                for (earlier, held) in declarations.iter().enumerate() {
                    if refused[earlier].is_some() {
                        continue;
                    }
                    let mut named = BTreeSet::new();
                    collect_names(held, &mut named);
                    if let Some(introduced) = named.iter().find(|name| generated.contains(*name)) {
                        refused[earlier] = Some(format!(
                            "{introduced} comes before its declaration: `{data}` introduces it \
                             below this line"
                        ));
                    }
                }
                spelled.extend(generated);
                datatypes.push(data.clone());
                for (position, expanded) in block.into_iter().enumerate() {
                    declarations.push(expanded);
                    blocks.push((position == 0).then(|| name.clone()));
                    expansions.push(Some(name.clone()));
                    refused.push(None);
                }
            }
            Err(reason) => {
                let position = declarations.len();
                if let Ok(generated) = crate::data::names(data) {
                    withheld.extend(generated.into_iter().map(|name| (name, position)));
                }
                declarations.push(declaration.clone());
                blocks.push(Some(name));
                expansions.push(None);
                refused.push(Some(reason));
            }
        }
    }
    let names: Vec<Name> = declarations.iter().map(declaration_name).collect();
    let mut known: BTreeMap<Name, usize> = BTreeMap::new();
    for (position, name) in names.iter().enumerate() {
        known.entry(name.clone()).or_insert(position);
    }
    for (name, position) in withheld {
        known.entry(name).or_insert(position);
    }
    let uses: Vec<BTreeSet<usize>> = declarations
        .iter()
        .map(|declaration| {
            let mut named = BTreeSet::new();
            collect_names(declaration, &mut named);
            named
                .iter()
                .filter_map(|name| known.get(name).copied())
                .collect()
        })
        .collect();
    let kinds: Vec<Kind> = declarations
        .iter()
        .map(|declaration| match declaration {
            Decl::Def(_) => Kind::Def,
            Decl::Lemma(_) => Kind::Lemma,
            Decl::Symbol(_) | Decl::Predicate(_) => Kind::Symbol,
            Decl::Opaque(_) => Kind::Opaque,
            Decl::Data(_) => Kind::Data,
            Decl::Module(_) | Decl::Use(_) => Kind::Def,
        })
        .collect();
    let sequence = schedule(&uses, &names, &kinds, &mut refused);
    Order {
        declarations,
        blocks,
        expansions,
        names,
        kinds,
        uses,
        refused,
        sequence,
        datatypes,
    }
}

/// Dependency order, dropping every declaration that sits on a cycle.
fn schedule(
    uses: &[BTreeSet<usize>],
    names: &[Name],
    kinds: &[Kind],
    refused: &mut [Option<String>],
) -> Vec<usize> {
    let mut pending: BTreeSet<usize> = (0..uses.len()).collect();
    let mut order = Vec::new();
    loop {
        let ready: Vec<usize> = pending
            .iter()
            .copied()
            .filter(|index| uses[*index].iter().all(|used| !pending.contains(used)))
            .collect();
        if ready.is_empty() {
            break;
        }
        for index in ready {
            pending.remove(&index);
            order.push(index);
        }
    }
    for index in pending {
        refused[index] = Some(if uses[index].contains(&index) {
            match kinds[index] {
                Kind::Def => format!("{} mentions itself", names[index]),
                Kind::Lemma => format!("{} cites itself", names[index]),
                // A signature and a carrier hold no term, so neither depends on anything and cannot
                // be held back here.
                Kind::Symbol | Kind::Opaque | Kind::Data => {
                    unreachable!("a declaration with no body is never pending")
                }
            }
        } else if reaches(uses, index) {
            format!(
                "{} refers to itself through another declaration",
                names[index]
            )
        } else {
            format!(
                "{} depends on a declaration that refers to itself",
                names[index]
            )
        });
    }
    order
}

fn declaration_name(declaration: &Decl) -> String {
    match declaration {
        Decl::Def(def) => def.name.clone(),
        Decl::Lemma(lemma) => lemma.name.clone(),
        Decl::Symbol(symbol) => symbol.name.clone(),
        Decl::Predicate(predicate) => predicate.name.clone(),
        Decl::Opaque(opaque) => opaque.name.clone(),
        Decl::Data(data) => data.name.clone(),
        Decl::Module(name) => format!("mod {name}"),
        Decl::Use(path) => format!("use {path}"),
    }
}

/// Every name a declaration mentions, so the order can put a definition before its use.
fn collect_names(declaration: &Decl, named: &mut BTreeSet<Name>) {
    match declaration {
        Decl::Def(def) => match &def.body {
            Body::Formula(body) => collect_formula(body, named),
            Body::Term(term) => collect_term(term, named),
        },
        Decl::Lemma(lemma) => {
            for given in &lemma.given {
                collect_formula(&given.formula, named);
            }
            collect_formula(&lemma.prove, named);
            match &lemma.body {
                LemmaBody::Proof(proof) | LemmaBody::Both { proof, .. } => {
                    let cited = jumps(proof, named);
                    named.extend(cited);
                }
                LemmaBody::Import(_) | LemmaBody::Axiom => {}
            }
        }
        Decl::Symbol(_) | Decl::Predicate(_) | Decl::Opaque(_) | Decl::Module(_) | Decl::Use(_) => {
        }
        // The declaration names its constructors and itself; a field is the declared sort or a
        // parameter, which the declaration refuses otherwise, so it names no other declaration.
        Decl::Data(_) => {}
    }
}
fn jumps(proof: &ast::Proof, named: &mut BTreeSet<Name>) -> BTreeSet<Name> {
    let mut cited = BTreeSet::new();
    for local in &proof.locals {
        collect_names(&Decl::Def(local.clone()), named);
    }
    for step in &proof.steps {
        collect_formula(&step.statement, named);
        match &step.justification {
            Justification::Rule {
                terms, arguments, ..
            } => {
                for term in terms {
                    collect_term(term, named);
                }
                for argument in arguments {
                    collect_value(&argument.value, named);
                }
            }
            Justification::Cite {
                lemma, arguments, ..
            } => {
                cited.insert(lemma.clone());
                for argument in arguments {
                    collect_value(&argument.value, named);
                }
            }
            // An invoked step names premises by number and carries no term, so it names no name.
            Justification::Invoked { .. } => {}
            Justification::Block {
                blocks, arguments, ..
            } => {
                for argument in arguments {
                    collect_value(&argument.value, named);
                }
                for block in blocks {
                    cited.extend(jumps(block, named));
                }
            }
        }
    }
    cited
}

/// Every name the value of one schema argument mentions, so a name only an argument carries is a use
/// of the declaration it names.
fn collect_value(value: &Value, named: &mut BTreeSet<Name>) {
    match value {
        Value::Term(term) => collect_term(term, named),
        Value::Formula(formula) => collect_formula(formula, named),
    }
}

fn collect_formula(formula: &Formula, named: &mut BTreeSet<Name>) {
    match formula {
        Formula::Atom(Atom::Eq(a, b))
        | Formula::Atom(Atom::Lt(a, b))
        | Formula::Atom(Atom::In(a, b)) => {
            collect_term(a, named);
            collect_term(b, named);
        }
        Formula::Atom(Atom::Call(called, args)) => {
            named.insert(called.clone());
            for arg in args {
                collect_term(arg, named);
            }
        }
        Formula::Atom(Atom::Falsum) => {}
        Formula::Not(inner) => collect_formula(inner, named),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            collect_formula(a, named);
            collect_formula(b, named);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            collect_term(&bind.set, named);
            collect_formula(&bind.body, named);
        }
    }
}

fn collect_term(term: &Term, named: &mut BTreeSet<Name>) {
    match term {
        Term::Var(name) => {
            named.insert(name.clone());
        }
        Term::Call(called, args) => {
            named.insert(called.clone());
            for arg in args {
                collect_term(arg, named);
            }
        }
        Term::Apply(called, args) => {
            named.insert(called.clone());
            for arg in args {
                collect_term(arg, named);
            }
        }
        Term::Comprehend(bind) => {
            collect_term(&bind.set, named);
            collect_formula(&bind.body, named);
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => {
            collect_term(a, named);
            collect_term(b, named);
        }
        Term::Power(inner) => collect_term(inner, named),
        Term::PairSet(left, right) => {
            collect_term(left, named);
            collect_term(right, named);
        }
        Term::Pair(left, right) => {
            collect_term(left, named);
            collect_term(right, named);
        }
        Term::SUnion(inner) => collect_term(inner, named),
        Term::Cons(head, tail) | Term::Nth(head, tail) | Term::Append(head, tail) => {
            collect_term(head, named);
            collect_term(tail, named);
        }
        Term::Repeat(head, count) => {
            collect_term(head, named);
            collect_term(count, named);
        }
        Term::Gfold(carrier, op, identity, sequence) => {
            collect_term(carrier, named);
            collect_term(op, named);
            collect_term(identity, named);
            collect_term(sequence, named);
        }
        Term::Powers(carrier, op, identity, head, count) => {
            collect_term(carrier, named);
            collect_term(op, named);
            collect_term(identity, named);
            collect_term(head, named);
            collect_term(count, named);
        }
        Term::OfFn(count, index) => {
            collect_term(count, named);
            collect_term(&index.body, named);
        }
        Term::Filter(sequence, entry) => {
            collect_term(sequence, named);
            collect_formula(&entry.body, named);
        }
        Term::The(described) => collect_formula(&described.body, named),
        Term::Cond(condition, first, second) => {
            collect_formula(condition, named);
            collect_term(first, named);
            collect_term(second, named);
        }
        Term::Product(inner) | Term::Length(inner) => collect_term(inner, named),
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Seq(_)
        | Term::Nil => {}
    }
}

/// Whether the declaration reaches itself through the order it depends on.
fn reaches(uses: &[BTreeSet<usize>], start: usize) -> bool {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<usize> = uses[start].iter().copied().collect();
    while let Some(index) = stack.pop() {
        if index == start {
            return true;
        }
        if !seen.insert(index) {
            continue;
        }
        stack.extend(uses[index].iter().copied());
    }
    false
}
