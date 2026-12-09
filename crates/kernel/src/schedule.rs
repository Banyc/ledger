//! The order a file's declarations take: a use site may come before what it uses, and only a
//! declaration that reaches itself is refused for the order. One authority, because Lean has no
//! forward reference, so a certificate writes the file in the order the replay checks it.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Atom, Body, Decl, Formula, Justification, LemmaBody, Name, Term, Value};

/// Which declaration a report is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Def,
    Lemma,
    Symbol,
    Opaque,
    /// A `data` declaration: checked by being expanded, never by being replayed.
    Data,
}

/// A file's declarations, ordered: the replay's view of what to check, and the certificate's view of
/// what to write first.
pub struct Order {
    pub declarations: Vec<usize>,
    pub names: Vec<Name>,
    pub kinds: Vec<Kind>,
    pub uses: Vec<BTreeSet<usize>>,
    pub refused: Vec<Option<String>>,
    pub sequence: Vec<usize>,
}

/// Order a file's declarations by what each one names, and refuse the ones that sit on a cycle.
/// `mod` and `use` are not replayed, so they are not here; everything else is.
pub fn build(file: &[Decl]) -> Order {
    let indices: Vec<usize> = file
        .iter()
        .enumerate()
        .filter(|(_, declaration)| {
            matches!(
                declaration,
                Decl::Def(_)
                    | Decl::Lemma(_)
                    | Decl::Symbol(_)
                    | Decl::Predicate(_)
                    | Decl::Opaque(_)
                    | Decl::Data(_)
            )
        })
        .map(|(index, _)| index)
        .collect();
    let names: Vec<Name> = indices
        .iter()
        .map(|index| declaration_name(&file[*index]))
        .collect();
    let mut known: BTreeMap<Name, usize> = names
        .iter()
        .enumerate()
        .map(|(position, name)| (name.clone(), position))
        .collect();
    let mut refused = vec![None; indices.len()];
    let mut spelled: BTreeSet<Name> = names.iter().cloned().collect();
    for (position, index) in indices.iter().enumerate() {
        let Decl::Data(data) = &file[*index] else {
            continue;
        };
        let generated = match crate::data::names(data) {
            Ok(generated) => generated,
            Err(reason) => {
                refused[position] = Some(reason);
                continue;
            }
        };
        // A use of a generated name depends on this declaration, so a refusal refuses its uses.
        let emitted = crate::data::expand(data, &spelled);
        refused[position] = emitted.as_ref().err().cloned();
        for name in generated {
            known.entry(name.clone()).or_insert(position);
            if emitted.is_ok() {
                spelled.insert(name);
            }
        }
    }
    let uses: Vec<BTreeSet<usize>> = indices
        .iter()
        .map(|index| {
            let mut named = BTreeSet::new();
            collect_names(&file[*index], &mut named);
            named
                .iter()
                .filter_map(|name| known.get(name).copied())
                .collect()
        })
        .collect();
    let kinds: Vec<Kind> = indices
        .iter()
        .map(|index| match &file[*index] {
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
        declarations: indices,
        names,
        kinds,
        uses,
        refused,
        sequence,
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
        // The declaration names its constructors and itself; a field is a position, not a name, so
        // nothing it holds is a declaration the order must place.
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
