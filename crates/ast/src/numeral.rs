//! The numeral reading of a declared data sort's index: a literal at a declared sort becomes that
//! sort's constructor chain, recognised structurally from its nullary and unary recursive
//! constructors and never from its name, and a numeral the index sort cannot read is refused.

use std::collections::BTreeMap;

use crate::Name;
use crate::decl::{
    Body, Data, Decl, Justification, LemmaBody, Param, Proof, SortName, Value, index_constructor,
    index_field_sort, same_index_sort,
};
use crate::formula::{Atom, Formula};
use crate::term::Term;

/// Rewrite every index numeral at a declared data sort into that sort's constructor chain, and
/// refuse a numeral the index sort cannot read; `Int` indices keep their literal, and a declared
/// sort reads a numeral only through its nullary and unary recursive constructors.
pub fn normalize_numeral_declaration(
    declaration: &mut Decl,
    containers: &BTreeMap<Name, Data>,
) -> Result<(), String> {
    match declaration {
        Decl::Data(data) => {
            for parameter in &mut data.value_params {
                convert_sort(&mut parameter.sort, containers)?;
            }
            for parameter in &mut data.indices {
                convert_sort(&mut parameter.sort, containers)?;
            }
            let index_sorts: BTreeMap<Name, SortName> = data
                .indices
                .iter()
                .map(|index| (index.name.clone(), index.sort.clone()))
                .collect();
            for constructor in &mut data.constructors {
                for constraint in &mut constructor.constraints {
                    if let Some(sort) = index_sorts.get(&constraint.name) {
                        let value = convert_index_term(&constraint.value, sort, containers)?;
                        constraint.set_value(value);
                    }
                }
                for field in &mut constructor.fields {
                    convert_sort(&mut field.sort, containers)?;
                }
            }
            Ok(())
        }
        Decl::Def(def) => {
            convert_params(&mut def.params, containers)?;
            if let Some(result) = &mut def.result {
                convert_sort(result, containers)?;
            }
            convert_body(&mut def.body, containers)
        }
        Decl::Lemma(lemma) => {
            convert_params(&mut lemma.params, containers)?;
            for given in &mut lemma.given {
                convert_formula(&mut given.formula, containers)?;
            }
            convert_formula(&mut lemma.prove, containers)?;
            match &mut lemma.body {
                LemmaBody::Proof(proof) | LemmaBody::Both { proof, .. } => {
                    convert_proof(proof, containers)?;
                }
                LemmaBody::Import(_) | LemmaBody::Axiom => {}
            }
            Ok(())
        }
        Decl::Symbol(symbol) => {
            for sort in &mut symbol.arguments {
                convert_sort(sort, containers)?;
            }
            convert_sort(&mut symbol.result, containers)
        }
        Decl::Predicate(predicate) => {
            for sort in &mut predicate.arguments {
                convert_sort(sort, containers)?;
            }
            Ok(())
        }
        Decl::Function(function) => {
            convert_params(&mut function.params, containers)?;
            if let Some(result) = &mut function.result {
                convert_sort(result, containers)?;
            }
            for arm in &mut function.arms {
                convert_body(&mut arm.body, containers)?;
            }
            Ok(())
        }
        Decl::Relation(relation) => {
            convert_params(&mut relation.params, containers)?;
            for clause in &mut relation.clauses {
                for (_, sort) in &mut clause.binders {
                    convert_sort(sort, containers)?;
                }
                for premise in &mut clause.premises {
                    convert_formula(premise, containers)?;
                }
                for argument in &mut clause.args {
                    convert_term(argument, containers)?;
                }
            }
            Ok(())
        }
        Decl::Quotient(quotient) => {
            convert_formula(&mut quotient.refl.statement, containers)?;
            convert_formula(&mut quotient.symm.statement, containers)?;
            convert_formula(&mut quotient.trans.statement, containers)
        }
        Decl::Alias(alias) => convert_sort(&mut alias.target, containers),
        Decl::Opaque(_) | Decl::Carrier(_) | Decl::Module(_) | Decl::Use(_) => Ok(()),
    }
}

fn convert_params(params: &mut [Param], containers: &BTreeMap<Name, Data>) -> Result<(), String> {
    for param in params {
        if let Param::Value {
            sort: Some(sort), ..
        } = param
        {
            convert_sort(sort, containers)?;
        }
    }
    Ok(())
}

fn convert_body(body: &mut Body, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
    match body {
        Body::Formula(formula) => convert_formula(formula, containers),
        Body::Term(term) => convert_term(term, containers),
    }
}

fn convert_sort(sort: &mut SortName, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => convert_sort(inner, containers),
        SortName::Product(left, right) => {
            convert_sort(left, containers)?;
            convert_sort(right, containers)
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                convert_sort(argument, containers)?;
            }
            Ok(())
        }
        SortName::Indexed(family, arguments, terms) => {
            for argument in arguments {
                convert_sort(argument, containers)?;
            }
            let Some(target) = containers.get(family) else {
                return Ok(());
            };
            let components: Vec<SortName> = target
                .value_params
                .iter()
                .chain(&target.indices)
                .map(|parameter| parameter.sort.clone())
                .collect();
            for (term, component) in terms.iter_mut().zip(&components) {
                *term = convert_index_term(term, component, containers)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// One index expression at its component's sort: a literal at a declared data sort becomes that
/// sort's constructor chain, while an `Int` literal and every other term stay as written.
fn convert_index_term(
    term: &Term,
    expected: &SortName,
    containers: &BTreeMap<Name, Data>,
) -> Result<Term, String> {
    if matches!(expected, SortName::Int) {
        return Ok(term.clone());
    }
    let Some(data) = declared_index_data(expected, containers) else {
        return Ok(term.clone());
    };
    match term {
        Term::Int(value) => {
            if *value < 0 {
                return Err(format!(
                    "{term} is a negative numeral at the index sort {expected}, and a numeral at \
                     {expected} is nonnegative"
                ));
            }
            let Some((zero, successor)) = data.numeral_reading() else {
                return Err(format!(
                    "{term} is a numeral at the index sort {expected}, and {expected} has no \
                     numeral form: a numeral at a declared sort reads its nullary and unary \
                     recursive constructors"
                ));
            };
            let mut held = data.applied(zero, Vec::new());
            for _ in 0..*value {
                held = data.applied(successor, vec![held]);
            }
            Ok(held)
        }
        Term::Call(name, arguments) => {
            let Some((owner, constructor)) = index_constructor(containers, name) else {
                return Ok(term.clone());
            };
            if !same_index_sort(expected, &SortName::Opaque(owner.name.clone()))
                || arguments.len() != constructor.fields.len()
            {
                return Ok(term.clone());
            }
            let mut converted = Vec::with_capacity(arguments.len());
            for (argument, field) in arguments.iter().zip(&constructor.fields) {
                let field_sort = index_field_sort(expected, owner, field, containers);
                converted.push(convert_index_term(argument, &field_sort, containers)?);
            }
            Ok(Term::Call(name.clone(), converted))
        }
        _ => Ok(term.clone()),
    }
}

fn declared_index_data<'a>(
    sort: &SortName,
    containers: &'a BTreeMap<Name, Data>,
) -> Option<&'a Data> {
    match sort {
        SortName::Opaque(name) | SortName::Applied(name, _) => containers
            .get(name)
            .filter(|data| !data.builtin() && !data.indexed() && data.value_params.is_empty()),
        _ => None,
    }
}

fn convert_formula(formula: &mut Formula, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
    match formula {
        Formula::Atom(atom) => match atom {
            Atom::Eq(left, right) | Atom::Lt(left, right) | Atom::In(left, right) => {
                convert_term(left, containers)?;
                convert_term(right, containers)
            }
            Atom::Call(_, arguments) => {
                for argument in arguments {
                    convert_term(argument, containers)?;
                }
                Ok(())
            }
            Atom::Falsum => Ok(()),
        },
        Formula::Not(inner) => convert_formula(inner, containers),
        Formula::And(left, right) | Formula::Or(left, right) | Formula::Imply(left, right) => {
            convert_formula(left, containers)?;
            convert_formula(right, containers)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            convert_term(&mut bind.set, containers)?;
            convert_formula(&mut bind.body, containers)
        }
        Formula::Let(bind) => {
            convert_term(&mut bind.value, containers)?;
            convert_formula(&mut bind.body, containers)
        }
    }
}

fn convert_term(term: &mut Term, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
    match term {
        Term::Call(name, arguments) => {
            if let Some(data) = containers.get(name)
                && data.parameterised()
                && arguments.len() == data.params.len() + data.term_arity()
            {
                let offset = data.params.len();
                let components: Vec<SortName> = data
                    .value_params
                    .iter()
                    .chain(&data.indices)
                    .map(|parameter| parameter.sort.clone())
                    .collect();
                for (position, component) in components.iter().enumerate() {
                    arguments[offset + position] =
                        convert_index_term(&arguments[offset + position], component, containers)?;
                }
            }
            for argument in arguments {
                convert_term(argument, containers)?;
            }
            Ok(())
        }
        Term::Apply(_, arguments) => {
            for argument in arguments {
                convert_term(argument, containers)?;
            }
            Ok(())
        }
        Term::Add(left, right)
        | Term::Mul(left, right)
        | Term::Sub(left, right)
        | Term::Union(left, right)
        | Term::Inter(left, right)
        | Term::PairSet(left, right)
        | Term::Pair(left, right)
        | Term::Cons(left, right)
        | Term::Append(left, right)
        | Term::Repeat(left, right) => {
            convert_term(left, containers)?;
            convert_term(right, containers)
        }
        Term::Nth(left, right, fallback) => {
            convert_term(left, containers)?;
            convert_term(right, containers)?;
            convert_term(fallback, containers)
        }
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => convert_term(inner, containers),
        Term::Seq(sort) => convert_sort(sort, containers),
        Term::Gfold(a, b, c, d) => {
            for part in [a, b, c, d] {
                convert_term(part, containers)?;
            }
            Ok(())
        }
        Term::Powers(a, b, c, d, e) => {
            for part in [a, b, c, d, e] {
                convert_term(part, containers)?;
            }
            Ok(())
        }
        Term::OfFn(count, index) => {
            convert_term(count, containers)?;
            convert_term(&mut index.body, containers)
        }
        Term::Filter(sequence, entry) => {
            convert_term(sequence, containers)?;
            convert_formula(&mut entry.body, containers)
        }
        Term::The(described, fallback) => {
            convert_formula(&mut described.body, containers)?;
            convert_term(fallback, containers)
        }
        Term::Cond(condition, first, second) => {
            convert_formula(condition, containers)?;
            convert_term(first, containers)?;
            convert_term(second, containers)
        }
        Term::Fold(sequence, identity, bind) => {
            convert_term(sequence, containers)?;
            convert_term(identity, containers)?;
            convert_term(&mut bind.body, containers)
        }
        Term::Match(scrutinee, arms) => {
            convert_term(scrutinee, containers)?;
            for arm in arms {
                convert_term(&mut arm.term, containers)?;
            }
            Ok(())
        }
        Term::Let(bind) => {
            convert_term(&mut bind.value, containers)?;
            convert_term(&mut bind.body, containers)
        }
        Term::Comprehend(bind) => {
            convert_term(&mut bind.set, containers)?;
            convert_formula(&mut bind.body, containers)
        }
        _ => Ok(()),
    }
}

fn convert_proof(proof: &mut Proof, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
    for local in &mut proof.locals {
        convert_params(&mut local.params, containers)?;
        if let Some(result) = &mut local.result {
            convert_sort(result, containers)?;
        }
        convert_body(&mut local.body, containers)?;
    }
    for step in &mut proof.steps {
        convert_formula(&mut step.statement, containers)?;
        match &mut step.justification {
            Justification::Rule {
                terms, arguments, ..
            } => {
                for term in terms {
                    convert_term(term, containers)?;
                }
                for argument in arguments {
                    match &mut argument.value {
                        Value::Term(term) => convert_term(term, containers)?,
                        Value::Formula(formula) => convert_formula(formula, containers)?,
                    }
                }
            }
            Justification::Cite { arguments, .. } => {
                for argument in arguments {
                    match &mut argument.value {
                        Value::Term(term) => convert_term(term, containers)?,
                        Value::Formula(formula) => convert_formula(formula, containers)?,
                    }
                }
            }
            Justification::Block {
                blocks, arguments, ..
            } => {
                for argument in arguments {
                    match &mut argument.value {
                        Value::Term(term) => convert_term(term, containers)?,
                        Value::Formula(formula) => convert_formula(formula, containers)?,
                    }
                }
                for block in blocks {
                    convert_proof(block, containers)?;
                }
            }
            Justification::Invoked { .. } => {}
        }
    }
    Ok(())
}
