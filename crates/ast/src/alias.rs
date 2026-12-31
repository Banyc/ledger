//! Sort aliases: `sort V0(A) = Vec(A, Nat_zero)`. An alias expands at its arguments in every sort
//! position before the kernel checks anything, and the emission writes the expansion. A cyclic
//! alias, a use at the wrong parameter count, and a right-hand side naming no sort are refused.

use std::collections::{BTreeMap, BTreeSet};

use crate::decl::{Body, Decl, Field, SortAlias, SortName};
use crate::formula::{Atom, Formula};
use crate::term::Term;

/// Expand every alias use in a declaration list, returning the refusal of each declaration that
/// names an alias it cannot expand. The alias declarations keep their expanded targets; the caller
/// normalizes indexed shapes and calls `validate_targets` for a right-hand side naming no sort.
pub fn expand(declarations: &mut [Decl], external: &[&Decl]) -> Vec<Option<String>> {
    let mut aliases: BTreeMap<String, SortAlias> = BTreeMap::new();
    for declaration in declarations.iter().chain(external.iter().copied()) {
        if let Decl::Alias(alias) = declaration {
            aliases.insert(alias.name.clone(), alias.clone());
        }
    }
    let mut targets: BTreeMap<String, Result<SortName, String>> = BTreeMap::new();
    for (name, alias) in &aliases {
        let mut stack = vec![name.clone()];
        let bound: BTreeSet<String> = alias.params.iter().cloned().collect();
        let result = expand_raw(&alias.target, &aliases, &mut stack, &bound);
        targets.insert(name.clone(), result);
    }
    let mut errors = vec![None; declarations.len()];
    for (index, declaration) in declarations.iter_mut().enumerate() {
        if let Decl::Alias(alias) = declaration {
            match targets.get(&alias.name) {
                Some(Ok(target)) => alias.target = target.clone(),
                Some(Err(reason)) => errors[index] = Some(reason.clone()),
                None => {}
            }
            continue;
        }
        let mut result = Ok(());
        visit_declaration(declaration, &mut |sort| {
            if result.is_err() {
                return;
            }
            match expand_final(sort, &aliases, &targets) {
                Ok(expanded) => *sort = expanded,
                Err(reason) => result = Err(reason),
            }
        });
        if let Err(reason) = result {
            errors[index] = Some(reason);
        }
    }
    errors
}

/// Refuse an alias whose right-hand side, after expansion and indexed normalization, names a
/// constructor's term or no sort at all. A name the target writes must be a built-in sort, an
/// alias parameter, or a sort this file or an imported declaration declares.
pub fn validate_targets(
    declarations: &mut [Decl],
    external: &[&Decl],
    errors: &mut [Option<String>],
) {
    let mut known: BTreeSet<String> = BTreeSet::new();
    let mut constructors: BTreeSet<String> = BTreeSet::new();
    for declaration in declarations.iter().chain(external.iter().copied()) {
        match declaration {
            Decl::Data(data) => {
                known.insert(data.name.clone());
                known.extend(data.params.iter().cloned());
                for constructor in &data.constructors {
                    constructors.insert(data.term_name(constructor));
                }
            }
            Decl::Quotient(quotient) => {
                known.insert(quotient.name.clone());
            }
            Decl::Opaque(opaque) => {
                known.insert(opaque.name.clone());
            }
            Decl::Carrier(carrier) => {
                known.insert(carrier.name.clone());
            }
            Decl::Alias(alias) => {
                known.insert(alias.name.clone());
            }
            _ => {}
        }
    }
    for (index, declaration) in declarations.iter_mut().enumerate() {
        if errors[index].is_some() {
            continue;
        }
        let Decl::Alias(alias) = declaration else {
            continue;
        };
        let bound: BTreeSet<String> = alias.params.iter().cloned().collect();
        let mut bad = None;
        if let Some(name) = invalid_sort(&alias.target, &known, &bound) {
            bad = Some(name);
        }
        if let Some(name) = bad {
            errors[index] = Some(if constructors.contains(&name) {
                format!(
                    "sort {}'s right-hand side is {}, and {name} is a constructor's term, not a sort",
                    alias.name, alias.target
                )
            } else {
                format!(
                    "sort {}'s right-hand side is {}, and no sort is declared by {name}: an alias \
                     names a sort",
                    alias.name, alias.target
                )
            });
        }
    }
}

fn invalid_sort(
    sort: &SortName,
    known: &BTreeSet<String>,
    bound: &BTreeSet<String>,
) -> Option<String> {
    match sort {
        SortName::Opaque(name) => {
            if bound.contains(name) || known.contains(name) {
                None
            } else {
                Some(name.clone())
            }
        }
        SortName::Applied(name, arguments) | SortName::Indexed(name, arguments, _) => {
            if !bound.contains(name) && !known.contains(name) {
                return Some(name.clone());
            }
            arguments
                .iter()
                .find_map(|argument| invalid_sort(argument, known, bound))
        }
        SortName::Seq(inner) | SortName::Set(inner) => invalid_sort(inner, known, bound),
        SortName::Product(left, right) => {
            invalid_sort(left, known, bound).or_else(|| invalid_sort(right, known, bound))
        }
        SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => None,
    }
}

fn expand_raw(
    sort: &SortName,
    aliases: &BTreeMap<String, SortAlias>,
    stack: &mut Vec<String>,
    bound: &BTreeSet<String>,
) -> Result<SortName, String> {
    match sort {
        SortName::Opaque(name) => {
            if bound.contains(name) {
                return Ok(sort.clone());
            }
            let Some(alias) = aliases.get(name) else {
                return Ok(sort.clone());
            };
            if !alias.params.is_empty() {
                return Err(format!(
                    "{name} takes {} parameter(s), and this use supplies 0",
                    alias.params.len()
                ));
            }
            if stack.contains(name) {
                stack.push(name.clone());
                return Err(format!(
                    "sort {} is cyclic: {}",
                    stack[0],
                    stack.join(" -> ")
                ));
            }
            stack.push(name.clone());
            let inner: BTreeSet<String> = alias.params.iter().cloned().collect();
            let result = expand_raw(&alias.target, aliases, stack, &inner);
            stack.pop();
            result
        }
        SortName::Applied(name, arguments) => {
            let mut expanded = Vec::with_capacity(arguments.len());
            for argument in arguments {
                expanded.push(expand_raw(argument, aliases, stack, bound)?);
            }
            if bound.contains(name) {
                return Ok(SortName::Applied(name.clone(), expanded));
            }
            let Some(alias) = aliases.get(name) else {
                return Ok(SortName::Applied(name.clone(), expanded));
            };
            if expanded.len() != alias.params.len() {
                return Err(format!(
                    "{name} takes {} parameter(s), and this use supplies {}",
                    alias.params.len(),
                    expanded.len()
                ));
            }
            if stack.contains(name) {
                stack.push(name.clone());
                return Err(format!(
                    "sort {} is cyclic: {}",
                    stack[0],
                    stack.join(" -> ")
                ));
            }
            stack.push(name.clone());
            let inner: BTreeSet<String> = alias.params.iter().cloned().collect();
            let target = expand_raw(&alias.target, aliases, stack, &inner)?;
            stack.pop();
            Ok(substitute(&target, &alias.params, &expanded))
        }
        SortName::Indexed(name, arguments, terms) => {
            if let Some(alias) = aliases.get(name) {
                return Err(format!(
                    "{name} takes {} parameter(s), and this use supplies {}",
                    alias.params.len(),
                    arguments.len() + terms.len()
                ));
            }
            let mut expanded = Vec::with_capacity(arguments.len());
            for argument in arguments {
                expanded.push(expand_raw(argument, aliases, stack, bound)?);
            }
            let mut held_terms = terms.clone();
            for term in &mut held_terms {
                expand_term(term, aliases, stack, bound)?;
            }
            Ok(SortName::Indexed(name.clone(), expanded, held_terms))
        }
        SortName::Seq(inner) => Ok(SortName::Seq(Box::new(expand_raw(
            inner, aliases, stack, bound,
        )?))),
        SortName::Set(inner) => Ok(SortName::Set(Box::new(expand_raw(
            inner, aliases, stack, bound,
        )?))),
        SortName::Product(left, right) => Ok(SortName::Product(
            Box::new(expand_raw(left, aliases, stack, bound)?),
            Box::new(expand_raw(right, aliases, stack, bound)?),
        )),
        _ => Ok(sort.clone()),
    }
}

fn expand_final(
    sort: &SortName,
    aliases: &BTreeMap<String, SortAlias>,
    targets: &BTreeMap<String, Result<SortName, String>>,
) -> Result<SortName, String> {
    match sort {
        SortName::Opaque(name) => {
            let Some(alias) = aliases.get(name) else {
                return Ok(sort.clone());
            };
            if !alias.params.is_empty() {
                return Err(format!(
                    "{name} takes {} parameter(s), and this use supplies 0",
                    alias.params.len()
                ));
            }
            let target = targets
                .get(name)
                .ok_or_else(|| format!("{name} is an alias with no expansion"))?
                .clone()?;
            Ok(target)
        }
        SortName::Applied(name, arguments) => {
            let mut expanded = Vec::with_capacity(arguments.len());
            for argument in arguments {
                expanded.push(expand_final(argument, aliases, targets)?);
            }
            let Some(alias) = aliases.get(name) else {
                return Ok(SortName::Applied(name.clone(), expanded));
            };
            if expanded.len() != alias.params.len() {
                return Err(format!(
                    "{name} takes {} parameter(s), and this use supplies {}",
                    alias.params.len(),
                    expanded.len()
                ));
            }
            let target = targets
                .get(name)
                .ok_or_else(|| format!("{name} is an alias with no expansion"))?
                .clone()?;
            Ok(substitute(&target, &alias.params, &expanded))
        }
        SortName::Indexed(name, arguments, terms) => {
            if let Some(alias) = aliases.get(name) {
                return Err(format!(
                    "{name} takes {} parameter(s), and this use supplies {}",
                    alias.params.len(),
                    arguments.len() + terms.len()
                ));
            }
            let mut expanded = Vec::with_capacity(arguments.len());
            for argument in arguments {
                expanded.push(expand_final(argument, aliases, targets)?);
            }
            let mut held_terms = terms.clone();
            for term in &mut held_terms {
                expand_final_term(term, aliases, targets)?;
            }
            Ok(SortName::Indexed(name.clone(), expanded, held_terms))
        }
        SortName::Seq(inner) => Ok(SortName::Seq(Box::new(expand_final(
            inner, aliases, targets,
        )?))),
        SortName::Set(inner) => Ok(SortName::Set(Box::new(expand_final(
            inner, aliases, targets,
        )?))),
        SortName::Product(left, right) => Ok(SortName::Product(
            Box::new(expand_final(left, aliases, targets)?),
            Box::new(expand_final(right, aliases, targets)?),
        )),
        _ => Ok(sort.clone()),
    }
}

fn substitute(sort: &SortName, params: &[String], args: &[SortName]) -> SortName {
    let replace = |name: &str| -> Option<SortName> {
        params
            .iter()
            .position(|param| param == name)
            .and_then(|position| args.get(position).cloned())
    };
    match sort {
        SortName::Opaque(name) => replace(name).unwrap_or_else(|| sort.clone()),
        SortName::Applied(name, arguments) => {
            if let Some(base) = replace(name) {
                return base;
            }
            SortName::Applied(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| substitute(argument, params, args))
                    .collect(),
            )
        }
        SortName::Indexed(name, arguments, terms) => SortName::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute(argument, params, args))
                .collect(),
            terms
                .iter()
                .map(|term| substitute_term(term, params, args))
                .collect(),
        ),
        SortName::Seq(inner) => SortName::Seq(Box::new(substitute(inner, params, args))),
        SortName::Set(inner) => SortName::Set(Box::new(substitute(inner, params, args))),
        SortName::Product(left, right) => SortName::Product(
            Box::new(substitute(left, params, args)),
            Box::new(substitute(right, params, args)),
        ),
        _ => sort.clone(),
    }
}

fn substitute_term(term: &Term, params: &[String], args: &[SortName]) -> Term {
    let mut held = term.clone();
    walk_term_sorts(&mut held, &mut |sort| {
        *sort = substitute(sort, params, args);
    });
    held
}

fn expand_term(
    term: &mut Term,
    aliases: &BTreeMap<String, SortAlias>,
    stack: &mut Vec<String>,
    bound: &BTreeSet<String>,
) -> Result<(), String> {
    let mut result = Ok(());
    walk_term_sorts(term, &mut |sort| {
        if result.is_err() {
            return;
        }
        match expand_raw(sort, aliases, stack, bound) {
            Ok(expanded) => *sort = expanded,
            Err(reason) => result = Err(reason),
        }
    });
    result
}

fn expand_final_term(
    term: &mut Term,
    aliases: &BTreeMap<String, SortAlias>,
    targets: &BTreeMap<String, Result<SortName, String>>,
) -> Result<(), String> {
    let mut result = Ok(());
    walk_term_sorts(term, &mut |sort| {
        if result.is_err() {
            return;
        }
        match expand_final(sort, aliases, targets) {
            Ok(expanded) => *sort = expanded,
            Err(reason) => result = Err(reason),
        }
    });
    result
}

fn walk_sort_sorts(sort: &mut SortName, visit: &mut dyn FnMut(&mut SortName)) {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => {
            visit(inner);
            walk_sort_sorts(inner, visit);
        }
        SortName::Product(left, right) => {
            visit(left);
            walk_sort_sorts(left, visit);
            visit(right);
            walk_sort_sorts(right, visit);
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                visit(argument);
                walk_sort_sorts(argument, visit);
            }
        }
        SortName::Indexed(_, arguments, terms) => {
            for argument in arguments {
                visit(argument);
                walk_sort_sorts(argument, visit);
            }
            for term in terms {
                walk_term_sorts(term, visit);
            }
        }
        _ => {}
    }
}

fn walk_term_sorts(term: &mut Term, visit: &mut dyn FnMut(&mut SortName)) {
    match term {
        Term::Seq(sort) => {
            visit(sort);
            walk_sort_sorts(sort, visit);
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for argument in args {
                walk_term_sorts(argument, visit);
            }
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
            walk_term_sorts(left, visit);
            walk_term_sorts(right, visit);
        }
        Term::Nth(left, right, fallback) => {
            walk_term_sorts(left, visit);
            walk_term_sorts(right, visit);
            walk_term_sorts(fallback, visit);
        }
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => walk_term_sorts(inner, visit),
        Term::Gfold(a, b, c, d) => {
            walk_term_sorts(a, visit);
            walk_term_sorts(b, visit);
            walk_term_sorts(c, visit);
            walk_term_sorts(d, visit);
        }
        Term::Powers(a, b, c, d, e) => {
            walk_term_sorts(a, visit);
            walk_term_sorts(b, visit);
            walk_term_sorts(c, visit);
            walk_term_sorts(d, visit);
            walk_term_sorts(e, visit);
        }
        Term::OfFn(count, index) => {
            walk_term_sorts(count, visit);
            walk_term_sorts(&mut index.body, visit);
        }
        Term::Filter(sequence, entry) => {
            walk_term_sorts(sequence, visit);
            walk_formula_sorts(&mut entry.body, visit);
        }
        Term::The(described, fallback) => {
            walk_formula_sorts(&mut described.body, visit);
            walk_term_sorts(fallback, visit);
        }
        Term::Cond(condition, first, second) => {
            walk_formula_sorts(condition, visit);
            walk_term_sorts(first, visit);
            walk_term_sorts(second, visit);
        }
        Term::Fold(sequence, identity, bind) => {
            walk_term_sorts(sequence, visit);
            walk_term_sorts(identity, visit);
            walk_term_sorts(&mut bind.body, visit);
        }
        Term::Match(scrutinee, arms) => {
            walk_term_sorts(scrutinee, visit);
            for arm in arms {
                walk_term_sorts(&mut arm.term, visit);
            }
        }
        Term::Let(bind) => {
            walk_term_sorts(&mut bind.value, visit);
            walk_term_sorts(&mut bind.body, visit);
        }
        Term::Comprehend(bind) => {
            walk_term_sorts(&mut bind.set, visit);
            walk_formula_sorts(&mut bind.body, visit);
        }
        _ => {}
    }
}

fn walk_formula_sorts(formula: &mut Formula, visit: &mut dyn FnMut(&mut SortName)) {
    match formula {
        Formula::Atom(atom) => match atom {
            Atom::Eq(left, right) | Atom::Lt(left, right) | Atom::In(left, right) => {
                walk_term_sorts(left, visit);
                walk_term_sorts(right, visit);
            }
            Atom::Call(_, args) => {
                for argument in args {
                    walk_term_sorts(argument, visit);
                }
            }
            Atom::Falsum => {}
        },
        Formula::Not(inner) => walk_formula_sorts(inner, visit),
        Formula::And(left, right) | Formula::Or(left, right) | Formula::Imply(left, right) => {
            walk_formula_sorts(left, visit);
            walk_formula_sorts(right, visit);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            walk_term_sorts(&mut bind.set, visit);
            walk_formula_sorts(&mut bind.body, visit);
        }
        Formula::Let(bind) => {
            walk_term_sorts(&mut bind.value, visit);
            walk_formula_sorts(&mut bind.body, visit);
        }
    }
}

fn visit_sort(sort: &mut SortName, visit: &mut dyn FnMut(&mut SortName)) {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => visit_sort(inner, visit),
        SortName::Product(left, right) => {
            visit_sort(left, visit);
            visit_sort(right, visit);
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                visit_sort(argument, visit);
            }
        }
        SortName::Indexed(_, arguments, terms) => {
            for argument in arguments {
                visit_sort(argument, visit);
            }
            for term in terms {
                walk_term_sorts(term, &mut |sort| visit_sort(sort, visit));
            }
        }
        _ => {}
    }
    visit(sort);
}

fn visit_param(param: &mut crate::Param, visit: &mut dyn FnMut(&mut SortName)) {
    if let crate::Param::Value {
        sort: Some(sort), ..
    } = param
    {
        visit_sort(sort, visit);
    }
}

fn visit_body(body: &mut Body, visit: &mut dyn FnMut(&mut SortName)) {
    match body {
        Body::Formula(formula) => visit_formula(formula, visit),
        Body::Term(term) => visit_term(term, visit),
    }
}

fn visit_formula(formula: &mut Formula, visit: &mut dyn FnMut(&mut SortName)) {
    let _ = visit;
    walk_formula_sorts_with_from(formula, visit);
}

fn walk_formula_sorts_with_from(formula: &mut Formula, visit: &mut dyn FnMut(&mut SortName)) {
    let _ = visit;
    walk_formula_sorts(formula, &mut |sort| visit_sort(sort, visit));
}

fn visit_term(term: &mut Term, visit: &mut dyn FnMut(&mut SortName)) {
    walk_term_sorts(term, &mut |sort| visit_sort(sort, visit));
}

fn visit_proof(proof: &mut crate::Proof, visit: &mut dyn FnMut(&mut SortName)) {
    for local in &mut proof.locals {
        for param in &mut local.params {
            visit_param(param, visit);
        }
        if let Some(result) = &mut local.result {
            visit_sort(result, visit);
        }
        visit_body(&mut local.body, visit);
    }
    for step in &mut proof.steps {
        visit_formula(&mut step.statement, visit);
        let visit_value =
            |value: &mut crate::Value, visit: &mut dyn FnMut(&mut SortName)| match value {
                crate::Value::Term(term) => visit_term(term, visit),
                crate::Value::Formula(formula) => visit_formula(formula, visit),
            };
        match &mut step.justification {
            crate::Justification::Rule {
                terms, arguments, ..
            } => {
                for term in terms {
                    visit_term(term, visit);
                }
                for argument in arguments {
                    visit_value(&mut argument.value, visit);
                }
            }
            crate::Justification::Cite { arguments, .. } => {
                for argument in arguments {
                    visit_value(&mut argument.value, visit);
                }
            }
            crate::Justification::Block {
                blocks, arguments, ..
            } => {
                for argument in arguments {
                    visit_value(&mut argument.value, visit);
                }
                for block in blocks {
                    visit_proof(block, visit);
                }
            }
            crate::Justification::Invoked { .. } => {}
        }
    }
}

fn visit_declaration(declaration: &mut Decl, visit: &mut dyn FnMut(&mut SortName)) {
    match declaration {
        Decl::Def(def) => {
            for param in &mut def.params {
                visit_param(param, visit);
            }
            if let Some(result) = &mut def.result {
                visit_sort(result, visit);
            }
            visit_body(&mut def.body, visit);
        }
        Decl::Lemma(lemma) => {
            for param in &mut lemma.params {
                visit_param(param, visit);
            }
            for given in &mut lemma.given {
                visit_formula(&mut given.formula, visit);
            }
            visit_formula(&mut lemma.prove, visit);
            match &mut lemma.body {
                crate::LemmaBody::Proof(proof) | crate::LemmaBody::Both { proof, .. } => {
                    visit_proof(proof, visit);
                }
                _ => {}
            }
        }
        Decl::Symbol(symbol) => {
            for sort in &mut symbol.arguments {
                visit_sort(sort, visit);
            }
            visit_sort(&mut symbol.result, visit);
        }
        Decl::Predicate(predicate) => {
            for sort in &mut predicate.arguments {
                visit_sort(sort, visit);
            }
        }
        Decl::Data(data) => {
            for parameter in data.value_params.iter_mut().chain(&mut data.indices) {
                visit_sort(&mut parameter.sort, visit);
            }
            for constructor in &mut data.constructors {
                for constraint in &mut constructor.constraints {
                    visit_term(&mut constraint.value, visit);
                }
                for field in &mut constructor.fields {
                    if !field.arguments.is_empty()
                        && let SortName::Opaque(name) = &field.sort
                    {
                        let original = SortName::Applied(
                            name.clone(),
                            field
                                .arguments
                                .iter()
                                .cloned()
                                .map(SortName::Opaque)
                                .collect(),
                        );
                        let mut applied = original.clone();
                        visit_sort(&mut applied, visit);
                        if applied != original {
                            *field = Field {
                                sort: applied,
                                arguments: Vec::new(),
                                name: field.name.clone(),
                                index_var: field.index_var.clone(),
                            };
                        }
                    } else {
                        visit_sort(&mut field.sort, visit);
                    }
                }
            }
        }
        Decl::Function(function) => {
            for param in &mut function.params {
                visit_param(param, visit);
            }
            if let Some(result) = &mut function.result {
                visit_sort(result, visit);
            }
            for arm in &mut function.arms {
                visit_body(&mut arm.body, visit);
            }
        }
        Decl::Relation(relation) => {
            for param in &mut relation.params {
                visit_param(param, visit);
            }
            for clause in &mut relation.clauses {
                for (_, sort) in &mut clause.binders {
                    visit_sort(sort, visit);
                }
                for premise in &mut clause.premises {
                    visit_formula(premise, visit);
                }
                for argument in &mut clause.args {
                    visit_term(argument, visit);
                }
            }
        }
        Decl::Quotient(quotient) => {
            for parameter in &mut quotient.value_params {
                visit_sort(&mut parameter.sort, visit);
            }
            visit_sort(&mut quotient.base, visit);
            visit_formula(&mut quotient.refl.statement, visit);
            visit_formula(&mut quotient.symm.statement, visit);
            visit_formula(&mut quotient.trans.statement, visit);
            if let Some(canon) = &mut quotient.canon {
                visit_formula(&mut canon.exists.statement, visit);
                visit_formula(&mut canon.unique.statement, visit);
            }
        }
        Decl::Alias(alias) => visit_sort(&mut alias.target, visit),
        Decl::Opaque(_) | Decl::Carrier(_) | Decl::Module(_) | Decl::Use(_) => {}
    }
}
