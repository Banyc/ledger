//! The order a file's declarations take: a use site may come before what it uses, a source line may
//! not name a generated name above the declaration that writes it, and only a declaration that
//! reaches itself is refused. One authority, because Lean has no forward reference either.

use std::collections::{BTreeMap, BTreeSet};

use ast::{
    Atom, Body, Constructor, Data, Decl, Def, Field, Formula, Function, Justification, LemmaBody,
    Name, Param, SortName, Term, Value, decl::Pattern,
};

use crate::quotient::QuotientInfo;

/// Which declaration a report is about: a `data` line's sort and constructors, a definition's
/// equations, a relation's clauses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Def,
    Lemma,
    Symbol,
    Opaque,
    Carrier,
    Alias,
    Data,
    /// A definition by structural recursion: its equations.
    Function,
    Relation,
    Quotient,
}

/// A file's declarations as the replay sees them.
pub struct Order {
    pub declarations: Vec<Decl>,
    pub names: Vec<Name>,
    pub kinds: Vec<Kind>,
    pub uses: Vec<BTreeSet<usize>>,
    pub refused: Vec<Option<String>>,
    pub sequence: Vec<usize>,
    pub datatypes: Vec<Data>,
    /// Groups of mutually referencing declarations by declaration position: data, definitions,
    /// relations.
    pub data_groups: Vec<Vec<usize>>,
    pub function_groups: Vec<Vec<usize>>,
    pub relation_groups: Vec<Vec<usize>>,
}

/// Order a file's declarations by what each one names, refusing the ones that sit on a cycle.
pub fn build(file: &[Decl]) -> Order {
    build_with(file, &[])
}

/// `build`, with the sorts the file's `use` lines reach: a field's sort may name one of theirs.
pub fn build_with(file: &[Decl], external: &[&Decl]) -> Order {
    let mut declarations: Vec<Decl> = file
        .iter()
        .filter(|declaration| !matches!(declaration, Decl::Module(_) | Decl::Use(_)))
        .cloned()
        .collect();
    let mut alias_errors = ast::alias::expand(&mut declarations, external);
    ast::normalize_indexed(&mut declarations);
    ast::alias::validate_targets(&mut declarations, external, &mut alias_errors);
    let raw_data: BTreeMap<Name, Data> = declarations
        .iter()
        .chain(external.iter().copied())
        .filter_map(|declaration| match declaration {
            Decl::Data(data) => Some((data.name.clone(), data.clone())),
            _ => None,
        })
        .collect();
    let mut numeral_errors: Vec<Option<String>> = Vec::with_capacity(declarations.len());
    for declaration in &mut declarations {
        numeral_errors
            .push(ast::numeral::normalize_numeral_declaration(declaration, &raw_data).err());
    }
    let normalizer = IndexNormalizer::new(&declarations, external, &raw_data);
    for declaration in &mut declarations {
        normalizer.normalize_declaration(declaration);
    }
    let mut declared_data = raw_data;
    for data in declared_data.values_mut() {
        normalizer.normalize_data(data);
    }
    for declaration in &declarations {
        if let Decl::Data(data) = declaration {
            declared_data.insert(data.name.clone(), data.clone());
        }
    }
    resolve_arm_patterns(&mut declarations, &declared_data);
    let data_groups = mutual_data_groups(&declarations);
    let mut data_parameter_refusals: BTreeMap<usize, String> = BTreeMap::new();
    for group in &data_groups {
        if group.len() < 2 {
            continue;
        }
        let Decl::Data(first) = &declarations[group[0]] else {
            continue;
        };
        for &other_position in &group[1..] {
            let Decl::Data(other) = &declarations[other_position] else {
                continue;
            };
            let same = first.params == other.params
                && first.value_params.len() == other.value_params.len()
                && first
                    .value_params
                    .iter()
                    .zip(&other.value_params)
                    .all(|(left, right)| left.name == right.name && left.sort == right.sort);
            if !same {
                let reason = format!(
                    "{} and {} state different parameter lists, and a mutual data block states one \
                     parameter list",
                    first.name, other.name
                );
                for member in group {
                    data_parameter_refusals.insert(*member, reason.clone());
                }
                break;
            }
        }
    }
    let mut carriers: BTreeSet<Name> = BTreeSet::new();
    for declaration in declarations.iter().chain(external.iter().copied()) {
        match declaration {
            Decl::Opaque(opaque) => {
                carriers.insert(opaque.name.clone());
            }
            Decl::Carrier(carrier) => {
                carriers.insert(carrier.name.clone());
            }
            Decl::Quotient(quotient) => {
                carriers.insert(quotient.name.clone());
            }
            _ => {}
        }
    }
    let quotients: BTreeMap<Name, (usize, usize)> = declarations
        .iter()
        .chain(external.iter().copied())
        .filter_map(|declaration| match declaration {
            Decl::Quotient(quotient) => Some((
                quotient.name.clone(),
                (quotient.params.len(), quotient.value_params.len()),
            )),
            _ => None,
        })
        .collect();
    let mut refused: Vec<Option<String>> = Vec::new();
    let mut datatypes: Vec<Data> = Vec::new();
    let mut introduced: BTreeMap<Name, usize> = BTreeMap::new();
    for (position, declaration) in declarations.iter_mut().enumerate() {
        let alias_error = alias_errors[position].take();
        let numeral = numeral_errors[position].take();
        if let Decl::Data(data) = declaration {
            for name in names_of(data) {
                introduced.insert(name, position);
            }
            refused.push(
                alias_error
                    .or(numeral)
                    .or_else(|| data_parameter_refusals.get(&position).cloned())
                    .or_else(|| data.refusal_with(&declared_data, &carriers).err())
                    .or_else(|| data_quotient_index_refusal(data, &quotients)),
            );
            datatypes.push(data.clone());
            continue;
        }
        if let Decl::Quotient(quotient) = declaration {
            for name in quotient_names(quotient) {
                introduced.insert(name, position);
            }
            refused.push(alias_error.or(numeral));
            continue;
        }
        refused.push(alias_error.or(numeral));
    }
    let mut defined: BTreeMap<Name, usize> = BTreeMap::new();
    for (position, declaration) in declarations.iter().enumerate() {
        if let Decl::Data(data) = declaration {
            defined.insert(data.name.clone(), position);
        }
    }
    let mut data_group_of: BTreeMap<usize, usize> = BTreeMap::new();
    for (index, group) in data_groups.iter().enumerate() {
        for position in group {
            data_group_of.insert(*position, index);
        }
    }
    let mut reached: BTreeMap<Name, Option<&Data>> = BTreeMap::new();
    for declaration in external {
        match declaration {
            Decl::Opaque(opaque) => {
                reached.insert(opaque.name.clone(), None);
            }
            Decl::Carrier(carrier) => {
                reached.insert(carrier.name.clone(), None);
            }
            Decl::Data(data) => {
                reached.insert(data.name.clone(), Some(data));
            }
            _ => {}
        }
    }
    for position in 0..declarations.len() {
        let Decl::Data(data) = &declarations[position] else {
            continue;
        };
        if refused[position].is_some() {
            continue;
        }
        let reason = {
            let scope = Scope {
                declarations: &declarations,
                defined: &defined,
                introduced: &introduced,
                carriers: &carriers,
                quotients: &quotients,
                reached: &reached,
                refused: &refused,
                data_group: &data_group_of,
            };
            field_refusal(data, position, &scope).or_else(|| value_parameter_refusal(data, &scope))
        };
        refused[position] = reason;
    }
    for (position, declaration) in declarations.iter().enumerate() {
        if refused[position].is_some() || matches!(declaration, Decl::Data(_)) {
            continue;
        }
        refused[position] = declaration_sort_refusal(declaration, &declared_data, &quotients);
    }
    // A source line is read as the file is written, so a line above a declaration that names one of
    // its terms is refused.
    for (position, declaration) in declarations.iter().enumerate() {
        if refused[position].is_some() || matches!(declaration, Decl::Data(_)) {
            continue;
        }
        let mut named = BTreeSet::new();
        collect_names(declaration, &mut named);
        if let Some((name, at)) = named.iter().find_map(|name| {
            introduced
                .get(name)
                .map(|at| (name, *at))
                .filter(|(_, at)| *at > position)
        }) {
            let Decl::Data(data) = &declarations[at] else {
                continue;
            };
            refused[position] = Some(format!(
                "{name} comes before its declaration: `{data}` introduces it below this line"
            ));
        }
    }
    let names: Vec<Name> = declarations.iter().map(declaration_name).collect();
    let mut known: BTreeMap<Name, usize> = introduced;
    for (position, name) in names.iter().enumerate() {
        known.entry(name.clone()).or_insert(position);
    }
    let quotient_declarations: BTreeMap<Name, usize> = declarations
        .iter()
        .enumerate()
        .filter_map(|(position, declaration)| match declaration {
            Decl::Quotient(quotient) => Some((quotient.name.clone(), position)),
            _ => None,
        })
        .collect();
    let uses: Vec<BTreeSet<usize>> = declarations
        .iter()
        .enumerate()
        .map(|(position, declaration)| {
            let mut named = BTreeSet::new();
            collect_names(declaration, &mut named);
            let mut sorts = BTreeSet::new();
            collect_declaration_sorts(declaration, &mut sorts);
            for sort in sorts {
                if let Some(at) = quotient_declarations.get(&sort)
                    && *at != position
                {
                    named.insert(sort);
                }
            }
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
            Decl::Carrier(_) => Kind::Carrier,
            Decl::Alias(_) => Kind::Alias,
            Decl::Data(_) => Kind::Data,
            Decl::Function(_) => Kind::Function,
            Decl::Relation(_) => Kind::Relation,
            Decl::Quotient(_) => Kind::Quotient,
            Decl::Module(_) | Decl::Use(_) => Kind::Def,
        })
        .collect();
    let function_groups = mutual_function_groups(&uses, &kinds);
    let relation_groups = mutual_relation_groups(&uses, &kinds);
    let mut groups = function_groups.clone();
    groups.extend(relation_groups.iter().cloned());
    let sequence = schedule(&uses, &names, &kinds, &groups, &mut refused);
    Order {
        declarations,
        names,
        kinds,
        uses,
        refused,
        sequence,
        datatypes,
        data_groups,
        function_groups,
        relation_groups,
    }
}

/// The terms a declaration's indices write, with definition calls unfolded: a macro substitutes its
/// parameters into its term body, a structural definition rewrites a constructor-headed matched
/// argument through its arm, and a symbolic recursive call stays as written.
struct IndexNormalizer {
    defs: BTreeMap<Name, Def>,
    functions: BTreeMap<Name, Function>,
    containers: BTreeMap<Name, Data>,
}

impl IndexNormalizer {
    fn new(declarations: &[Decl], external: &[&Decl], containers: &BTreeMap<Name, Data>) -> Self {
        let mut normalizer = IndexNormalizer {
            defs: BTreeMap::new(),
            functions: BTreeMap::new(),
            containers: containers.clone(),
        };
        for declaration in declarations.iter().chain(external.iter().copied()) {
            normalizer.record(declaration);
        }
        normalizer
    }

    fn record(&mut self, declaration: &Decl) {
        match declaration {
            Decl::Def(def) => {
                self.defs.insert(def.name.clone(), def.clone());
            }
            Decl::Function(function) if function.result.is_some() => {
                self.functions
                    .insert(function.name.clone(), function.clone());
            }
            _ => {}
        }
    }

    fn normalize_declaration(&self, declaration: &mut Decl) {
        match declaration {
            Decl::Data(data) => self.normalize_data(data),
            Decl::Relation(relation) => self.normalize_relation(relation),
            _ => {}
        }
    }

    fn normalize_data(&self, data: &mut Data) {
        for constructor in &mut data.constructors {
            for constraint in &mut constructor.constraints {
                let value = self.normalize_term(&constraint.value, 1024);
                constraint.set_value(value);
            }
            for field in &mut constructor.fields {
                self.normalize_sort(&mut field.sort);
            }
        }
    }

    fn normalize_relation(&self, relation: &mut ast::Relation) {
        for param in &mut relation.params {
            if let Param::Value {
                sort: Some(sort), ..
            } = param
            {
                self.normalize_sort(sort);
            }
        }
        for clause in &mut relation.clauses {
            for (_, sort) in &mut clause.binders {
                self.normalize_sort(sort);
            }
        }
    }

    fn normalize_sort(&self, sort: &mut SortName) {
        match sort {
            SortName::Indexed(_, arguments, terms) => {
                for argument in arguments {
                    self.normalize_sort(argument);
                }
                for term in terms {
                    *term = self.normalize_term(term, 1024);
                }
            }
            SortName::Applied(_, arguments) => {
                for argument in arguments {
                    self.normalize_sort(argument);
                }
            }
            SortName::Seq(inner) | SortName::Set(inner) => self.normalize_sort(inner),
            SortName::Product(left, right) => {
                self.normalize_sort(left);
                self.normalize_sort(right);
            }
            _ => {}
        }
    }

    fn normalize_term(&self, term: &Term, budget: usize) -> Term {
        let term_at = |held: &Term| self.normalize_term(held, budget);
        match term {
            Term::Var(name) => {
                if let Some(def) = self.defs.get(name)
                    && def.params.is_empty()
                    && budget > 0
                    && let Body::Term(body) = &def.body
                {
                    return self.normalize_term(body, budget - 1);
                }
                Term::Var(name.clone())
            }
            Term::Call(name, args) => {
                let args: Vec<Term> = args.iter().map(term_at).collect();
                if let Some(reduced) = self.unfold_call(name, &args, budget) {
                    return reduced;
                }
                Term::Call(name.clone(), args)
            }
            Term::Apply(name, args) => {
                Term::Apply(name.clone(), args.iter().map(term_at).collect())
            }
            Term::Int(value) => Term::Int(*value),
            Term::Rat(value) => Term::Rat(*value),
            Term::Imag(value) => Term::Imag(*value),
            Term::Ints => Term::Ints,
            Term::Rats => Term::Rats,
            Term::Reals => Term::Reals,
            Term::Complexes => Term::Complexes,
            Term::Any => Term::Any,
            Term::Opaque(name) => Term::Opaque(name.clone()),
            Term::Empty => Term::Empty,
            Term::Add(left, right) => Term::Add(term_at(left).boxed(), term_at(right).boxed()),
            Term::Mul(left, right) => Term::Mul(term_at(left).boxed(), term_at(right).boxed()),
            Term::Sub(left, right) => Term::Sub(term_at(left).boxed(), term_at(right).boxed()),
            Term::Union(left, right) => Term::Union(term_at(left).boxed(), term_at(right).boxed()),
            Term::Inter(left, right) => Term::Inter(term_at(left).boxed(), term_at(right).boxed()),
            Term::Power(inner) => Term::Power(term_at(inner).boxed()),
            Term::Universe(inner) => Term::Universe(term_at(inner).boxed()),
            Term::SUnion(inner) => Term::SUnion(term_at(inner).boxed()),
            Term::PairSet(left, right) => {
                Term::PairSet(term_at(left).boxed(), term_at(right).boxed())
            }
            Term::Pair(left, right) => Term::Pair(term_at(left).boxed(), term_at(right).boxed()),
            Term::Seq(sort) => Term::Seq(sort.clone()),
            Term::Nil => Term::Nil,
            Term::Cons(head, tail) => Term::Cons(term_at(head).boxed(), term_at(tail).boxed()),
            Term::Product(inner) => Term::Product(term_at(inner).boxed()),
            Term::Length(inner) => Term::Length(term_at(inner).boxed()),
            Term::Nth(list, index, fallback) => Term::Nth(
                term_at(list).boxed(),
                term_at(index).boxed(),
                term_at(fallback).boxed(),
            ),
            Term::Append(left, right) => {
                Term::Append(term_at(left).boxed(), term_at(right).boxed())
            }
            Term::Repeat(head, count) => {
                Term::Repeat(term_at(head).boxed(), term_at(count).boxed())
            }
            Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
                term_at(carrier).boxed(),
                term_at(op).boxed(),
                term_at(identity).boxed(),
                term_at(sequence).boxed(),
            ),
            Term::Powers(carrier, op, identity, head, count) => Term::Powers(
                term_at(carrier).boxed(),
                term_at(op).boxed(),
                term_at(identity).boxed(),
                term_at(head).boxed(),
                term_at(count).boxed(),
            ),
            Term::OfFn(count, index) => Term::OfFn(
                term_at(count).boxed(),
                Box::new(ast::TBind {
                    var: index.var.clone(),
                    body: term_at(&index.body).boxed(),
                }),
            ),
            Term::Filter(sequence, entry) => Term::Filter(
                term_at(sequence).boxed(),
                Box::new(ast::FBind {
                    var: entry.var.clone(),
                    body: entry.body.clone(),
                }),
            ),
            Term::The(described, fallback) => Term::The(
                Box::new(ast::FBind {
                    var: described.var.clone(),
                    body: described.body.clone(),
                }),
                term_at(fallback).boxed(),
            ),
            Term::Cond(condition, first, second) => {
                let condition = self.normalize_formula(condition, budget);
                let first = term_at(first);
                let second = term_at(second);
                match self.decide_condition(&condition, budget) {
                    Some(true) => first,
                    Some(false) => second,
                    None => Term::Cond(condition.boxed(), first.boxed(), second.boxed()),
                }
            }
            Term::Fold(sequence, identity, bind) => Term::Fold(
                term_at(sequence).boxed(),
                term_at(identity).boxed(),
                Box::new(ast::FoldBind {
                    entry: bind.entry.clone(),
                    acc: bind.acc.clone(),
                    body: term_at(&bind.body).boxed(),
                }),
            ),
            Term::Match(scrutinee, arms) => {
                let scrutinee = term_at(scrutinee);
                if budget > 0
                    && let Some(reduced) = self.reduce_match(&scrutinee, arms, budget - 1)
                {
                    return reduced;
                }
                Term::Match(
                    scrutinee.boxed(),
                    arms.iter()
                        .map(|arm| ast::MatchArm {
                            constructor: arm.constructor.clone(),
                            patterns: arm.patterns.clone(),
                            binders: arm.binders.clone(),
                            term: term_at(&arm.term).boxed(),
                        })
                        .collect(),
                )
            }
            Term::Let(bind) => {
                let value = term_at(&bind.value);
                let body = term_at(&bind.body);
                let expanded = crate::subst::expand_term_let(
                    &bind.pattern,
                    &value,
                    &body,
                    &mut crate::subst::Fresh::default(),
                );
                if budget == 0 {
                    expanded
                } else {
                    self.normalize_term(&expanded, budget - 1)
                }
            }
            Term::Comprehend(bind) => Term::Comprehend(bind.clone()),
            Term::Absurd => Term::Absurd,
        }
    }

    fn normalize_formula(&self, formula: &Formula, budget: usize) -> Formula {
        let term = |held: &Term| self.normalize_term(held, budget);
        let bind = |bind: &ast::Bind| ast::Bind {
            var: bind.var.clone(),
            set: term(&bind.set),
            body: Box::new(self.normalize_formula(&bind.body, budget)),
        };
        match formula {
            Formula::Atom(Atom::Eq(a, b)) => Formula::Atom(Atom::Eq(term(a), term(b))),
            Formula::Atom(Atom::Lt(a, b)) => Formula::Atom(Atom::Lt(term(a), term(b))),
            Formula::Atom(Atom::In(a, b)) => Formula::Atom(Atom::In(term(a), term(b))),
            Formula::Atom(Atom::Call(name, args)) => {
                Formula::Atom(Atom::Call(name.clone(), args.iter().map(term).collect()))
            }
            Formula::Atom(Atom::Falsum) => Formula::Atom(Atom::Falsum),
            Formula::Not(inner) => Formula::Not(self.normalize_formula(inner, budget).boxed()),
            Formula::And(a, b) => Formula::And(
                self.normalize_formula(a, budget).boxed(),
                self.normalize_formula(b, budget).boxed(),
            ),
            Formula::Or(a, b) => Formula::Or(
                self.normalize_formula(a, budget).boxed(),
                self.normalize_formula(b, budget).boxed(),
            ),
            Formula::Imply(a, b) => Formula::Imply(
                self.normalize_formula(a, budget).boxed(),
                self.normalize_formula(b, budget).boxed(),
            ),
            Formula::All(bound) => Formula::All(bind(bound)),
            Formula::Some(bound) => Formula::Some(bind(bound)),
            Formula::Let(bound) => {
                let value = term(&bound.value);
                let body = self.normalize_formula(&bound.body, budget);
                let expanded = crate::subst::expand_formula_let(
                    &bound.pattern,
                    &value,
                    &body,
                    &mut crate::subst::Fresh::default(),
                );
                if budget == 0 {
                    expanded
                } else {
                    self.normalize_formula(&expanded, budget - 1)
                }
            }
        }
    }

    fn decide_condition(&self, condition: &Formula, budget: usize) -> Option<bool> {
        let Formula::Atom(Atom::Eq(a, b)) = condition else {
            return None;
        };
        let a = self.normalize_term(a, budget);
        let b = self.normalize_term(b, budget);
        match (crate::reduce::ground_int(&a), crate::reduce::ground_int(&b)) {
            (Some(a), Some(b)) => Some(a == b),
            _ => None,
        }
    }

    fn unfold_call(&self, name: &str, args: &[Term], budget: usize) -> Option<Term> {
        if budget == 0 {
            return None;
        }
        if let Some(def) = self.defs.get(name) {
            if def.params.len() != args.len()
                || def
                    .params
                    .iter()
                    .any(|param| !matches!(param, Param::Value { .. }))
            {
                return None;
            }
            let Body::Term(body) = &def.body else {
                return None;
            };
            let names: Vec<&str> = def.params.iter().map(Param::name).collect();
            let formals: Vec<(&str, &Term)> = names.into_iter().zip(args.iter()).collect();
            let instantiated =
                crate::subst::instantiate_term(body, &formals, &mut crate::subst::Fresh::default())
                    .ok()?;
            return Some(self.normalize_term(&instantiated, budget - 1));
        }
        let function = self.functions.get(name)?;
        if function.params.len() != args.len()
            || function
                .params
                .iter()
                .any(|param| !matches!(param, Param::Value { .. }))
        {
            return None;
        }
        let position = function.matched_position()?;
        let Param::Value {
            sort: Some(sort), ..
        } = &function.params[position]
        else {
            return None;
        };
        let clauses = self.clauses_for_sort(sort)?;
        let (index, fields) = clauses.of_term(&args[position])?;
        let clause = clauses.clause(index);
        for arm in &function.arms {
            if clauses.position(&arm.constructor) != Some(index) {
                continue;
            }
            let mut binders = Vec::new();
            if fields.len() != clause.fields.len()
                || arm.patterns.len() != clause.fields.len()
                || !self.match_patterns(&clauses, &arm.patterns, &fields, &clause, &mut binders)
            {
                continue;
            }
            let Body::Term(body) = &arm.body else {
                return None;
            };
            let names: Vec<&str> = function.params.iter().map(Param::name).collect();
            let mut formals: Vec<(&str, &Term)> = names.into_iter().zip(args.iter()).collect();
            if binders.len() != arm.binders.len() {
                return None;
            }
            for (binder, value) in arm.binders.iter().zip(&binders) {
                formals.push((binder.as_str(), value));
            }
            let instantiated =
                crate::subst::instantiate_term(body, &formals, &mut crate::subst::Fresh::default())
                    .ok()?;
            return Some(self.normalize_term(&instantiated, budget - 1));
        }
        None
    }

    fn reduce_match(
        &self,
        scrutinee: &Term,
        arms: &[ast::MatchArm],
        budget: usize,
    ) -> Option<Term> {
        let clauses = self.clauses_for_term(scrutinee)?;
        let (index, fields) = clauses.of_term(scrutinee)?;
        let clause = clauses.clause(index);
        let name = clause.name.clone();
        for arm in arms {
            if arm.constructor != name {
                continue;
            }
            let mut binders = Vec::new();
            if fields.len() != clause.fields.len()
                || arm.patterns.len() != clause.fields.len()
                || !self.match_patterns(&clauses, &arm.patterns, &fields, &clause, &mut binders)
            {
                continue;
            }
            if binders.len() != arm.binders.len() {
                return None;
            }
            let formals: Vec<(&str, &Term)> = arm
                .binders
                .iter()
                .map(String::as_str)
                .zip(binders.iter())
                .collect();
            let instantiated = crate::subst::instantiate_term(
                &arm.term,
                &formals,
                &mut crate::subst::Fresh::default(),
            )
            .ok()?;
            return Some(self.normalize_term(&instantiated, budget - 1));
        }
        None
    }

    fn clauses_for_sort(&self, sort: &SortName) -> Option<ast::Clauses> {
        match sort {
            SortName::Opaque(name) => self.containers.get(name).map(ast::Clauses::declared),
            SortName::Applied(name, arguments) | SortName::Indexed(name, arguments, _) => self
                .containers
                .get(name)
                .map(|data| ast::Clauses::declared(&crate::datatype::at(data, arguments))),
            SortName::Seq(element) => Some(ast::Clauses::sequence((**element).clone())),
            SortName::Product(left, right) => {
                Some(ast::Clauses::product((**left).clone(), (**right).clone()))
            }
            SortName::Int => Some(ast::Clauses::Integer),
            _ => None,
        }
    }

    fn clauses_for_term(&self, term: &Term) -> Option<ast::Clauses> {
        match term {
            Term::Nil | Term::Cons(..) => Some(ast::Clauses::sequence(SortName::Any)),
            Term::Pair(..) => Some(ast::Clauses::product(SortName::Any, SortName::Any)),
            Term::Int(_) => Some(ast::Clauses::Integer),
            Term::Var(name) | Term::Call(name, _) => {
                let data = self.containers.values().find(|data| {
                    data.constructors
                        .iter()
                        .any(|constructor| data.term_name(constructor) == *name)
                })?;
                Some(ast::Clauses::declared(data))
            }
            _ => None,
        }
    }

    fn match_patterns(
        &self,
        clauses: &ast::Clauses,
        patterns: &[Pattern],
        values: &[Term],
        clause: &ast::Clause,
        out: &mut Vec<Term>,
    ) -> bool {
        if patterns.len() != clause.fields.len() || values.len() != clause.fields.len() {
            return false;
        }
        for ((pattern, field), value) in patterns.iter().zip(&clause.fields).zip(values) {
            if !self.match_pattern(pattern, value, &field.sort, out) {
                return false;
            }
        }
        let _ = clauses;
        true
    }

    fn match_pattern(
        &self,
        pattern: &Pattern,
        value: &Term,
        sort: &SortName,
        out: &mut Vec<Term>,
    ) -> bool {
        match pattern {
            Pattern::Wild => true,
            Pattern::Name(_) => {
                out.push(value.clone());
                true
            }
            Pattern::Ctor(name, fields) => {
                let Some(clauses) = self.clauses_for_sort(sort) else {
                    return false;
                };
                let Some(index) = clauses.position(name) else {
                    return false;
                };
                let Some((value_index, values)) = clauses.of_term(value) else {
                    return false;
                };
                if value_index != index {
                    return false;
                }
                let clause = clauses.clause(index);
                self.match_patterns(&clauses, fields, &values, &clause, out)
            }
        }
    }
}

/// Normalize the index terms of imported `data` declarations before an importer registers them,
/// so a definition in the imported file reaches the constraints and field indices it names.
pub(crate) fn normalize_imported_data(datas: &mut [Data], imported: &[&Decl]) {
    let containers: BTreeMap<Name, Data> = imported
        .iter()
        .filter_map(|declaration| match declaration {
            Decl::Data(data) => Some((data.name.clone(), data.clone())),
            _ => None,
        })
        .collect();
    let mut normalizer = IndexNormalizer {
        defs: BTreeMap::new(),
        functions: BTreeMap::new(),
        containers,
    };
    for declaration in imported {
        normalizer.record(declaration);
    }
    for data in datas {
        normalizer.normalize_data(data);
    }
}

/// The `data` declarations of a file that cite one another, grouped into the strongly connected
/// components of the field-reference graph. A component of more than one sort is one mutual block.
fn mutual_data_groups(file: &[Decl]) -> Vec<Vec<usize>> {
    let mut data_positions = Vec::new();
    let mut data_names = BTreeMap::new();
    let mut index = 0usize;
    for declaration in file {
        if matches!(declaration, Decl::Module(_) | Decl::Use(_)) {
            continue;
        }
        if let Decl::Data(data) = declaration {
            data_positions.push(index);
            data_names.insert(data.name.clone(), index);
        }
        index += 1;
    }
    let mut graph = vec![Vec::new(); index];
    for (position, declaration) in file
        .iter()
        .filter(|declaration| !matches!(declaration, Decl::Module(_) | Decl::Use(_)))
        .enumerate()
    {
        let Decl::Data(data) = declaration else {
            continue;
        };
        for constructor in &data.constructors {
            for field in &constructor.fields {
                let mut named = BTreeSet::new();
                sort_names(&field.sort, &mut named);
                for name in named {
                    if let Some(target) = data_names.get(&name)
                        && *target != position
                    {
                        graph[position].push(*target);
                    }
                }
            }
        }
    }
    let mut groups: Vec<Vec<usize>> = components(&graph)
        .into_iter()
        .filter(|component| {
            component.len() > 1 && component.iter().all(|node| data_positions.contains(node))
        })
        .map(|mut component| {
            component.sort_unstable();
            component
        })
        .collect();
    groups.sort();
    groups
}

/// The definitions that call one another, grouped into the strongly connected components of the
/// call graph. Only components made of definitions are mutual definitions; any other cycle keeps the
/// schedule's refusal.
fn mutual_function_groups(uses: &[BTreeSet<usize>], kinds: &[Kind]) -> Vec<Vec<usize>> {
    let mut graph = vec![Vec::new(); uses.len()];
    for (position, used) in uses.iter().enumerate() {
        if !matches!(kinds[position], Kind::Function) {
            continue;
        }
        for target in used {
            if matches!(kinds[*target], Kind::Function) {
                graph[position].push(*target);
            }
        }
    }
    let mut groups: Vec<Vec<usize>> = components(&graph)
        .into_iter()
        .filter(|component| {
            component.len() > 1
                && component
                    .iter()
                    .all(|node| matches!(kinds[*node], Kind::Function))
        })
        .map(|mut component| {
            component.sort_unstable();
            component
        })
        .collect();
    groups.sort();
    groups
}

/// The relations that refer to one another, grouped into the strongly connected components of the
/// dependency graph. Only components made of relations are mutual relations.
fn mutual_relation_groups(uses: &[BTreeSet<usize>], kinds: &[Kind]) -> Vec<Vec<usize>> {
    let mut graph = vec![Vec::new(); uses.len()];
    for (position, used) in uses.iter().enumerate() {
        if !matches!(kinds[position], Kind::Relation) {
            continue;
        }
        for target in used {
            if matches!(kinds[*target], Kind::Relation) {
                graph[position].push(*target);
            }
        }
    }
    let mut groups: Vec<Vec<usize>> = components(&graph)
        .into_iter()
        .filter(|component| {
            component.len() > 1
                && component
                    .iter()
                    .all(|node| matches!(kinds[*node], Kind::Relation))
        })
        .map(|mut component| {
            component.sort_unstable();
            component
        })
        .collect();
    groups.sort();
    groups
}

/// The strongly connected components of a directed graph, by Tarjan's walk.
fn components(graph: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Walk<'a> {
        graph: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(walk: &mut Walk<'_>, node: usize) {
        walk.index[node] = Some(walk.next);
        walk.low[node] = walk.next;
        walk.next += 1;
        walk.stack.push(node);
        walk.on_stack[node] = true;
        for &next in &walk.graph[node] {
            if walk.index[next].is_none() {
                visit(walk, next);
                walk.low[node] = walk.low[node].min(walk.low[next]);
            } else if walk.on_stack[next] {
                walk.low[node] = walk.low[node].min(walk.index[next].unwrap());
            }
        }
        if walk.low[node] == walk.index[node].unwrap() {
            let mut component = Vec::new();
            loop {
                let top = walk.stack.pop().unwrap();
                walk.on_stack[top] = false;
                component.push(top);
                if top == node {
                    break;
                }
            }
            walk.out.push(component);
        }
    }
    let mut walk = Walk {
        graph,
        index: vec![None; graph.len()],
        low: vec![0; graph.len()],
        stack: Vec::new(),
        on_stack: vec![false; graph.len()],
        next: 0,
        out: Vec::new(),
    };
    for node in 0..graph.len() {
        if walk.index[node].is_none() {
            visit(&mut walk, node);
        }
    }
    walk.out
}

/// The sorts in scope where one declaration stands.
struct Scope<'a> {
    declarations: &'a [Decl],
    defined: &'a BTreeMap<Name, usize>,
    introduced: &'a BTreeMap<Name, usize>,
    carriers: &'a BTreeSet<Name>,
    quotients: &'a BTreeMap<Name, (usize, usize)>,
    reached: &'a BTreeMap<Name, Option<&'a Data>>,
    /// Each earlier declaration's refusal, so a field citing a refused sort refuses this one too.
    refused: &'a [Option<String>],
    /// The mutual `data` group each declaration position belongs to.
    data_group: &'a BTreeMap<usize, usize>,
}

/// Every name a sort mentions, a family's own included: `Seq Tree` names `Tree`.
fn sort_names(sort: &SortName, named: &mut BTreeSet<Name>) {
    match sort {
        SortName::Opaque(name) => {
            named.insert(name.clone());
        }
        SortName::Applied(name, arguments) => {
            named.insert(name.clone());
            for argument in arguments {
                sort_names(argument, named);
            }
        }
        SortName::Indexed(name, arguments, _) => {
            named.insert(name.clone());
            for argument in arguments {
                sort_names(argument, named);
            }
        }
        SortName::Seq(inner) | SortName::Set(inner) => sort_names(inner, named),
        SortName::Product(first, second) => {
            sort_names(first, named);
            sort_names(second, named);
        }
        SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {}
    }
}

/// The one field the declaration cannot justify, if it writes one. A field's sort names a sort in
/// scope where the declaration stands, and a sort that takes parameters is applied to the
/// declaration's own: anything else is a shape Lean's `inductive` could not be written from.
fn field_refusal(data: &Data, position: usize, scope: &Scope<'_>) -> Option<String> {
    for constructor in &data.constructors {
        for field in &constructor.fields {
            if field.recurs(data) {
                continue;
            }
            let mut named = BTreeSet::new();
            sort_names(&field.sort, &mut named);
            for name in named {
                if data.params.contains(&name) || scope.carriers.contains(&name) {
                    continue;
                }
                if let Some(at) = scope.defined.get(&name) {
                    if *at > position {
                        let mutual = scope.data_group.get(&position).is_some()
                            && scope.data_group.get(&position) == scope.data_group.get(at);
                        if !mutual {
                            return Some(later_refusal(data, *at, constructor, field, scope));
                        }
                        continue;
                    }
                    if scope.refused[*at].is_some() {
                        return Some(format!(
                            "{}'s field writes {} and {name} is refused, so {} is not one sort \
                             either",
                            constructor.name,
                            field.text(),
                            data.name
                        ));
                    }
                    continue;
                }
                if scope.reached.contains_key(&name) {
                    continue;
                }
                return Some(if scope.introduced.contains_key(&name) {
                    format!(
                        "{}'s field writes {} and {name} is a constructor's term, not a sort",
                        constructor.name,
                        field.text()
                    )
                } else {
                    format!(
                        "{}'s field writes {} and no sort is declared by {name}: a field is a \
                         parameter, a sort declared above it, a carrier, or the declaration itself",
                        constructor.name,
                        field.text()
                    )
                });
            }
            if let Some(reason) = arguments_refusal(data, constructor, field, scope) {
                return Some(reason);
            }
        }
    }
    None
}

/// The sort a declaration's name stands for, if it declares a `data` sort in scope.
fn sort_target<'a>(name: &str, scope: &'a Scope<'_>) -> Option<&'a Data> {
    match scope.defined.get(name) {
        Some(at) => match &scope.declarations[*at] {
            Decl::Data(target) => Some(target),
            _ => None,
        },
        None => scope.reached.get(name).and_then(|held| *held),
    }
}

/// A value parameter's sort names sorts in scope and applies a declared sort at its arity; the
/// first-order sort itself is unrestricted, so a number, `Any`, a carrier, a set, a sequence, a
/// product or a declared sort at any sort arguments is accepted once every name resolves.
fn value_parameter_refusal(data: &Data, scope: &Scope<'_>) -> Option<String> {
    fn check(
        data: &Data,
        parameter: &str,
        sort: &SortName,
        whole: &SortName,
        scope: &Scope<'_>,
    ) -> Option<String> {
        match sort {
            SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
                None
            }
            SortName::Opaque(name) => {
                let expected = sort_target(name, scope)
                    .map(|target| target.params.len() + target.term_arity())
                    .or_else(|| {
                        scope
                            .quotients
                            .get(name)
                            .map(|(sort_arity, value_arity)| sort_arity + value_arity)
                    })
                    .filter(|expected| *expected > 0);
                if let Some(expected) = expected {
                    return Some(format!(
                        "{}'s value parameter {parameter} is written at {whole} and {name} takes \
                         {expected} parameter(s), which this value parameter supplies 0",
                        data.name
                    ));
                }
                if data.params.contains(name)
                    || scope.carriers.contains(name)
                    || sort_target(name, scope).is_some()
                    || scope.reached.contains_key(name)
                {
                    None
                } else {
                    Some(format!(
                        "{}'s value parameter {parameter} is written at {whole} and no sort is \
                         declared by {name}: a value parameter writes a sort",
                        data.name
                    ))
                }
            }
            SortName::Applied(name, arguments) | SortName::Indexed(name, arguments, _) => {
                let written_terms = match sort {
                    SortName::Indexed(_, _, terms) => terms.len(),
                    _ => 0,
                };
                if let Some(target) = sort_target(name, scope) {
                    let expected_sort = target.params.len();
                    let expected_terms = target.term_arity();
                    if arguments.len() != expected_sort {
                        return Some(format!(
                            "{}'s value parameter {parameter} is written at {whole} and {name} takes \
                             {} parameter(s), which this value parameter supplies {}",
                            data.name,
                            expected_sort,
                            arguments.len()
                        ));
                    }
                    if arguments.len() + written_terms != expected_sort + expected_terms {
                        return Some(format!(
                            "{}'s value parameter {parameter} is written at {whole} and {name} takes \
                             {} parameter(s), which this value parameter supplies {}",
                            data.name,
                            expected_sort + expected_terms,
                            arguments.len() + written_terms
                        ));
                    }
                } else if let Some((sort_arity, value_arity)) = scope.quotients.get(name) {
                    let (expected_sort, expected_terms) = (*sort_arity, *value_arity);
                    if arguments.len() != expected_sort {
                        return Some(format!(
                            "{}'s value parameter {parameter} is written at {whole} and {name} takes \
                             {} parameter(s), which this value parameter supplies {}",
                            data.name,
                            expected_sort,
                            arguments.len()
                        ));
                    }
                    if arguments.len() + written_terms != expected_sort + expected_terms {
                        return Some(format!(
                            "{}'s value parameter {parameter} is written at {whole} and {name} takes \
                             {} parameter(s), which this value parameter supplies {}",
                            data.name,
                            expected_sort + expected_terms,
                            arguments.len() + written_terms
                        ));
                    }
                    return arguments
                        .iter()
                        .find_map(|argument| check(data, parameter, argument, whole, scope));
                } else if !data.params.contains(name)
                    && !scope.carriers.contains(name)
                    && !scope.reached.contains_key(name)
                {
                    return Some(format!(
                        "{}'s value parameter {parameter} is written at {whole} and no sort is \
                         declared by {name}: a value parameter writes a sort",
                        data.name
                    ));
                } else if sort_target(name, scope).is_none() {
                    return Some(format!(
                        "{}'s value parameter {parameter} is written at {whole} and {name} is not a \
                         declared sort, so it takes no sort argument",
                        data.name
                    ));
                }
                arguments
                    .iter()
                    .find_map(|argument| check(data, parameter, argument, whole, scope))
            }
            SortName::Seq(inner) | SortName::Set(inner) => {
                check(data, parameter, inner, whole, scope)
            }
            SortName::Product(left, right) => check(data, parameter, left, whole, scope)
                .or_else(|| check(data, parameter, right, whole, scope)),
        }
    }
    data.value_params.iter().find_map(|parameter| {
        check(
            data,
            &parameter.name,
            &parameter.sort,
            &parameter.sort,
            scope,
        )
    })
}

/// A data index sort that applies a value-parameterized quotient must apply its full parameter list.
fn data_quotient_index_refusal(
    data: &Data,
    quotients: &BTreeMap<Name, (usize, usize)>,
) -> Option<String> {
    for index in &data.indices {
        let (name, sort_args, term_args) = match &index.sort {
            SortName::Applied(name, arguments) => (name, arguments.len(), 0),
            SortName::Indexed(name, arguments, terms) => (name, arguments.len(), terms.len()),
            SortName::Opaque(name) => (name, 0, 0),
            _ => continue,
        };
        let Some((sort_arity, value_arity)) = quotients.get(name) else {
            continue;
        };
        if sort_args != *sort_arity || term_args != *value_arity {
            return Some(format!(
                "{name} is applied to {} argument(s), and it takes {}",
                sort_args + term_args,
                sort_arity + value_arity
            ));
        }
    }
    None
}

/// A declaration sort position must apply every parameter of its declared sort, sort parameters
/// and value/index arguments alike. The message is the arity message every other sort position uses.
fn declaration_sort_refusal(
    declaration: &Decl,
    datas: &BTreeMap<Name, Data>,
    quotients: &BTreeMap<Name, (usize, usize)>,
) -> Option<String> {
    fn check(
        sort: &SortName,
        datas: &BTreeMap<Name, Data>,
        quotients: &BTreeMap<Name, (usize, usize)>,
        bound: &BTreeSet<Name>,
    ) -> Option<String> {
        let check_name = |name: &Name, sort_args: usize, terms: usize| {
            if bound.contains(name) {
                return None;
            }
            let (expected_sort, expected_terms) = if let Some(data) = datas.get(name) {
                (data.params.len(), data.term_arity())
            } else if let Some((sort_arity, value_arity)) = quotients.get(name) {
                (*sort_arity, *value_arity)
            } else {
                return None;
            };
            let supplied = sort_args + terms;
            let expected = expected_sort + expected_terms;
            if sort_args == expected_sort && terms == expected_terms {
                None
            } else if supplied != expected {
                Some(format!(
                    "{name} is applied to {supplied} argument(s), and it takes {expected}"
                ))
            } else {
                Some(format!(
                    "{name} takes {expected_sort} sort argument(s) and {expected_terms} value \
                     argument(s), and this use supplies {sort_args} and {terms}"
                ))
            }
        };
        match sort {
            SortName::Opaque(name) => {
                if bound.contains(name) {
                    return None;
                }
                let expected = datas
                    .get(name)
                    .and_then(|data| {
                        (data.term_arity() > 0).then_some(data.params.len() + data.term_arity())
                    })
                    .or_else(|| {
                        quotients.get(name).and_then(|(sort_arity, value_arity)| {
                            (*value_arity > 0).then_some(sort_arity + value_arity)
                        })
                    });
                expected.map(|expected| {
                    format!("{name} is applied to 0 argument(s), and it takes {expected}")
                })
            }
            SortName::Applied(name, arguments) => {
                check_name(name, arguments.len(), 0).or_else(|| {
                    arguments
                        .iter()
                        .find_map(|argument| check(argument, datas, quotients, bound))
                })
            }
            SortName::Indexed(name, arguments, terms) => {
                check_name(name, arguments.len(), terms.len()).or_else(|| {
                    arguments
                        .iter()
                        .find_map(|argument| check(argument, datas, quotients, bound))
                })
            }
            SortName::Seq(inner) | SortName::Set(inner) => check(inner, datas, quotients, bound),
            SortName::Product(left, right) => check(left, datas, quotients, bound)
                .or_else(|| check(right, datas, quotients, bound)),
            _ => None,
        }
    }
    let empty = BTreeSet::new();
    let check_param = |param: &Param, bound: &BTreeSet<Name>| match param {
        Param::Value {
            sort: Some(sort), ..
        } => check(sort, datas, quotients, bound),
        _ => None,
    };
    match declaration {
        Decl::Def(def) => def
            .params
            .iter()
            .find_map(|param| check_param(param, &empty))
            .or_else(|| {
                def.result
                    .as_ref()
                    .and_then(|s| check(s, datas, quotients, &empty))
            }),
        Decl::Function(function) => function
            .params
            .iter()
            .find_map(|param| check_param(param, &empty))
            .or_else(|| {
                function
                    .result
                    .as_ref()
                    .and_then(|s| check(s, datas, quotients, &empty))
            }),
        Decl::Lemma(lemma) => lemma
            .params
            .iter()
            .find_map(|param| check_param(param, &empty)),
        Decl::Symbol(symbol) => symbol
            .arguments
            .iter()
            .find_map(|sort| check(sort, datas, quotients, &empty))
            .or_else(|| check(&symbol.result, datas, quotients, &empty)),
        Decl::Predicate(predicate) => predicate
            .arguments
            .iter()
            .find_map(|sort| check(sort, datas, quotients, &empty)),
        Decl::Alias(alias) => {
            let bound: BTreeSet<Name> = alias.params.iter().cloned().collect();
            check(&alias.target, datas, quotients, &bound)
        }
        Decl::Relation(relation) => relation
            .params
            .iter()
            .find_map(|param| check_param(param, &empty))
            .or_else(|| {
                relation.clauses.iter().find_map(|clause| {
                    clause
                        .binders
                        .iter()
                        .find_map(|(_, sort)| check(sort, datas, quotients, &empty))
                })
            }),
        Decl::Quotient(quotient) => quotient
            .value_params
            .iter()
            .find_map(|parameter| check(&parameter.sort, datas, quotients, &empty)),
        _ => None,
    }
}

/// A field of a sort the file declares below it: either the two cite each other, or the name is a
/// forward reference a field cannot make.
fn later_refusal(
    data: &Data,
    at: usize,
    constructor: &Constructor,
    field: &Field,
    scope: &Scope<'_>,
) -> String {
    let Decl::Data(later) = &scope.declarations[at] else {
        unreachable!("a declared sort names a `data` declaration")
    };
    let cites = later.constructors.iter().find_map(|other| {
        other
            .fields
            .iter()
            .find(|field| field.recurs(data))
            .map(|field| (other, field))
    });
    match cites {
        Some((other, back)) => format!(
            "{}'s field writes {} and {}'s field writes {}: {} and {} cite each other, so neither \
             declaration is one sort",
            constructor.name,
            field.text(),
            other.name,
            back.text(),
            data.name,
            later.name
        ),
        None => format!(
            "{}'s field writes {} and {} is declared below this line, so a field is typed by a sort \
             declared above it",
            constructor.name,
            field.text(),
            later.name
        ),
    }
}

/// A field applied to names: only another declared sort takes parameters, and it takes the
/// declaration's own, one per parameter it declares.
fn arguments_refusal(
    data: &Data,
    constructor: &Constructor,
    field: &Field,
    scope: &Scope<'_>,
) -> Option<String> {
    fn arity(
        constructor: &Constructor,
        field: &Field,
        sort: &SortName,
        scope: &Scope<'_>,
    ) -> Option<String> {
        let target = |name: &str| -> Option<&Data> {
            match scope.defined.get(name) {
                Some(at) => match &scope.declarations[*at] {
                    Decl::Data(target) => Some(target),
                    _ => None,
                },
                None => scope.reached.get(name).and_then(|held| *held),
            }
        };
        match sort {
            SortName::Opaque(name) => {
                let expected = scope
                    .quotients
                    .get(name)
                    .map(|(sort_arity, value_arity)| sort_arity + value_arity)
                    .or_else(|| target(name).map(|data| data.params.len() + data.term_arity()));
                if let Some(expected) = expected.filter(|expected| *expected > 0) {
                    return Some(format!(
                        "{}'s field writes {} and {name} takes {expected} parameter(s), which this \
                         field supplies 0",
                        constructor.name,
                        field.text()
                    ));
                }
                None
            }
            SortName::Applied(name, arguments) | SortName::Indexed(name, arguments, _) => {
                let written_terms = match sort {
                    SortName::Indexed(_, _, terms) => terms.len(),
                    _ => 0,
                };
                if let Some((sort_arity, value_arity)) = scope.quotients.get(name) {
                    let (expected_sort, expected_terms) = (*sort_arity, *value_arity);
                    if arguments.len() != expected_sort {
                        return Some(format!(
                            "{}'s field writes {} and {name} takes {} parameter(s), which this field \
                             supplies {}",
                            constructor.name,
                            field.text(),
                            expected_sort,
                            arguments.len()
                        ));
                    }
                    if arguments.len() + written_terms != expected_sort + expected_terms {
                        return Some(format!(
                            "{}'s field writes {} and {name} takes {} parameter(s), which this field \
                             supplies {}",
                            constructor.name,
                            field.text(),
                            expected_sort + expected_terms,
                            arguments.len() + written_terms
                        ));
                    }
                }
                if let Some(target) = target(name) {
                    let (expected_sort, expected_terms) =
                        (target.params.len(), target.term_arity());
                    if arguments.len() != expected_sort {
                        return Some(format!(
                            "{}'s field writes {} and {name} takes {} parameter(s), which this field \
                             supplies {}",
                            constructor.name,
                            field.text(),
                            expected_sort,
                            arguments.len()
                        ));
                    }
                    if arguments.len() + written_terms != expected_sort + expected_terms {
                        return Some(format!(
                            "{}'s field writes {} and {name} takes {} parameter(s), which this field \
                             supplies {}",
                            constructor.name,
                            field.text(),
                            expected_sort + expected_terms,
                            arguments.len() + written_terms
                        ));
                    }
                }
                for argument in arguments {
                    if let Some(reason) = arity(constructor, field, argument, scope) {
                        return Some(reason);
                    }
                }
                None
            }
            SortName::Seq(inner) | SortName::Set(inner) => arity(constructor, field, inner, scope),
            SortName::Product(left, right) => arity(constructor, field, left, scope)
                .or_else(|| arity(constructor, field, right, scope)),
            _ => None,
        }
    }
    if let Some(reason) = arity(constructor, field, &field.sort_name(), scope) {
        return Some(reason);
    }
    if field.arguments.is_empty() {
        return None;
    }
    let SortName::Opaque(sort) = &field.sort else {
        return Some(format!(
            "{}'s field writes {} and only a declared sort is applied to names",
            constructor.name,
            field.text()
        ));
    };
    let target = match scope.defined.get(sort) {
        Some(at) => match &scope.declarations[*at] {
            Decl::Data(target) => target,
            _ => return None,
        },
        None => match scope.reached.get(sort)? {
            Some(target) => target,
            None => {
                return Some(format!(
                    "{}'s field writes {} and {sort} is a carrier, which takes no parameter of its \
                     own",
                    constructor.name,
                    field.text()
                ));
            }
        },
    };
    if field.arguments.len() != target.params.len() {
        return Some(format!(
            "{}'s field writes {} and {sort} takes {} parameter(s), which this field supplies {}",
            constructor.name,
            field.text(),
            target.params.len(),
            field.arguments.len()
        ));
    }
    for argument in &field.arguments {
        if !data.params.contains(argument) {
            return Some(format!(
                "{}'s field writes {} and {argument} is no parameter of the declaration, so a field \
                 of a declared sort is applied to the declaration's own parameters",
                constructor.name,
                field.text()
            ));
        }
    }
    None
}

/// Dependency order, dropping every declaration that sits on a cycle.
fn schedule(
    uses: &[BTreeSet<usize>],
    names: &[Name],
    kinds: &[Kind],
    groups: &[Vec<usize>],
    refused: &mut [Option<String>],
) -> Vec<usize> {
    let mut group_of: BTreeMap<usize, usize> = BTreeMap::new();
    for (group, members) in groups.iter().enumerate() {
        for member in members {
            group_of.insert(*member, group);
        }
    }
    let mut pending: BTreeSet<usize> = (0..uses.len()).collect();
    let mut order = Vec::new();
    loop {
        let ready: Vec<usize> = pending
            .iter()
            .copied()
            .filter(|index| {
                uses[*index].iter().all(|used| {
                    !pending.contains(used)
                        || (group_of.contains_key(index)
                            && group_of.get(index) == group_of.get(used))
                })
            })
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
                Kind::Def | Kind::Function | Kind::Relation => {
                    format!("{} mentions itself", names[index])
                }
                Kind::Lemma => format!("{} cites itself", names[index]),
                // A signature and a carrier hold no term, so neither depends on anything and cannot
                // be held back here.
                Kind::Symbol
                | Kind::Opaque
                | Kind::Carrier
                | Kind::Alias
                | Kind::Data
                | Kind::Quotient => {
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

/// The names one declaration introduces: a `data` declaration's sort and its constructors, so a use
/// of a constructor term resolves to the declaration that writes it.
fn names_of(data: &Data) -> Vec<Name> {
    let mut names = vec![data.name.clone()];
    names.extend(
        data.constructors
            .iter()
            .map(|constructor| data.term_name(constructor)),
    );
    names
}

fn quotient_names(quotient: &ast::Quotient) -> Vec<Name> {
    let info = QuotientInfo {
        name: quotient.name.clone(),
        params: quotient.params.clone(),
        value_params: quotient.value_params.clone(),
        base: quotient.base.clone(),
        relation: quotient.relation.clone(),
        map: quotient.map.clone(),
    };
    let mut names = vec![
        info.name.clone(),
        info.map.clone(),
        info.law_name(),
        info.rep_name(),
        info.rep_law_name(),
    ];
    if quotient.canon.is_some() {
        names.push(info.rep_canon_name());
        names.push(info.canon_rep_name());
    }
    names
}

fn declaration_name(declaration: &Decl) -> String {
    match declaration {
        Decl::Def(def) => def.name.clone(),
        Decl::Lemma(lemma) => lemma.name.clone(),
        Decl::Symbol(symbol) => symbol.name.clone(),
        Decl::Predicate(predicate) => predicate.name.clone(),
        Decl::Opaque(opaque) => opaque.name.clone(),
        Decl::Carrier(carrier) => carrier.name.clone(),
        Decl::Alias(alias) => alias.name.clone(),
        Decl::Data(data) => data.name.clone(),
        Decl::Function(function) => function.name.clone(),
        Decl::Relation(relation) => relation.name.clone(),
        Decl::Quotient(quotient) => quotient.name.clone(),
        Decl::Module(name) => format!("mod {name}"),
        Decl::Use(path) => format!("use {path}"),
    }
}

/// Every name a declaration mentions, so the order can put a definition before its use.
fn collect_parameter_sorts(params: &[Param], into: &mut BTreeSet<Name>) {
    for param in params {
        if let Param::Value {
            sort: Some(sort), ..
        } = param
        {
            sort_names(sort, into);
        }
    }
}

fn collect_declaration_sorts(declaration: &Decl, into: &mut BTreeSet<Name>) {
    match declaration {
        Decl::Def(def) => {
            collect_parameter_sorts(&def.params, into);
            if let Some(sort) = &def.result {
                sort_names(sort, into);
            }
        }
        Decl::Lemma(lemma) => collect_parameter_sorts(&lemma.params, into),
        Decl::Symbol(symbol) => {
            for sort in symbol
                .arguments
                .iter()
                .chain(std::iter::once(&symbol.result))
            {
                sort_names(sort, into);
            }
        }
        Decl::Predicate(predicate) => {
            for sort in &predicate.arguments {
                sort_names(sort, into);
            }
        }
        Decl::Data(data) => {
            for param in data.value_params.iter().chain(&data.indices) {
                sort_names(&param.sort, into);
            }
            for constructor in &data.constructors {
                for field in &constructor.fields {
                    sort_names(&field.sort_name(), into);
                    for argument in &field.arguments {
                        into.insert(argument.clone());
                    }
                }
            }
        }
        Decl::Function(function) => {
            collect_parameter_sorts(&function.params, into);
            if let Some(sort) = &function.result {
                sort_names(sort, into);
            }
        }
        Decl::Relation(relation) => {
            collect_parameter_sorts(&relation.params, into);
            for clause in &relation.clauses {
                for (_, sort) in &clause.binders {
                    sort_names(sort, into);
                }
            }
        }
        Decl::Quotient(quotient) => {
            for parameter in &quotient.value_params {
                sort_names(&parameter.sort, into);
            }
            sort_names(&quotient.base, into);
        }
        Decl::Alias(alias) => sort_names(&alias.target, into),
        Decl::Opaque(_) | Decl::Carrier(_) | Decl::Module(_) | Decl::Use(_) => {}
    }
}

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
        Decl::Symbol(_)
        | Decl::Predicate(_)
        | Decl::Opaque(_)
        | Decl::Carrier(_)
        | Decl::Alias(_)
        | Decl::Module(_)
        | Decl::Use(_) => {}
        // The declaration names its constructors and itself; a field is the declared sort or a
        // parameter, which the declaration refuses otherwise, so it names no other declaration.
        Decl::Data(_) => {}
        Decl::Function(function) => {
            let mut held = BTreeSet::new();
            for param in &function.params {
                if let ast::Param::Value {
                    sort: Some(sort), ..
                } = param
                {
                    sort_names(sort, &mut held);
                }
            }
            if let Some(result) = &function.result {
                sort_names(result, &mut held);
            }
            for arm in &function.arms {
                match &arm.body {
                    Body::Term(body) => collect_term(body, &mut held),
                    Body::Formula(body) => collect_formula(body, &mut held),
                }
            }
            if let Some(decreasing) = &function.decreasing {
                match decreasing {
                    ast::Decreasing::Measure(measure) => {
                        for component in &measure.components {
                            collect_term(component, &mut held);
                        }
                    }
                    ast::Decreasing::Relation(relation) => {
                        held.insert(relation.relation.clone());
                        held.insert(relation.well_founded.clone());
                    }
                }
            }
            held.remove(&function.name);
            named.extend(held);
        }
        Decl::Relation(relation) => {
            let mut held = BTreeSet::new();
            for param in &relation.params {
                if let ast::Param::Value {
                    sort: Some(sort), ..
                } = param
                {
                    sort_names(sort, &mut held);
                }
            }
            for clause in &relation.clauses {
                for premise in &clause.premises {
                    collect_formula(premise, &mut held);
                }
                for argument in &clause.args {
                    collect_term(argument, &mut held);
                }
            }
            held.remove(&relation.name);
            named.extend(held);
        }
        Decl::Quotient(quotient) => {
            let mut held = BTreeSet::new();
            sort_names(&quotient.base, &mut held);
            held.insert(quotient.relation.clone());
            let mut obligations = vec![&quotient.refl, &quotient.symm, &quotient.trans];
            if let Some(canon) = &quotient.canon {
                held.insert(canon.predicate.clone());
                obligations.push(&canon.exists);
                obligations.push(&canon.unique);
            }
            for obligation in obligations {
                held.insert(obligation.lemma.clone());
                collect_formula(&obligation.statement, &mut held);
            }
            named.extend(held);
        }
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
        Formula::Let(bind) => {
            collect_term(&bind.value, named);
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
        Term::Universe(inner) => collect_term(inner, named),
        Term::PairSet(left, right) => {
            collect_term(left, named);
            collect_term(right, named);
        }
        Term::Pair(left, right) => {
            collect_term(left, named);
            collect_term(right, named);
        }
        Term::SUnion(inner) => collect_term(inner, named),
        Term::Cons(head, tail) | Term::Append(head, tail) => {
            collect_term(head, named);
            collect_term(tail, named);
        }
        Term::Nth(list, index, fallback) => {
            collect_term(list, named);
            collect_term(index, named);
            collect_term(fallback, named);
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
        Term::The(described, fallback) => {
            collect_formula(&described.body, named);
            collect_term(fallback, named);
        }
        Term::Cond(condition, first, second) => {
            collect_formula(condition, named);
            collect_term(first, named);
            collect_term(second, named);
        }
        Term::Fold(sequence, identity, bind) => {
            collect_term(sequence, named);
            collect_term(identity, named);
            collect_term(&bind.body, named);
        }
        Term::Match(scrutinee, arms) => {
            collect_term(scrutinee, named);
            for arm in arms {
                collect_term(&arm.term, named);
            }
        }
        Term::Let(bind) => {
            collect_term(&bind.value, named);
            collect_term(&bind.body, named);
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
        | Term::Nil
        | Term::Absurd => {}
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

/// The clauses a field sort names, from the file's own and imported declarations.
fn clauses_for_sort(data: &BTreeMap<Name, Data>, sort: &SortName) -> Option<ast::Clauses> {
    match sort {
        SortName::Opaque(name) | SortName::Applied(name, _) | SortName::Indexed(name, _, _) => {
            data.get(name).map(ast::Clauses::declared)
        }
        SortName::Seq(element) => Some(ast::Clauses::sequence((**element).clone())),
        SortName::Product(left, right) => {
            Some(ast::Clauses::product((**left).clone(), (**right).clone()))
        }
        SortName::Int => Some(ast::Clauses::Integer),
        SortName::Set(_) | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
            None
        }
    }
}

fn is_nullary_constructor(name: &str, data: &BTreeMap<Name, Data>) -> bool {
    data.values().any(|declared| {
        declared
            .constructors
            .iter()
            .any(|constructor| constructor.name == name && constructor.fields.is_empty())
    })
}

/// Resolve a `let` pattern's bare nullary constructor names: through the value's sort when the
/// scope knows it, and against every declared constructor otherwise.
fn resolve_let_pattern(
    pattern: &mut ast::decl::Pattern,
    value: &Term,
    scope: &BTreeMap<Name, SortName>,
    data: &BTreeMap<Name, Data>,
) {
    if let Term::Var(name) = value
        && let Some(sort) = scope.get(name)
    {
        *pattern = resolve_pattern(pattern, sort, data);
        return;
    }
    resolve_pattern_names(pattern, data);
}

fn resolve_pattern_names(pattern: &mut ast::decl::Pattern, data: &BTreeMap<Name, Data>) {
    use ast::decl::Pattern;
    match pattern {
        Pattern::Wild => {}
        Pattern::Name(name) => {
            if is_nullary_constructor(name, data) {
                *pattern = Pattern::Ctor(name.clone(), Vec::new());
            }
        }
        Pattern::Ctor(_, fields) => {
            for field in fields {
                resolve_pattern_names(field, data);
            }
        }
    }
}

fn resolve_pattern(
    pattern: &ast::decl::Pattern,
    sort: &SortName,
    data: &BTreeMap<Name, Data>,
) -> ast::decl::Pattern {
    use ast::decl::Pattern;
    match pattern {
        Pattern::Wild => Pattern::Wild,
        Pattern::Name(name) => {
            if let Some(clauses) = clauses_for_sort(data, sort)
                && let Some(index) = clauses.position(name)
                && clauses.clause(index).fields.is_empty()
            {
                return Pattern::Ctor(name.clone(), Vec::new());
            }
            if is_nullary_constructor(name, data) {
                Pattern::Ctor(name.clone(), Vec::new())
            } else {
                Pattern::Name(name.clone())
            }
        }
        Pattern::Ctor(name, fields) => {
            let resolved = if let Some(clauses) = clauses_for_sort(data, sort)
                && let Some(index) = clauses.position(name)
            {
                let clause = clauses.clause(index);
                fields
                    .iter()
                    .enumerate()
                    .map(|(position, field)| match clause.fields.get(position) {
                        Some(written) => resolve_pattern(field, &written.sort, data),
                        None => field.clone(),
                    })
                    .collect()
            } else {
                fields.clone()
            };
            Pattern::Ctor(name.clone(), resolved)
        }
    }
}

fn resolve_arm_fields(
    patterns: &mut [ast::decl::Pattern],
    constructor: &str,
    clauses: &ast::Clauses,
    data: &BTreeMap<Name, Data>,
) {
    let Some(index) = clauses.position(constructor) else {
        return;
    };
    let clause = clauses.clause(index);
    for (pattern, field) in patterns.iter_mut().zip(&clause.fields) {
        *pattern = resolve_pattern(pattern, &field.sort, data);
    }
}

fn update_arm_fields(arm: &mut ast::Arm, clauses: &ast::Clauses, data: &BTreeMap<Name, Data>) {
    resolve_arm_fields(&mut arm.patterns, &arm.constructor, clauses, data);
    arm.binders = ast::decl::Pattern::field_binders(&arm.patterns);
}

fn update_match_arm_fields(
    arm: &mut ast::MatchArm,
    clauses: &ast::Clauses,
    data: &BTreeMap<Name, Data>,
) {
    resolve_arm_fields(&mut arm.patterns, &arm.constructor, clauses, data);
    arm.binders = ast::decl::Pattern::field_binders(&arm.patterns);
}

fn bindings_of_pattern(
    pattern: &ast::decl::Pattern,
    sort: &SortName,
    data: &BTreeMap<Name, Data>,
    scope: &mut BTreeMap<Name, SortName>,
) {
    use ast::decl::Pattern;
    match pattern {
        Pattern::Wild => {}
        Pattern::Name(name) => {
            scope.insert(name.clone(), sort.clone());
        }
        Pattern::Ctor(name, fields) => {
            let Some(clauses) = clauses_for_sort(data, sort) else {
                return;
            };
            let Some(index) = clauses.position(name) else {
                return;
            };
            let clause = clauses.clause(index);
            for (field, written) in fields.iter().zip(&clause.fields) {
                bindings_of_pattern(field, &written.sort, data, scope);
            }
        }
    }
}

fn arm_scope(
    base: &BTreeMap<Name, SortName>,
    arm: &ast::Arm,
    clauses: &ast::Clauses,
    data: &BTreeMap<Name, Data>,
) -> BTreeMap<Name, SortName> {
    let mut scope = base.clone();
    let Some(index) = clauses.position(&arm.constructor) else {
        return scope;
    };
    let clause = clauses.clause(index);
    for (pattern, field) in arm.patterns.iter().zip(&clause.fields) {
        bindings_of_pattern(pattern, &field.sort, data, &mut scope);
    }
    scope
}

fn match_clauses_for(
    scrutinee: &Term,
    arms: &[ast::MatchArm],
    scope: &BTreeMap<Name, SortName>,
    data: &BTreeMap<Name, Data>,
) -> Option<ast::Clauses> {
    if let Term::Var(name) = scrutinee
        && let Some(sort) = scope.get(name)
        && let Some(clauses) = clauses_for_sort(data, sort)
    {
        return Some(clauses);
    }
    let constructors: Vec<&str> = arms.iter().map(|arm| arm.constructor.as_str()).collect();
    for declared in data.values() {
        if constructors
            .iter()
            .all(|name| declared.constructors.iter().any(|ctor| ctor.name == *name))
        {
            return Some(ast::Clauses::declared(declared));
        }
    }
    if !constructors.is_empty()
        && constructors
            .iter()
            .all(|name| matches!(*name, "nil" | "cons"))
    {
        return Some(ast::Clauses::sequence(SortName::Any));
    }
    if !constructors.is_empty() && constructors.iter().all(|name| *name == "pair") {
        return Some(ast::Clauses::product(SortName::Any, SortName::Any));
    }
    if !constructors.is_empty()
        && constructors
            .iter()
            .all(|name| matches!(*name, "nonpos" | "succ"))
    {
        return Some(ast::Clauses::Integer);
    }
    None
}

fn remove_binder(scope: &mut BTreeMap<Name, SortName>, name: &str) {
    scope.remove(name);
}

#[allow(clippy::too_many_arguments)]
fn resolve_term_patterns(
    term: &mut Term,
    scope: &BTreeMap<Name, SortName>,
    data: &BTreeMap<Name, Data>,
) {
    match term {
        Term::Var(_)
        | Term::Int(_)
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
        | Term::Nil
        | Term::Absurd => {}
        Term::Call(_, args) | Term::Apply(_, args) => {
            for argument in args {
                resolve_term_patterns(argument, scope, data);
            }
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b)
        | Term::PairSet(a, b)
        | Term::Pair(a, b)
        | Term::Cons(a, b)
        | Term::Append(a, b)
        | Term::Repeat(a, b) => {
            resolve_term_patterns(a, scope, data);
            resolve_term_patterns(b, scope, data);
        }
        Term::Nth(a, b, fallback) => {
            resolve_term_patterns(a, scope, data);
            resolve_term_patterns(b, scope, data);
            resolve_term_patterns(fallback, scope, data);
        }
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => resolve_term_patterns(inner, scope, data),
        Term::Gfold(a, b, c, d) => {
            for held in [a, b, c, d] {
                resolve_term_patterns(held, scope, data);
            }
        }
        Term::Powers(a, b, c, d, e) => {
            for held in [a, b, c, d, e] {
                resolve_term_patterns(held, scope, data);
            }
        }
        Term::Comprehend(bind) => {
            resolve_term_patterns(&mut bind.set, scope, data);
            let mut inner = scope.clone();
            remove_binder(&mut inner, &bind.var);
            resolve_formula_patterns(&mut bind.body, &inner, data);
        }
        Term::OfFn(count, index) => {
            resolve_term_patterns(count, scope, data);
            let mut inner = scope.clone();
            remove_binder(&mut inner, &index.var);
            resolve_term_patterns(&mut index.body, &inner, data);
        }
        Term::Filter(sequence, entry) => {
            resolve_term_patterns(sequence, scope, data);
            let mut inner = scope.clone();
            remove_binder(&mut inner, &entry.var);
            resolve_formula_patterns(&mut entry.body, &inner, data);
        }
        Term::The(described, fallback) => {
            let mut inner = scope.clone();
            remove_binder(&mut inner, &described.var);
            resolve_formula_patterns(&mut described.body, &inner, data);
            resolve_term_patterns(fallback, scope, data);
        }
        Term::Cond(condition, first, second) => {
            resolve_formula_patterns(condition, scope, data);
            resolve_term_patterns(first, scope, data);
            resolve_term_patterns(second, scope, data);
        }
        Term::Fold(sequence, identity, bind) => {
            resolve_term_patterns(sequence, scope, data);
            resolve_term_patterns(identity, scope, data);
            let mut inner = scope.clone();
            remove_binder(&mut inner, &bind.entry);
            remove_binder(&mut inner, &bind.acc);
            resolve_term_patterns(&mut bind.body, &inner, data);
        }
        Term::Match(scrutinee, arms) => {
            resolve_term_patterns(scrutinee, scope, data);
            let clauses = match_clauses_for(scrutinee, arms, scope, data);
            if let Some(clauses) = &clauses {
                for arm in arms.iter_mut() {
                    update_match_arm_fields(arm, clauses, data);
                }
            }
            for arm in arms.iter_mut() {
                let inner = match &clauses {
                    Some(clauses) => {
                        let synthetic = ast::Arm::new(
                            arm.constructor.clone(),
                            arm.patterns.clone(),
                            ast::Body::Term((*arm.term).clone()),
                        );
                        arm_scope(scope, &synthetic, clauses, data)
                    }
                    None => scope.clone(),
                };
                resolve_term_patterns(&mut arm.term, &inner, data);
            }
        }
        Term::Let(bind) => {
            resolve_term_patterns(&mut bind.value, scope, data);
            resolve_let_pattern(&mut bind.pattern, &bind.value, scope, data);
            let mut inner = scope.clone();
            for binder in bind.pattern.binders() {
                remove_binder(&mut inner, &binder);
            }
            resolve_term_patterns(&mut bind.body, &inner, data);
        }
    }
}

fn resolve_formula_patterns(
    formula: &mut Formula,
    scope: &BTreeMap<Name, SortName>,
    data: &BTreeMap<Name, Data>,
) {
    match formula {
        Formula::Atom(atom) => match atom {
            Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
                resolve_term_patterns(a, scope, data);
                resolve_term_patterns(b, scope, data);
            }
            Atom::Call(_, args) => {
                for argument in args {
                    resolve_term_patterns(argument, scope, data);
                }
            }
            Atom::Falsum => {}
        },
        Formula::Not(inner) => resolve_formula_patterns(inner, scope, data),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            resolve_formula_patterns(a, scope, data);
            resolve_formula_patterns(b, scope, data);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            resolve_term_patterns(&mut bind.set, scope, data);
            let mut inner = scope.clone();
            remove_binder(&mut inner, &bind.var);
            resolve_formula_patterns(&mut bind.body, &inner, data);
        }
        Formula::Let(bind) => {
            resolve_term_patterns(&mut bind.value, scope, data);
            resolve_let_pattern(&mut bind.pattern, &bind.value, scope, data);
            let mut inner = scope.clone();
            for binder in bind.pattern.binders() {
                remove_binder(&mut inner, &binder);
            }
            resolve_formula_patterns(&mut bind.body, &inner, data);
        }
    }
}

fn resolve_argument_patterns(
    argument: &mut ast::Argument,
    scope: &BTreeMap<Name, SortName>,
    data: &BTreeMap<Name, Data>,
) {
    match &mut argument.value {
        Value::Term(term) => resolve_term_patterns(term, scope, data),
        Value::Formula(formula) => resolve_formula_patterns(formula, scope, data),
    }
}

fn resolve_proof_patterns(
    proof: &mut ast::Proof,
    scope: &BTreeMap<Name, SortName>,
    data: &BTreeMap<Name, Data>,
) {
    for local in &mut proof.locals {
        let mut inner = scope.clone();
        for param in &local.params {
            if let ast::Param::Value {
                name,
                sort: Some(sort),
            } = param
            {
                inner.insert(name.clone(), sort.clone());
            } else {
                remove_binder(&mut inner, param.name());
            }
        }
        match &mut local.body {
            Body::Term(term) => resolve_term_patterns(term, &inner, data),
            Body::Formula(formula) => resolve_formula_patterns(formula, &inner, data),
        }
    }
    for step in &mut proof.steps {
        resolve_formula_patterns(&mut step.statement, scope, data);
        match &mut step.justification {
            Justification::Rule {
                terms, arguments, ..
            } => {
                for term in terms {
                    resolve_term_patterns(term, scope, data);
                }
                for argument in arguments {
                    resolve_argument_patterns(argument, scope, data);
                }
            }
            Justification::Cite { arguments, .. } => {
                for argument in arguments {
                    resolve_argument_patterns(argument, scope, data);
                }
            }
            Justification::Invoked { .. } => {}
            Justification::Block {
                blocks, arguments, ..
            } => {
                for argument in arguments.iter_mut() {
                    resolve_argument_patterns(argument, scope, data);
                }
                for block in blocks.iter_mut() {
                    resolve_proof_patterns(block, scope, data);
                }
            }
        }
    }
}

fn param_scope(params: &[ast::Param]) -> BTreeMap<Name, SortName> {
    let mut scope = BTreeMap::new();
    for param in params {
        if let ast::Param::Value {
            name,
            sort: Some(sort),
        } = param
        {
            scope.insert(name.clone(), sort.clone());
        }
    }
    scope
}

fn resolve_arm_patterns(declarations: &mut [Decl], data: &BTreeMap<Name, Data>) {
    for declaration in declarations {
        match declaration {
            Decl::Def(def) => {
                let scope = param_scope(&def.params);
                match &mut def.body {
                    Body::Term(term) => resolve_term_patterns(term, &scope, data),
                    Body::Formula(formula) => resolve_formula_patterns(formula, &scope, data),
                }
            }
            Decl::Lemma(lemma) => {
                let scope = param_scope(&lemma.params);
                for given in &mut lemma.given {
                    resolve_formula_patterns(&mut given.formula, &scope, data);
                }
                resolve_formula_patterns(&mut lemma.prove, &scope, data);
                match &mut lemma.body {
                    LemmaBody::Proof(proof) | LemmaBody::Both { proof, .. } => {
                        resolve_proof_patterns(proof, &scope, data);
                    }
                    LemmaBody::Import(_) | LemmaBody::Axiom => {}
                }
            }
            Decl::Function(function) => {
                let scope = param_scope(&function.params);
                let matched_sort = function
                    .matched_position()
                    .and_then(|position| match function.params.get(position) {
                        Some(ast::Param::Value {
                            sort: Some(sort), ..
                        }) => Some(sort.clone()),
                        _ => None,
                    });
                let matched_clauses = matched_sort
                    .as_ref()
                    .and_then(|sort| clauses_for_sort(data, sort));
                if let Some(clauses) = &matched_clauses {
                    for arm in &mut function.arms {
                        update_arm_fields(arm, clauses, data);
                    }
                }
                for arm in &mut function.arms {
                    let inner = match &matched_clauses {
                        Some(clauses) => arm_scope(&scope, arm, clauses, data),
                        None => scope.clone(),
                    };
                    match &mut arm.body {
                        Body::Term(term) => resolve_term_patterns(term, &inner, data),
                        Body::Formula(formula) => resolve_formula_patterns(formula, &inner, data),
                    }
                }
                if let Some(decreasing) = &mut function.decreasing {
                    match decreasing {
                        ast::Decreasing::Measure(measure) => {
                            for component in &mut measure.components {
                                resolve_term_patterns(component, &scope, data);
                            }
                        }
                        ast::Decreasing::Relation(_) => {}
                    }
                }
            }
            Decl::Data(declared) => {
                for constructor in &mut declared.constructors {
                    for constraint in &mut constructor.constraints {
                        resolve_term_patterns(&mut constraint.value, &BTreeMap::new(), data);
                    }
                }
            }
            Decl::Relation(relation) => {
                let scope = param_scope(&relation.params);
                for clause in &mut relation.clauses {
                    for premise in &mut clause.premises {
                        resolve_formula_patterns(premise, &scope, data);
                    }
                    for argument in &mut clause.args {
                        resolve_term_patterns(argument, &scope, data);
                    }
                }
            }
            Decl::Quotient(quotient) => {
                for obligation in [&mut quotient.refl, &mut quotient.symm, &mut quotient.trans] {
                    resolve_formula_patterns(&mut obligation.statement, &BTreeMap::new(), data);
                }
                if let Some(canon) = &mut quotient.canon {
                    for obligation in [&mut canon.exists, &mut canon.unique] {
                        resolve_formula_patterns(&mut obligation.statement, &BTreeMap::new(), data);
                    }
                }
            }
            Decl::Symbol(_)
            | Decl::Predicate(_)
            | Decl::Opaque(_)
            | Decl::Carrier(_)
            | Decl::Alias(_)
            | Decl::Module(_)
            | Decl::Use(_) => {}
        }
    }
}
