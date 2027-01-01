//! The statement translation: one elaborated statement to Lean text, and the shapes it refuses. It
//! reads the sorts `kernel::env` unified while it elaborated the tree, so no second walk mints a
//! sort the enclosing `unify` never met.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Atom, Formula, Justification, Name, Ratio, SortName, Term};
use kernel::env::{Env, Recorded};
use kernel::quotient::QuotientInfo;
use kernel::sort::{Nils, Scope, Sort, Sorts};

/// The Lean constant a name is, when Lean already defines the relation: `Perm` is `List.Perm`, so no
/// declaration of it is emitted. The one table, read by the formula translation and the emitter.
pub(crate) fn builtin(name: &str) -> Option<&'static str> {
    [("Perm", "List.Perm")]
        .into_iter()
        .find_map(|(called, constant)| (called == name).then_some(constant))
}

/// The types and parameter sorts a lemma's translation needs.
#[derive(Default)]
pub struct Collected {
    folds: usize,
    types: BTreeSet<u32>,
    parameters: BTreeMap<Name, Vec<Option<Sort>>>,
    /// One Lean type variable per sort name that is a type and not a carrier.
    opaque: BTreeMap<Name, u32>,
    nil: Nils,
}

impl Collected {
    pub fn types(&self) -> &BTreeSet<u32> {
        &self.types
    }

    /// The next fresh fold or match index, one authority for the counter.
    fn next_fold(&mut self) -> usize {
        let index = self.folds;
        self.folds += 1;
        index
    }

    /// The Lean type variable a sort name stands for, minted once per declaration and remembered, so
    /// two occurrences of one name are one type.
    pub fn opaque_type(&mut self, sorts: &mut Sorts, name: &Name) -> u32 {
        if let Some(index) = self.opaque.get(name) {
            return *index;
        }
        let Sort::Var(index) = sorts.fresh() else {
            unreachable!("a fresh sort is a variable")
        };
        self.opaque.insert(name.clone(), index);
        self.types.insert(index);
        index
    }

    /// The type variable already bound to a sort name, when one is.
    pub fn opaque_index(&self, name: &str) -> Option<u32> {
        self.opaque.get(name).copied()
    }

    /// Bind a sort name to a type variable already in the declaration.
    pub fn bind_opaque(&mut self, name: &Name, index: u32) {
        self.opaque.entry(name.clone()).or_insert(index);
        self.types.insert(index);
    }

    /// The sort each argument of a predicate parameter is applied at, if it is applied at all.
    pub fn parameter_sorts(&self, name: &str) -> Option<&[Option<Sort>]> {
        self.parameters.get(name).map(Vec::as_slice)
    }

    /// One element sort for the declaration's `nil`s, because Lean's `List.nil` is one polymorphic
    /// constant: a `nil` the elaboration never fixed takes the sort a later one did, and two that
    /// disagree keep the sorts they had. A cited declaration's instantiation enters here too.
    pub fn nil_sort(&mut self, sorts: &mut Sorts, element: &Sort) -> Sort {
        self.nil.note(sorts, element)
    }

    /// The element sort the declaration's `nil`s are one instantiation of, if it wrote one.
    pub fn nil(&self) -> Option<&Sort> {
        self.nil.element()
    }

    /// Take the declaration's `nil`s and ask each for a type it is written at, then hold the one
    /// instantiation they are for the text: this is the demand `check` makes, at the same sorts.
    pub fn nil_demand(&mut self, sorts: &mut Sorts, recorded: &Recorded) -> Result<(), String> {
        recorded.record_nils(sorts, &mut self.nil);
        self.nil.demand(sorts)
    }

    /// Note that a predicate parameter was applied with an argument at `sort`. One parameter is one
    /// function at one sort, so two applications are unified: an application the elaboration left
    /// open is fixed by the one that is not.
    fn applied(
        &mut self,
        sorts: &mut Sorts,
        name: &Name,
        position: usize,
        arity: usize,
        sort: &Sort,
    ) -> Result<(), String> {
        let sorts_of = self
            .parameters
            .entry(name.clone())
            .or_insert_with(|| vec![None; arity]);
        let held = &mut sorts_of[position];
        match held.clone() {
            Some(found) => {
                sorts.unify(&found, sort).map_err(|_| {
                    format!(
                        "`{name}` is applied at {found} and at {sort}, and a predicate parameter is \
                         one function at one sort"
                    )
                })?;
                *held = Some(sorts.find(sort));
            }
            None => *held = Some(sorts.find(sort)),
        }
        Ok(())
    }
}

/// One statement's translation: the environment, the file's `Sorts`, and the nodes recorded.
pub struct Ctx<'a> {
    env: &'a Env,
    sorts: &'a mut Sorts,
    recorded: &'a Recorded,
    collected: &'a mut Collected,
    /// The Lean name of each imported name, by the short name the file spells it with.
    named: Option<&'a BTreeMap<Name, String>>,
    /// The index variables `of_fn` binds, innermost last, with the Lean name each is read by.
    indices: Vec<(Name, String)>,
    locals: Vec<(Name, String)>,
    carrier_binders: BTreeMap<Name, String>,
    in_function: bool,
}

impl<'a> Ctx<'a> {
    pub fn new(
        env: &'a Env,
        sorts: &'a mut Sorts,
        recorded: &'a Recorded,
        collected: &'a mut Collected,
    ) -> Ctx<'a> {
        Ctx {
            env,
            sorts,
            recorded,
            collected,
            named: None,
            indices: Vec::new(),
            locals: Vec::new(),
            carrier_binders: BTreeMap::new(),
            in_function: false,
        }
    }

    pub fn function_body(&mut self) {
        self.in_function = true;
    }

    /// Whether an index term solved for a constructor's fresh implicit variable is a closed Lean
    /// term here: every name it mentions is a local or a declared sort, and no unsolved
    /// metavariable remains. Only then is the implicit argument written explicitly.
    fn fresh_term_ready(&self, sorts: &Sorts, term: &Term) -> bool {
        match term {
            Term::Var(name) => {
                !sorts.is_meta(name)
                    && (self.locals.iter().any(|(held, _)| held == name)
                        || self.env.constructor(name).is_some()
                        || self.env.datatype(name).is_some())
            }
            Term::Int(_) => true,
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
                self.fresh_term_ready(sorts, a) && self.fresh_term_ready(sorts, b)
            }
            Term::Call(_, args) | Term::Apply(_, args) => {
                args.iter().all(|arg| self.fresh_term_ready(sorts, arg))
            }
            _ => false,
        }
    }

    pub fn push_local(&mut self, name: Name, lean: String) {
        self.locals.push((name, lean));
    }

    pub fn pop_local(&mut self) {
        self.locals.pop();
    }

    /// Spell an imported name by the module namespace that declares it, because the emitted file
    /// imports that module and not the short name a `use` line binds.
    pub fn qualify(&mut self, named: &'a BTreeMap<Name, String>) {
        self.named = Some(named);
    }

    /// The name Lean reads: the qualified one for an imported name, the file's own otherwise.
    fn spell(&self, name: &str) -> String {
        match self.named.and_then(|named| named.get(name)) {
            Some(qualified) => qualified.clone(),
            None => name.to_owned(),
        }
    }

    /// The `Datatype` block a declared sort's names stand at: the file's own, or the declaring
    /// module's for a sort the file imports.
    fn datatypes(&self, name: &str) -> String {
        match self.named {
            Some(named) => crate::emit::datatype_block(named, name),
            None => crate::emit::DATATYPES.to_owned(),
        }
    }

    /// The Lean pattern a field pattern writes, binding each leaf name to a fresh local the arm's
    /// body reads.
    fn bind_pattern(
        &mut self,
        sort: &SortName,
        pattern: &ast::decl::Pattern,
    ) -> Result<String, String> {
        match pattern {
            ast::decl::Pattern::Wild => Ok("_".to_owned()),
            ast::decl::Pattern::Name(binder) => {
                let lean = format!("«match.{}»", self.collected.next_fold());
                self.locals.push((binder.clone(), lean.clone()));
                Ok(lean)
            }
            ast::decl::Pattern::Ctor(name, fields) => {
                let clauses = kernel::env::pattern::clauses_of(self.env.datatypes(), sort)
                    .ok_or_else(|| format!("{name} is a constructor pattern at {sort}"))?;
                let Some(index) = clauses.position(name) else {
                    return Err(format!(
                        "{name} is no constructor of {sort}, and a pattern is written for one"
                    ));
                };
                let clause = clauses.clause(index);
                let mut parts = Vec::with_capacity(fields.len());
                for (written, field) in fields.iter().zip(&clause.fields) {
                    let text = self.bind_pattern(&field.sort, written)?;
                    let text = match written {
                        ast::decl::Pattern::Ctor(_, nested) if !nested.is_empty() => {
                            format!("({text})")
                        }
                        _ => text,
                    };
                    parts.push(text);
                }
                if let Some(target) = self.declared_wrapper_ast_target(sort)
                    && let Some(head) = self.declared_helper_head(&target)
                {
                    if parts.is_empty() {
                        Ok(format!("{head}.{name}"))
                    } else {
                        Ok(format!("{head}.{name} {}", parts.join(" ")))
                    }
                } else {
                    self.pattern_head(&clauses, name, parts)
                }
            }
        }
    }

    /// The Lean constructor application a pattern's head writes, with its field patterns as Lean
    /// arguments: Lean's nested constructor forms for a datatype, `List.nil`/`List.cons`, and a
    /// tuple for a product.
    fn pattern_head(
        &self,
        clauses: &ast::Clauses,
        constructor: &str,
        parts: Vec<String>,
    ) -> Result<String, String> {
        match clauses {
            ast::Clauses::Declared(data) => {
                let Some(ctor) = data
                    .constructors
                    .iter()
                    .find(|ctor| ctor.name == constructor)
                else {
                    return Err(format!(
                        "{constructor} is no constructor of {}, and a match arm is written for one",
                        data.name
                    ));
                };
                let base = format!(
                    "{}.{}.{}",
                    self.datatypes(&data.name),
                    data.emitted_name(),
                    ctor.name
                );
                if parts.is_empty() {
                    Ok(base)
                } else {
                    Ok(format!("{base} {}", parts.join(" ")))
                }
            }
            ast::Clauses::Sequence(_) => match constructor {
                "nil" => Ok("List.nil".to_owned()),
                "cons" if parts.len() == 2 => Ok(format!("List.cons {} {}", parts[0], parts[1])),
                "cons" => Ok("List.cons".to_owned()),
                other => Err(format!(
                    "{other} is no constructor of the sequence, and a match arm is written for one"
                )),
            },
            ast::Clauses::Product(..) => Ok(format!("({})", parts.join(", "))),
            ast::Clauses::Integer => Ok(constructor.to_owned()),
        }
    }

    /// The Lean pattern of one arm's top-level constructor and nested field patterns, with a
    /// synthetic indexed field bound to the scrutinee's own index text and written `_`.
    fn arm_pattern(
        &mut self,
        clauses: &ast::Clauses,
        constructor: &str,
        patterns: &[ast::decl::Pattern],
        synthetic: &[Option<String>],
    ) -> Result<String, String> {
        let Some(index) = clauses.position(constructor) else {
            return Err(format!(
                "{constructor} is no constructor of {}, and a match arm is written for one",
                clauses.name()
            ));
        };
        let clause = clauses.clause(index);
        let mut parts = Vec::with_capacity(patterns.len());
        for (position, (written, field)) in patterns.iter().zip(&clause.fields).enumerate() {
            if let ast::decl::Pattern::Name(binder) = written
                && let Some(lean) = synthetic.get(position).and_then(Clone::clone)
            {
                self.locals.push((binder.clone(), lean));
                parts.push("_".to_owned());
                continue;
            }
            let text = self.bind_pattern(&field.sort, written)?;
            let text = match written {
                ast::decl::Pattern::Ctor(_, nested) if !nested.is_empty() => format!("({text})"),
                _ => text,
            };
            parts.push(text);
        }
        self.pattern_head(clauses, constructor, parts)
    }

    /// Note the Lean binder a carrier sort's open index term reads when a formula binds one.
    pub fn note_carrier_binder(&mut self, sort: &Sort, lean: &str) {
        if let Sort::Opaque(name) = self.sorts.find(sort)
            && self.env.datatype(&name).is_none()
            && self.env.is_carrier(&name)
        {
            self.carrier_binders.insert(name, lean.to_owned());
        }
    }

    /// An index term of an indexed family as Lean's expression at its index sort: arithmetic over
    /// `ℤ`, or constructor applications at a declared parameterless data sort. `component` selects
    /// the index sort of the tuple's component.
    fn index_term(&mut self, family: &Name, component: usize, term: &Term) -> String {
        let parameter = match self.env.datatype(family) {
            Some(data) => data
                .value_params
                .get(component)
                .or_else(|| {
                    data.indices
                        .get(component.saturating_sub(data.value_params.len()))
                })
                .cloned(),
            None => None,
        };
        let index_sort = parameter
            .as_ref()
            .and_then(|index| {
                self.env
                    .datatype(family)
                    .and_then(|data| data.index_data(index, self.env.datatypes().all()))
            })
            .cloned();
        let term = match parameter.as_ref().map(|index| &index.sort) {
            Some(SortName::Opaque(carrier)) => self.resolve_carrier_index(carrier, term),
            _ => term.clone(),
        };
        self.index_term_in(index_sort.as_ref(), &term)
    }

    fn resolve_carrier_index(&self, carrier: &Name, term: &Term) -> Term {
        match term {
            Term::Var(name) if self.sorts.is_meta(name) => self
                .carrier_binders
                .get(carrier)
                .map(|lean| Term::Var(lean.clone()))
                .unwrap_or_else(|| term.clone()),
            Term::Add(a, b) => Term::Add(
                self.resolve_carrier_index(carrier, a).boxed(),
                self.resolve_carrier_index(carrier, b).boxed(),
            ),
            Term::Sub(a, b) => Term::Sub(
                self.resolve_carrier_index(carrier, a).boxed(),
                self.resolve_carrier_index(carrier, b).boxed(),
            ),
            Term::Mul(a, b) => Term::Mul(
                self.resolve_carrier_index(carrier, a).boxed(),
                self.resolve_carrier_index(carrier, b).boxed(),
            ),
            Term::Call(name, args) => Term::Call(
                name.clone(),
                args.iter()
                    .map(|arg| self.resolve_carrier_index(carrier, arg))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    fn index_term_in(&self, index_sort: Option<&ast::Data>, term: &Term) -> String {
        let constructor = |name: &str| {
            index_sort.and_then(|sort| {
                sort.constructors
                    .iter()
                    .find(|constructor| sort.term_name(constructor) == name)
                    .map(|constructor| (sort, constructor))
            })
        };
        match term {
            Term::Var(name) => {
                if let Some((sort, constructor)) = constructor(name)
                    && constructor.fields.is_empty()
                {
                    return format!(
                        "{}.{}.{}",
                        self.datatypes(&sort.name),
                        sort.emitted_name(),
                        constructor.name
                    );
                }
                if let Some(lean) = self
                    .locals
                    .iter()
                    .rev()
                    .find_map(|(held, lean)| (held == name).then_some(lean.as_str()))
                {
                    return lean.to_owned();
                }
                name.clone()
            }
            Term::Int(value) => value.to_string(),
            Term::Add(a, b) => format!(
                "({} + {})",
                self.index_term_in(index_sort, a),
                self.index_term_in(index_sort, b)
            ),
            Term::Sub(a, b) => format!(
                "({} - {})",
                self.index_term_in(index_sort, a),
                self.index_term_in(index_sort, b)
            ),
            Term::Mul(a, b) => format!(
                "({} * {})",
                self.index_term_in(index_sort, a),
                self.index_term_in(index_sort, b)
            ),
            Term::Call(name, args) => {
                if let Some((sort, constructor)) = constructor(name) {
                    let mut text = format!(
                        "{}.{}.{}",
                        self.datatypes(&sort.name),
                        sort.emitted_name(),
                        constructor.name
                    );
                    for arg in args {
                        let rendered = self.index_term_in(index_sort, arg);
                        text.push(' ');
                        if rendered.contains(' ') {
                            text.push_str(&format!("({rendered})"));
                        } else {
                            text.push_str(&rendered);
                        }
                    }
                    return text;
                }
                let mut text = self.spell(name);
                for arg in args {
                    let rendered = self.index_term_in(index_sort, arg);
                    text.push(' ');
                    if rendered.contains(' ') {
                        text.push_str(&format!("({rendered})"));
                    } else {
                        text.push_str(&rendered);
                    }
                }
                text
            }
            other => other.to_string(),
        }
    }

    /// Whether `name` is an index an enclosing `of_fn` binds, and no binder inside it shadows it.
    /// The Lean name an index an enclosing `of_fn` binds is read by, when no binder inside it
    /// shadows that name.
    fn indexes(&self, name: &str) -> Option<&str> {
        self.indices
            .iter()
            .find_map(|(held, lean)| (held == name).then_some(lean.as_str()))
    }

    /// The names an enclosing `of_fn` binds, less the ones a binder named `var` shadows: the index
    /// stack a body below that binder is translated against.
    fn without(&self, var: &str) -> Vec<(Name, String)> {
        self.indices
            .iter()
            .filter(|(held, _)| held != var)
            .cloned()
            .collect()
    }

    /// A statement, at no sort of its own.
    pub fn formula(&mut self, formula: &Formula) -> Result<String, String> {
        Ok(match formula {
            Formula::Atom(atom) => self.atom(atom)?,
            Formula::Not(inner) => format!("¬({})", self.formula(inner)?),
            Formula::And(a, b) => format!("({}) ∧ ({})", self.formula(a)?, self.formula(b)?),
            Formula::Or(a, b) => format!("({}) ∨ ({})", self.formula(a)?, self.formula(b)?),
            Formula::Imply(a, b) => format!("({}) → ({})", self.formula(a)?, self.formula(b)?),
            Formula::All(bind) => {
                let element = self.element_of(&bind.set)?;
                let set = self.term(&bind.set, &Sort::Set(Box::new(element.clone())))?;
                let saved = self.carrier_binders.clone();
                self.note_carrier_binder(&element, &bind.var);
                let body = self.beneath(&bind.var, |ctx| ctx.formula(&bind.body))?;
                self.carrier_binders = saved;
                if is_sequence_constant(&bind.set) {
                    format!("∀ {} : {}, {}", bind.var, self.sort(&element)?, body)
                } else {
                    format!("∀ {}, {} ∈ {} → ({})", bind.var, bind.var, set, body)
                }
            }
            Formula::Some(bind) => {
                let element = self.element_of(&bind.set)?;
                let set = self.term(&bind.set, &Sort::Set(Box::new(element.clone())))?;
                let saved = self.carrier_binders.clone();
                self.note_carrier_binder(&element, &bind.var);
                let body = self.beneath(&bind.var, |ctx| ctx.formula(&bind.body))?;
                self.carrier_binders = saved;
                format!("∃ {}, {} ∈ {} ∧ ({})", bind.var, bind.var, set, body)
            }
            Formula::Let(bind) => {
                let body = kernel::subst::expand_formula_let(
                    &bind.pattern,
                    &bind.value,
                    &bind.body,
                    &mut kernel::subst::Fresh::default(),
                );
                self.formula(&body)?
            }
        })
    }

    /// The text a body below a binder named `var` is translated to, with the indices that binder
    /// shadows taken off the stack for the duration: an occurrence below it is that binder's.
    fn beneath(
        &mut self,
        var: &str,
        write: impl FnOnce(&mut Self) -> Result<String, String>,
    ) -> Result<String, String> {
        let shadowed = self.without(var);
        let held = std::mem::replace(&mut self.indices, shadowed);
        let written = write(self);
        self.indices = held;
        written
    }

    /// The Lean term for the universe set of a sort, spelled as the source sort constant translates:
    /// a set former over a constant is its comprehension definition when one is in scope.
    fn universe_set(&mut self, at: &Sort) -> Result<String, String> {
        let at = self.sorts.find(at);
        match &at {
            Sort::Set(inner) if self.env.defines("Power_set") => {
                let inner = self.universe_set(inner)?;
                Ok(format!(
                    "{{S ∈ (Set.univ : Set (Set _)) | ∀ x, x ∈ S → (x ∈ {inner})}}"
                ))
            }
            Sort::Set(inner) => Ok(format!("𝒫 {}", self.universe_set(inner)?)),
            Sort::Product(left, right) if self.env.defines("Pair_set") => {
                let first = self.universe_set(left)?;
                let second = self.universe_set(right)?;
                let product = self.sort(&at)?;
                Ok(format!(
                    "{{p ∈ (Set.univ : Set ({product})) | ∃ a, a ∈ {first} ∧ (∃ b, b ∈ {second} ∧ (p = (Prod.mk a b)))}}"
                ))
            }
            Sort::Product(left, right) => Ok(format!(
                "({} ×ˢ {})",
                self.universe_set(left)?,
                self.universe_set(right)?
            )),
            _ => {
                let text = self.sort(&at)?;
                Ok(format!("(Set.univ : Set ({text}))"))
            }
        }
    }

    /// A term at the sort of the position it fills, with every coercion and every grouping written.
    pub fn term(&mut self, term: &Term, at: &Sort) -> Result<String, String> {
        let at = self.sorts.find(at);
        if let Some(own) = self.narrower(term, &at)? {
            return Ok(format!(
                "(↑{} : {})",
                self.term(term, &own)?,
                self.sort(&at)?
            ));
        }
        if let Term::Var(name) = term
            && let Some(lean) = self
                .locals
                .iter()
                .rev()
                .find_map(|(held, lean)| (held == name).then_some(lean.as_str()))
        {
            return Ok(lean.to_owned());
        }
        Ok(match term {
            Term::Var(name) if self.indexes(name).is_some() => {
                let lean = self
                    .indexes(name)
                    .expect("an index is bound by an enclosing of_fn");
                format!("((↑{lean} : ℤ))")
            }
            Term::Var(name) if self.env.constructor(name).is_some() => {
                self.constructor(name, &[], Some(&at))?
            }
            Term::Var(name) if self.env.datatype(name).is_some() => {
                let element = self.declared_set_element(name, &at);
                let set = self.sort(&Sort::Set(Box::new(element)))?;
                format!("(Set.univ : {set})")
            }
            Term::Opaque(name) if self.env.datatype(name).is_some() => {
                let element = self.declared_set_element(name, &at);
                let set = self.sort(&Sort::Set(Box::new(element)))?;
                format!("(Set.univ : {set})")
            }
            Term::Var(name) if self.env.function(name).is_some() => {
                return Err(format!(
                    "`{name}` is a definition, so it is applied to its arguments and never a term on \
                     its own"
                ));
            }
            Term::Var(name) => name.clone(),
            Term::Call(name, fields) if self.env.constructor(name).is_some() => {
                self.constructor(name, fields, Some(&at))?
            }
            Term::Call(name, fields)
                if name == "Nth" && self.env.function(name).is_some() && fields.len() == 3 =>
            {
                self.nth_text(&fields[0], &fields[1], &fields[2])?
            }
            Term::Call(name, fields) if self.env.function(name).is_some() => {
                let signature = self
                    .env
                    .function(name)
                    .cloned()
                    .expect("the definition is declared");
                let Some(_) = signature.result else {
                    return Err(format!(
                        "`{name}` is a defined predicate, so its application is a statement, not a \
                         term"
                    ));
                };
                let mut bound = BTreeMap::new();
                for (argument, formal) in fields.iter().zip(&signature.arguments) {
                    if let kernel::function::Formal::Value(wanted) = formal {
                        let found = self.own(argument)?;
                        kernel::function::match_formal(
                            wanted,
                            &found,
                            &signature.parameters,
                            &mut bound,
                            self.sorts,
                        )?;
                    }
                }
                let mut text = self.spell(name);
                for (argument, formal) in fields.iter().zip(&signature.arguments) {
                    let kernel::function::Formal::Value(wanted) = formal else {
                        let Term::Var(named) = argument else {
                            return Err(format!(
                                "`{name}` takes a predicate, and `{argument}` is no predicate's name"
                            ));
                        };
                        text.push_str(&format!(" ({})", self.spell(named)));
                        continue;
                    };
                    let wanted =
                        kernel::function::substitute_sort(wanted, &bound, &signature.parameters);
                    text.push_str(&self.argument(argument, &wanted)?);
                }
                if let Some(own) = self.recorded.term(term, self.sorts)
                    && matches!(self.sorts.find(&own), Sort::Indexed(..))
                    && (!self.in_function || self.sort_bound(&own))
                {
                    let sort = self.sort(&own)?;
                    format!("({text} : {sort})")
                } else {
                    text
                }
            }
            Term::Call(name, fields) if self.env.quotient_of_map(name).is_some() => {
                let map = self
                    .env
                    .quotient_of_map(name)
                    .cloned()
                    .expect("the class map is declared");
                let actual = fields
                    .first()
                    .and_then(|argument| self.recorded.term(argument, self.sorts))
                    .unwrap_or_else(|| self.env.sort_of_name(&map.base));
                let base = self.quotient_base_sort(&map, &actual);
                let mut text = self.spell(name);
                for argument in fields {
                    text.push_str(&self.argument(argument, &base)?);
                }
                text
            }
            Term::Call(name, fields) if self.env.quotient_of_rep(name).is_some() => {
                let representative = self
                    .env
                    .quotient_of_rep(name)
                    .cloned()
                    .expect("the representative is declared");
                let class = fields
                    .first()
                    .and_then(|argument| self.recorded.term(argument, self.sorts))
                    .unwrap_or_else(|| self.env.sort_of_name(&representative.sort()));
                let mut text = self.spell(name);
                for argument in fields {
                    text.push_str(&self.argument(argument, &class)?);
                }
                text
            }
            Term::Call(name, fields) if self.env.datatype(name).is_some() => {
                let data = self
                    .env
                    .datatype(name)
                    .expect("the branch read a declared sort");
                if fields.len() != data.params.len() + data.term_arity() {
                    return Err(format!(
                        "{name} is applied to {} argument(s), and it takes {}",
                        fields.len(),
                        data.params.len() + data.term_arity()
                    ));
                }
                let sort_args: Vec<Sort> = fields[..data.params.len()]
                    .iter()
                    .map(|argument| self.term_sort_argument(argument))
                    .collect::<Result<_, _>>()?;
                let element = if data.parameterised() {
                    let indices = fields[data.params.len()..].to_vec();
                    Sort::Indexed(name.clone(), sort_args, indices)
                } else if data.params.is_empty() {
                    Sort::Opaque(name.clone())
                } else {
                    Sort::Applied(name.clone(), sort_args)
                };
                let element = self.sort_argument(&element)?;
                format!("(Set.univ : Set {element})")
            }
            Term::Call(name, fields) if self.env.quotient(name).is_some() => {
                let quotient = self
                    .env
                    .quotient(name)
                    .expect("the quotient sort is declared")
                    .clone();
                let total = quotient.params.len() + quotient.value_params.len();
                if fields.len() != total {
                    return Err(format!(
                        "{name} is applied to {} argument(s), and it takes {}",
                        fields.len(),
                        total
                    ));
                }
                let leading = quotient.params.len();
                let sort_args: Vec<Sort> = fields[..leading]
                    .iter()
                    .map(|argument| self.term_sort_argument(argument))
                    .collect::<Result<_, _>>()?;
                let element = if quotient.value_params.is_empty() {
                    if quotient.params.is_empty() {
                        Sort::Opaque(name.clone())
                    } else {
                        Sort::Applied(name.clone(), sort_args)
                    }
                } else {
                    Sort::Indexed(name.clone(), sort_args, fields[leading..].to_vec())
                };
                let element = self.sort_argument(&element)?;
                format!("(Set.univ : Set {element})")
            }
            Term::Call(name, _) => {
                return Err(format!("`{name}` is a macro and was not unfolded"));
            }
            Term::Apply(name, args) => {
                let mut text = self.spell(name);
                for argument in args {
                    let sort = self.own(argument)?;
                    text.push_str(&self.argument(argument, &sort)?);
                }
                text
            }
            Term::Int(value) => format!("({value} : {})", self.numeric(&at)?),
            Term::Rat(ratio) => self.rational(ratio, &at)?,
            Term::Imag(ratio) => self.imaginary(ratio)?,
            Term::Ints
            | Term::Rats
            | Term::Reals
            | Term::Complexes
            | Term::Any
            | Term::Opaque(_) => {
                let named = ast::sort::constant_sort(term).expect("a set constant names one sort");
                let element = self.sort_argument(&sort_name(&named)?)?;
                format!("(Set.univ : Set {element})")
            }
            Term::Empty => {
                let element = self.element(&at)?;
                self.empty_set(&element)?
            }
            Term::Add(a, b) => format!("({} + {})", self.term(a, &at)?, self.term(b, &at)?),
            Term::Mul(a, b) => format!("({} * {})", self.term(a, &at)?, self.term(b, &at)?),
            Term::Sub(a, b) => match self.sorts.find(&at) {
                Sort::Set(_) => format!("({} \\ {})", self.term(a, &at)?, self.term(b, &at)?),
                Sort::Seq(_) => {
                    return Err(format!(
                        "`{term}` is at {at}, which is neither a set nor a number"
                    ));
                }
                Sort::Var(_) => return Err(refuse_set_or_number(term)),
                found if found.is_number() => {
                    format!("({} - {})", self.term(a, &at)?, self.term(b, &at)?)
                }
                found => {
                    return Err(format!(
                        "`{term}` is at {found}, which is neither a set nor a number"
                    ));
                }
            },
            Term::Union(a, b) => {
                let at = self.set_sort(&at, term)?;
                format!("({} ∪ {})", self.term(a, &at)?, self.term(b, &at)?)
            }
            Term::Inter(a, b) => {
                let at = self.set_sort(&at, term)?;
                format!("({} ∩ {})", self.term(a, &at)?, self.term(b, &at)?)
            }
            Term::Power(inner) => {
                let element = self.element(&at)?;
                let inner = self.term(inner, &element)?;
                format!("𝒫 {inner}")
            }
            Term::Universe(witness) => {
                let sort = self.own(witness)?;
                let element = self.element(&sort)?;
                let base = self.sort(&element)?;
                format!("(Set.univ : Set ({base}))")
            }
            Term::PairSet(left, right) => {
                let first = self.element_of(left)?;
                let second = self.element_of(right)?;
                format!(
                    "({} ×ˢ {})",
                    self.term(left, &Sort::Set(Box::new(first)))?,
                    self.term(right, &Sort::Set(Box::new(second)))?
                )
            }
            Term::Pair(first, second) => {
                let found = self.sorts.find(&at);
                let Sort::Product(left, right) = found else {
                    return Err(format!("`{term}` is at {found}, and not a product"));
                };
                format!(
                    "(Prod.mk ({}) ({}))",
                    self.term(first, &left)?,
                    self.term(second, &right)?
                )
            }
            Term::SUnion(inner) => {
                let union = self.set_sort(&at, term)?;
                let family = Sort::Set(Box::new(union));
                let inner = self.term(inner, &family)?;
                format!("(Set.sUnion {inner})")
            }
            Term::Seq(_) => {
                let named = ast::sort::constant_sort(term).expect("a set constant names one sort");
                format!(
                    "(Set.univ : Set {})",
                    self.sort_argument(&sort_name(&named)?)?
                )
            }
            Term::Nil => {
                let found = self.sorts.find(&at);
                let Sort::Seq(element) = found else {
                    return Err(format!("`nil` is at {found}, and not a sequence"));
                };
                let held = self.collected.nil_sort(self.sorts, &element);
                let _ = self.sorts.unify(&at, &Sort::Seq(Box::new(held.clone())));
                match self.sorts.find(&at) {
                    Sort::Seq(inner) if !matches!(self.sorts.find(&inner), Sort::Var(_)) => {
                        if let Some((head, type_text)) = self.seq_helper(&inner)? {
                            format!("({head}.nil : {type_text})")
                        } else {
                            format!("([] : List {})", self.sort_argument(&inner)?)
                        }
                    }
                    _ => "[]".to_owned(),
                }
            }
            Term::Cons(head, tail) => {
                let found = self.sorts.find(&at);
                let Sort::Seq(element) = found else {
                    return Err(format!("`cons` is at {found}, and not a sequence"));
                };
                if let Some((full_head, _)) = self.seq_helper(&element)? {
                    format!(
                        "({full_head}.cons{}{})",
                        self.argument(head, &element)?,
                        self.argument(tail, &at)?
                    )
                } else {
                    format!(
                        "(List.cons{}{})",
                        self.argument(head, &element)?,
                        self.argument(tail, &at)?
                    )
                }
            }
            Term::Product(inner) => {
                let element = self.own(inner)?;
                format!("(List.prod{})", self.argument(inner, &element)?)
            }
            Term::Length(inner) => {
                let sequence = self.own(inner)?;
                if self.env.function("Length").is_some() {
                    format!(
                        "({}{})",
                        self.spell("Length"),
                        self.argument(inner, &sequence)?
                    )
                } else {
                    format!("(Ledger.length{})", self.argument(inner, &sequence)?)
                }
            }
            Term::Nth(list, index, fallback) => self.nth_text(list, index, fallback)?,
            Term::Append(left, right) => {
                let element = self.own(left)?;
                let other = self.own(right)?;
                if self.env.function("Append").is_some() {
                    format!(
                        "({}{}{})",
                        self.spell("Append"),
                        self.argument(left, &element)?,
                        self.argument(right, &other)?
                    )
                } else {
                    format!(
                        "(List.append{}{})",
                        self.argument(left, &element)?,
                        self.argument(right, &other)?
                    )
                }
            }
            Term::Repeat(head, count) => {
                let found = self.sorts.find(&at);
                let Sort::Seq(element) = found else {
                    return Err(format!("`repeat` is at {found}, and not a sequence"));
                };
                if self.env.function("Repeat").is_some() {
                    format!(
                        "({}{}{})",
                        self.spell("Repeat"),
                        self.argument(head, &element)?,
                        self.argument(count, &Sort::Int)?
                    )
                } else {
                    let held = self.term(count, &Sort::Int)?;
                    format!(
                        "(List.replicate ({held}).toNat{})",
                        self.argument(head, &element)?
                    )
                }
            }
            Term::Gfold(carrier, op, identity, sequence) => {
                let sequence_sort = self.own(sequence)?;
                let Sort::Seq(element) = self.sorts.find(&sequence_sort) else {
                    return Err(format!(
                        "`gfold` folds a sequence, and `{sequence}` is {sequence_sort}"
                    ));
                };
                let element = *element;
                let carrier_sort = Sort::Set(Box::new(element.clone()));
                let op_sort = Sort::Set(Box::new(Sort::Seq(Box::new(element.clone()))));
                format!(
                    "(Ledger.gfold{}{}{}{})",
                    self.argument(carrier, &carrier_sort)?,
                    self.argument(op, &op_sort)?,
                    self.argument(identity, &element)?,
                    self.argument(sequence, &sequence_sort)?
                )
            }
            Term::Powers(carrier, op, identity, head, count) => {
                let element = Sort::Set(Box::new(Sort::Int));
                let carrier_sort = Sort::Set(Box::new(element.clone()));
                let op_sort = Sort::Set(Box::new(Sort::Seq(Box::new(element.clone()))));
                format!(
                    "(Ledger.powSeq{}{}{}{}{})",
                    self.argument(carrier, &carrier_sort)?,
                    self.argument(op, &op_sort)?,
                    self.argument(identity, &element)?,
                    self.argument(head, &element)?,
                    self.argument(count, &Sort::Int)?
                )
            }
            Term::OfFn(count, index) => {
                let found = self.sorts.find(&at);
                let Sort::Seq(element) = found else {
                    return Err(format!("`of_fn` is at {found}, and not a sequence"));
                };
                let held = self.term(count, &Sort::Int)?;
                // Guillemets, which no ledger name spells, so no name the body reads shadows it.
                let lean = format!("«{}:of_fn»", index.var);
                self.indices.push((index.var.clone(), lean.clone()));
                let body = self.term(&index.body, &element);
                self.indices.pop();
                format!("(List.ofFn (fun {lean} : Fin ({held}).toNat => {}))", body?)
            }
            Term::Filter(sequence, entry) => {
                let found = self.sorts.find(&at);
                let Sort::Seq(ref element) = found else {
                    return Err(format!("`filter` is at {found}, and not a sequence"));
                };
                let helper = self.seq_helper(element)?;
                let sequence = self.term(sequence, &at)?;
                let body = self.beneath(&entry.var, |ctx| ctx.formula(&entry.body))?;
                match helper {
                    Some((full_head, _)) => format!(
                        "({full_head}_filter (fun {} => {body}) {sequence})",
                        entry.var
                    ),
                    None => format!("(Ledger.filter {sequence} (fun {} => {body}))", entry.var),
                }
            }
            Term::Comprehend(bind) => {
                let set = match &bind.set {
                    Term::Universe(witness) => {
                        let base = match witness.as_ref() {
                            Term::Power(_) => "Set _".to_owned(),
                            Term::PairSet(..) | Term::Union(..) | Term::SUnion(_) => {
                                let element = self.element(&at)?;
                                self.sort(&element)?
                            }
                            _ => {
                                let sort = self.own(witness)?;
                                let element = self.element(&sort)?;
                                self.sort(&element)?
                            }
                        };
                        format!("(Set.univ : Set ({base}))")
                    }
                    _ => self.term(&bind.set, &at)?,
                };
                let body = self.beneath(&bind.var, |ctx| ctx.formula(&bind.body))?;
                format!("{{{} ∈ {} | {}}}", bind.var, set, body)
            }
            Term::The(described, fallback) => {
                let body = self.beneath(&described.var, |ctx| ctx.formula(&described.body))?;
                let var = described.var.as_str();
                let other = format!("«{var}#the»");
                let at = self.sorts.find(&at);
                let sort_text = self.sort(&at)?;
                let set = self.universe_set(&at)?;
                // The uniqueness binder is an `all` at the sort: a sequence's binds typed.
                let unique = if typed_binder(&at) {
                    format!(
                        "∀ {other} : {sort_text}, (((fun {var} => ({body})) {other}) → ({other} = {var}))"
                    )
                } else {
                    format!(
                        "∀ {other}, {other} ∈ {set} → (((fun {var} => ({body})) {other}) → ({other} = {var}))"
                    )
                };
                let fallback = self.term(fallback, &at)?;
                format!(
                    "(if «the:h» : (∃ {var} : {sort_text}, {var} ∈ {set} ∧ (({body}) ∧ {unique})) then \
                     Classical.choose «the:h» else {fallback})"
                )
            }
            Term::Cond(condition, first, second) => {
                let condition = self.formula(condition)?;
                let first = self.term(first, &at)?;
                let second = self.term(second, &at)?;
                format!("(if {condition} then {first} else {second})")
            }
            Term::Match(scrutinee, arms) => {
                let scrutinee_sort = self.own(scrutinee)?;
                let scrutinee_text = self.term(scrutinee, &scrutinee_sort)?;
                let found = self.sorts.find(&scrutinee_sort);
                let clauses = self.env.match_clauses(&found, self.sorts)?;
                let scrutinee_head = if clauses.integer() {
                    None
                } else {
                    clauses.of_term(scrutinee)
                };
                let scrutinee_var = match scrutinee.as_ref() {
                    Term::Var(name) if scrutinee_head.is_none() => Some(name.clone()),
                    _ => None,
                };
                let index_texts: Vec<String> = match &found {
                    Sort::Indexed(family, _, indices) => indices
                        .iter()
                        .enumerate()
                        .map(|(component, index)| self.index_term(family, component, index))
                        .collect(),
                    _ => Vec::new(),
                };
                let affine_absurd = arms.iter().any(|arm| matches!(&*arm.term, Term::Absurd))
                    && match &found {
                        Sort::Indexed(name, _, indices) if indices.len() == 1 => {
                            self.env.datatype(name).is_some_and(|data| {
                                data.params.is_empty()
                                    && data.value_params.is_empty()
                                    && data.indices.len() == 1
                                    && matches!(data.indices[0].sort, ast::SortName::Int)
                            })
                        }
                        _ => false,
                    };
                let mut patterns = Vec::with_capacity(arms.len());
                let mut generalized_patterns = Vec::with_capacity(arms.len());
                for arm in arms {
                    if matches!(&*arm.term, Term::Absurd) {
                        if affine_absurd {
                            let synthetic = vec![None; arm.patterns.len()];
                            let pattern = self.arm_pattern(
                                &clauses,
                                &arm.constructor,
                                &arm.patterns,
                                &synthetic,
                            )?;
                            generalized_patterns
                                .push(format!("| {pattern} => fun h => False.elim (by omega)"));
                        }
                        continue;
                    }
                    let before = self.locals.len();
                    let mut synthetic = vec![None; arm.patterns.len()];
                    if let Sort::Indexed(family, _, _) = &found
                        && let Some(data) = self.env.datatype(family)
                        && let Some(constructor) = data
                            .constructors
                            .iter()
                            .find(|constructor| constructor.name == arm.constructor)
                    {
                        for (position, (pattern, field)) in
                            arm.patterns.iter().zip(&constructor.fields).enumerate()
                        {
                            if !matches!(pattern, ast::decl::Pattern::Name(_)) {
                                continue;
                            }
                            let Some(variable) = &field.index_var else {
                                continue;
                            };
                            let component = constructor
                                .constraints
                                .iter()
                                .position(|constraint| {
                                    term_contains_var(&constraint.value, variable)
                                })
                                .unwrap_or(0);
                            synthetic[position] =
                                Some(index_texts.get(component).cloned().unwrap_or_default());
                        }
                    }
                    let pattern =
                        self.arm_pattern(&clauses, &arm.constructor, &arm.patterns, &synthetic);
                    let mut head_bindings: Vec<(ast::Name, ast::Term)> = Vec::new();
                    if let Some((head_index, head_fields)) = &scrutinee_head
                        && clauses.position(&arm.constructor) == Some(*head_index)
                    {
                        let (matched, values) = kernel::env::pattern::match_arm_values(
                            self.env.datatypes(),
                            &clauses,
                            &arm.constructor,
                            &arm.patterns,
                            head_fields,
                        );
                        if matches!(matched, kernel::env::pattern::Matched::Yes)
                            && values.len() == arm.binders.len()
                        {
                            for (binder, value) in arm.binders.iter().cloned().zip(values) {
                                let same = matches!(&value, Term::Var(name) if name == &binder);
                                if !same {
                                    head_bindings.push((binder, value));
                                }
                            }
                        }
                    }
                    let saved = self.sorts.refinements().to_vec();
                    if let Some(var) = &scrutinee_var
                        && !arm.binders.contains(var)
                    {
                        let pattern = kernel::env::pattern::arm_term(
                            self.env.datatypes(),
                            &clauses,
                            &arm.constructor,
                            &arm.patterns,
                        )?;
                        self.sorts.refine(var.clone(), pattern);
                    }
                    for (binder, value) in &head_bindings {
                        self.sorts.refine(binder.clone(), value.clone());
                    }
                    let arm_at = self.env.normalize_sort_indices(self.sorts, &at);
                    let body = self.term(&arm.term, &arm_at);
                    self.sorts.restore_refinements(saved);
                    while self.locals.len() > before {
                        self.locals.pop();
                    }
                    let body = body?;
                    let pattern = pattern?;
                    if affine_absurd {
                        generalized_patterns.push(format!("| {pattern} => fun _ => {body}"));
                    }
                    patterns.push(format!("| {pattern} => {body}"));
                }
                if affine_absurd {
                    let Sort::Indexed(family, _, _) = &found else {
                        unreachable!("affine absurd is on an indexed sort")
                    };
                    let data = self
                        .env
                        .datatype(family)
                        .ok_or_else(|| format!("{family} is no declared sort"))?;
                    let target = index_texts
                        .first()
                        .cloned()
                        .unwrap_or_else(|| "0".to_owned());
                    let result_text = self.sort(&at)?;
                    format!(
                        "(let «match.aux» («match.idx» : ℤ) (s' : {}.{} «match.idx») : \
                         «match.idx» = ({target}) → {result_text} := match s' with {} ; \
                         «match.aux» ({target}) {scrutinee_text} rfl)",
                        self.datatypes(family),
                        data.emitted_name(),
                        generalized_patterns.join(" ")
                    )
                } else if patterns.is_empty() {
                    if !self.in_function || self.sort_bound(&at) {
                        let at_text = self.sort(&at)?;
                        format!("(nomatch {scrutinee_text} : {at_text})")
                    } else {
                        format!("(nomatch {scrutinee_text})")
                    }
                } else if !self.in_function || self.sort_bound(&at) {
                    let at_text = self.sort(&at)?;
                    format!(
                        "(match {scrutinee_text} with {} : {at_text})",
                        patterns.join(" ")
                    )
                } else {
                    format!("(match {scrutinee_text} with {})", patterns.join(" "))
                }
            }
            Term::Fold(sequence, identity, bind) => {
                let container = self.own(sequence)?;
                let container = self.sorts.find(&container);
                let identity = self.term(identity, &at)?;
                let entry = format!("«fold.{}»", self.collected.next_fold());
                let acc = format!("«fold.{}»", self.collected.next_fold());
                match container {
                    Sort::Seq(ref element) => {
                        let helper = self.seq_helper(element)?;
                        if let Some((full_head, _)) = helper {
                            let data = match self.sorts.find(element) {
                                Sort::Indexed(name, _, _) => self.env.datatype(&name).cloned(),
                                _ => None,
                            }
                            .ok_or_else(|| {
                                "a sequence container field has no declared family".to_owned()
                            })?;
                            let tag = self.collected.next_fold();
                            let k_names: Vec<String> = (0..data.indices.len())
                                .map(|component| format!("«fold.{tag}.k{component}»"))
                                .collect();
                            let index_types: Vec<String> = data
                                .indices
                                .iter()
                                .map(|index| {
                                    let sort = sort_name(&index.sort)?;
                                    self.sort(&sort)
                                })
                                .collect::<Result<_, _>>()?;
                            let implicit_binders: String = k_names
                                .iter()
                                .zip(&index_types)
                                .map(|(k, sort)| format!("{{{k} : {sort}}} "))
                                .collect();
                            if self.in_function {
                                let go = format!("«fold.{tag}.go»");
                                let x = format!("«fold.{tag}.f0»");
                                let xs = format!("«fold.{tag}.f1»");
                                let mut helper_type = full_head.clone();
                                for parameter in &data.params {
                                    let index = self.collected.opaque_type(self.sorts, parameter);
                                    helper_type.push_str(&format!(" α{index}"));
                                }
                                for k in &k_names {
                                    helper_type.push(' ');
                                    helper_type.push_str(k);
                                }
                                let result = self.sort(&at)?;
                                self.locals.push((bind.entry.clone(), x.clone()));
                                self.locals.push((bind.acc.clone(), format!("({go} {xs})")));
                                let body = self.term(&bind.body, &at);
                                self.locals.pop();
                                self.locals.pop();
                                let body = body?;
                                let sequence = self.term(sequence, &container)?;
                                format!(
                                    "(let rec {go} {implicit_binders}(v : {helper_type}) : {result} := \
                                     match v with | {full_head}.nil => {identity} \
                                     | {full_head}.cons {x} {xs} => {body}; {go} {sequence})"
                                )
                            } else {
                                self.locals.push((bind.entry.clone(), entry.clone()));
                                self.locals.push((bind.acc.clone(), acc.clone()));
                                let body = self.term(&bind.body, &at);
                                self.locals.pop();
                                self.locals.pop();
                                let body = body?;
                                let sequence = self.term(sequence, &container)?;
                                format!(
                                    "({full_head}_fold {identity} (fun {implicit_binders}{entry} {acc} => {body}) {sequence})"
                                )
                            }
                        } else {
                            self.locals.push((bind.entry.clone(), entry.clone()));
                            self.locals.push((bind.acc.clone(), acc.clone()));
                            let body = self.term(&bind.body, &at);
                            self.locals.pop();
                            self.locals.pop();
                            let body = body?;
                            let sequence = self.term(sequence, &container)?;
                            format!(
                                "(List.foldr (fun {entry} {acc} => {body}) {identity} {sequence})"
                            )
                        }
                    }
                    Sort::Opaque(ref name)
                    | Sort::Applied(ref name, _)
                    | Sort::Indexed(ref name, _, _) => {
                        if let Some((container_name, target_name, _, _)) =
                            self.declared_wrapper(&container)
                        {
                            let container_data =
                                self.env.datatype(&container_name).cloned().ok_or_else(|| {
                                    format!("fold reads {container}, which is no declaration")
                                })?;
                            let target_data =
                                self.env.datatype(&target_name).cloned().ok_or_else(|| {
                                    format!("fold reads {container}, which is no declaration")
                                })?;
                            let shape = container_data.fold_shape().ok_or_else(|| {
                                format!(
                                    "fold reads {container}, and {container} is no declared container"
                                )
                            })?;
                            let full_head =
                                self.declared_helper_head(&target_name).ok_or_else(|| {
                                    format!(
                                        "fold reads {container}, and its helper is no declaration"
                                    )
                                })?;
                            let tag = self.collected.next_fold();
                            let k_names: Vec<String> = (0..target_data.indices.len())
                                .map(|component| format!("«fold.{tag}.k{component}»"))
                                .collect();
                            let index_types: Vec<String> = target_data
                                .indices
                                .iter()
                                .map(|index| {
                                    let sort = sort_name(&index.sort)?;
                                    self.sort(&sort)
                                })
                                .collect::<Result<_, _>>()?;
                            let implicit_binders: String = k_names
                                .iter()
                                .zip(&index_types)
                                .map(|(k, sort)| format!("{{{k} : {sort}}} "))
                                .collect();
                            let mut helper_type = full_head.clone();
                            for parameter in &target_data.params {
                                let index = self.collected.opaque_type(self.sorts, parameter);
                                helper_type.push_str(&format!(" α{index}"));
                            }
                            for k in &k_names {
                                helper_type.push(' ');
                                helper_type.push_str(k);
                            }
                            let base_name = &container_data.constructors[shape.base].name;
                            let step = &container_data.constructors[shape.step];
                            let names: Vec<String> = (0..step.fields.len())
                                .map(|position| format!("«fold.{tag}.f{position}»"))
                                .collect();
                            let payload = &names[shape.payload];
                            let recursive = &names[shape.recursive];
                            let step_pattern = if names.is_empty() {
                                format!("{full_head}.{}", step.name)
                            } else {
                                format!("{full_head}.{} {}", step.name, names.join(" "))
                            };
                            let base_pattern = format!("{full_head}.{base_name}");
                            let result = self.sort(&at)?;
                            if self.in_function {
                                let go = format!("«fold.{tag}.go»");
                                self.locals.push((bind.entry.clone(), payload.clone()));
                                self.locals
                                    .push((bind.acc.clone(), format!("({go} {recursive})")));
                                let body = self.term(&bind.body, &at);
                                self.locals.pop();
                                self.locals.pop();
                                let body = body?;
                                let sequence = self.term(sequence, &container)?;
                                return Ok(format!(
                                    "(let rec {go} {implicit_binders}(v : {helper_type}) : {result} := \
                                     match v with | {base_pattern} => {identity} \
                                     | {step_pattern} => {body}; {go} {sequence})"
                                ));
                            }
                            let entry = format!("«fold.{tag}.entry»");
                            let acc = format!("«fold.{tag}.acc»");
                            self.locals.push((bind.entry.clone(), entry.clone()));
                            self.locals.push((bind.acc.clone(), acc.clone()));
                            let body = self.term(&bind.body, &at);
                            self.locals.pop();
                            self.locals.pop();
                            let body = body?;
                            let sequence = self.term(sequence, &container)?;
                            return Ok(format!(
                                "({full_head}_fold {identity} (fun {implicit_binders}{entry} {acc} => {body}) {sequence})"
                            ));
                        }
                        let indexed = matches!(container, Sort::Indexed(..));

                        let data = self.env.datatype(name).cloned().ok_or_else(|| {
                            format!("fold reads {container}, which is no declaration")
                        })?;
                        let shape = data.fold_shape().ok_or_else(|| {
                            format!(
                                "fold reads {container}, and {container} is no declared container"
                            )
                        })?;
                        let block = self.datatypes(&data.name);
                        let head = data.emitted_name().to_owned();
                        let constructor = &data.constructors[shape.step];
                        if self.in_function && !indexed {
                            let container_type = self.sort(&container)?;
                            let result = self.sort(&at)?;
                            let tag = self.collected.next_fold();
                            let go = format!("«fold.{tag}.go»");
                            let names: Vec<String> = (0..constructor.fields.len())
                                .map(|position| format!("«fold.{tag}.f{position}»"))
                                .collect();
                            let payload = names[shape.payload].clone();
                            let recursive = names[shape.recursive].clone();
                            self.locals.push((bind.entry.clone(), payload));
                            self.locals
                                .push((bind.acc.clone(), format!("({go} {recursive})")));
                            let step = self.term(&bind.body, &at);
                            self.locals.pop();
                            self.locals.pop();
                            let step = step?;
                            let base_constructor = &data.constructors[shape.base];
                            let base_pattern = format!("{block}.{head}.{}", base_constructor.name);
                            let step_pattern =
                                format!("{block}.{head}.{} {}", constructor.name, names.join(" "));
                            let sequence = self.term(sequence, &container)?;
                            format!(
                                "(let rec {go} (b : {container_type}) : {result} := \
                                 match b with | {base_pattern} => {identity} | {step_pattern} => {step}; \
                                 {go} {sequence})"
                            )
                        } else {
                            let payload = format!("«fold.{}»", self.collected.next_fold());
                            let acc = format!("«fold.{}»", self.collected.next_fold());
                            self.locals.push((bind.entry.clone(), payload.clone()));
                            self.locals.push((bind.acc.clone(), acc.clone()));
                            let step = self.term(&bind.body, &at);
                            self.locals.pop();
                            self.locals.pop();
                            let step = step?;
                            let sequence = self.term(sequence, &container)?;
                            format!(
                                "({block}.{head}_fold {identity} (fun {payload} {acc} => {step}) {sequence})"
                            )
                        }
                    }
                    found => {
                        return Err(format!(
                            "fold reads {found}, and {found} is no declared container"
                        ));
                    }
                }
            }
            Term::Let(bind) => {
                let body = kernel::subst::expand_term_let(
                    &bind.pattern,
                    &bind.value,
                    &bind.body,
                    &mut kernel::subst::Fresh::default(),
                );
                self.term(&body, &at)?
            }
            Term::Absurd => {
                return Err(
                    "absurd is the body of an unreachable match arm, and it stands nowhere else"
                        .to_owned(),
                );
            }
        })
    }

    /// A constructor application as the `inductive`'s term: the emitted sort name, the clause, and
    /// each field at the sort its declaration writes, annotated by the sort when it takes parameters.
    fn constructor(
        &mut self,
        name: &Name,
        fields: &[Term],
        expected: Option<&Sort>,
    ) -> Result<String, String> {
        let (
            data_name,
            head,
            clause,
            declared,
            sort,
            fresh_nullary,
            fresh_arguments,
            index_sort,
            field_parameters,
            field_sort_arguments,
        ) = {
            let (data, index) = self
                .env
                .constructor(name)
                .expect("the arm read a constructor");
            let constructor = &data.constructors[index];
            let fresh_vars = ast::constructor_fresh_vars(
                data,
                constructor,
                self.env.datatypes().all(),
                self.env.declared_carriers(),
            );
            let fresh_nullary =
                data.indexed() && constructor.fields.is_empty() && !fresh_vars.is_empty();
            let expected_sort = expected.map(|sort| self.sorts.find(sort));
            let expected_sort_args = match &expected_sort {
                Some(Sort::Indexed(family, arguments, _))
                    if family == &data.name && arguments.len() == data.params.len() =>
                {
                    Some(arguments.clone())
                }
                Some(Sort::Applied(family, arguments))
                    if family == &data.name && arguments.len() == data.params.len() =>
                {
                    Some(arguments.clone())
                }
                _ => None,
            };
            let expected_terms = match expected_sort {
                Some(Sort::Indexed(family, _, terms))
                    if family == data.name && terms.len() == data.term_arity() =>
                {
                    Some(terms)
                }
                _ => None,
            };
            let sort_args = expected_sort_args
                .unwrap_or_else(|| data.params.iter().cloned().map(Sort::Opaque).collect());
            let index_sort = data.indices.first().map(|index| index.sort.clone());
            let mut fresh_arguments: Vec<(Name, Term)> = Vec::new();
            let int_fresh = fresh_vars
                .iter()
                .any(|(_, sort)| matches!(sort, SortName::Int));
            if int_fresh
                && let Some(terms) = &expected_terms
                && terms.len() == data.term_arity()
            {
                let mut temporary = self.sorts.clone();
                let mut bindings = BTreeMap::new();
                let mut metas = Vec::new();
                for (variable, sort) in &fresh_vars {
                    let meta = temporary.fresh_term();
                    bindings.insert(variable.clone(), meta.clone());
                    metas.push((variable.clone(), sort.clone(), meta));
                }
                let mut solved_all = true;
                for (component, constraint) in constructor.constraints.iter().enumerate() {
                    if !matches!(
                        data.indices.get(component).map(|index| &index.sort),
                        Some(SortName::Int)
                    ) {
                        continue;
                    }
                    let Ok(term) = kernel::datatype::substitute_index(&constraint.value, &bindings)
                    else {
                        solved_all = false;
                        break;
                    };
                    let Some(expected) = terms.get(data.value_params.len() + component) else {
                        solved_all = false;
                        break;
                    };
                    let expected = temporary.resolve_term(expected);
                    if temporary.unify_term(&term, &expected).is_err() {
                        solved_all = false;
                        break;
                    }
                }
                if solved_all {
                    for (variable, sort, meta) in metas {
                        if !matches!(sort, SortName::Int) {
                            continue;
                        }
                        let resolved = temporary.resolve_term(&meta);
                        if self.fresh_term_ready(&temporary, &resolved) {
                            fresh_arguments.push((variable, resolved));
                        }
                    }
                }
            }
            let field_parameters = data.params.clone();
            let field_sort_arguments = sort_args.clone();
            let result = if data.parameterised() {
                let value_terms = expected_terms
                    .as_ref()
                    .map(|terms| terms[..data.value_params.len()].to_vec());
                let index_result = if data.indexed() {
                    let constant = constructor.constraints.iter().enumerate().all(
                        |(component, constraint)| {
                            let index_data = data.indices.get(component).and_then(|index| {
                                data.index_data(index, self.env.datatypes().all())
                            });
                            !index_term_has_var(&constraint.value, index_data)
                        },
                    );
                    if constant {
                        Some(
                            constructor
                                .constraints
                                .iter()
                                .map(|constraint| constraint.value.clone())
                                .collect::<Vec<_>>(),
                        )
                    } else if constructor
                        .fields
                        .iter()
                        .any(|field| field.index_var.is_some())
                        || !ast::constructor_fresh_vars(
                            data,
                            constructor,
                            self.env.datatypes().all(),
                            self.env.declared_carriers(),
                        )
                        .is_empty()
                    {
                        expected_terms
                            .as_ref()
                            .map(|terms| terms[data.value_params.len()..].to_vec())
                    } else {
                        None
                    }
                } else {
                    Some(Vec::new())
                };
                match (value_terms, index_result) {
                    (Some(mut values), Some(indices)) => {
                        values.extend(indices);
                        Some(Sort::Indexed(data.name.clone(), sort_args, values))
                    }
                    _ => None,
                }
            } else if !data.params.is_empty() {
                Some(Sort::Applied(data.name.clone(), sort_args))
            } else {
                None
            };
            (
                data.name.clone(),
                data.emitted_name().to_owned(),
                constructor.name.clone(),
                constructor.fields.clone(),
                result,
                fresh_nullary,
                fresh_arguments,
                index_sort,
                field_parameters,
                field_sort_arguments,
            )
        };
        let bound: BTreeMap<Name, Sort> = field_parameters
            .iter()
            .cloned()
            .zip(field_sort_arguments.iter().cloned())
            .collect();
        let helper_head = expected
            .and_then(|sort| match self.sorts.find(sort) {
                Sort::Applied(..) => Some(sort.clone()),
                Sort::Opaque(name) => self
                    .sorts
                    .container(&name)
                    .cloned()
                    .and_then(|container| sort_name(&container).ok()),
                _ => None,
            })
            .and_then(|sort| self.declared_wrapper(&sort))
            .filter(|(container, ..)| container == &data_name)
            .and_then(|(_, target, ..)| self.declared_helper_head(&target));
        let mut text = match helper_head {
            Some(helper) => format!("{helper}.{clause}"),
            None => format!("{}.{head}.{clause}", self.datatypes(&data_name)),
        };
        for (field, argument) in declared.iter().zip(fields) {
            let written = sort_name(&field.sort_name())?;
            let at = kernel::function::substitute_sort(&written, &bound, &field_parameters);
            text.push_str(&self.argument(argument, &at)?);
        }
        if index_sort.is_some() {
            for (variable, term) in &fresh_arguments {
                let rendered = self.index_term_in(None, term);
                text.push_str(&format!(" ({variable} := {rendered})"));
            }
        }
        let sort = sort.map(|sort| self.close_meta_indices(sort, &data_name));
        match sort {
            Some(sort)
                if (!self.in_function || self.sort_bound(&sort))
                    && !self.sort_has_open_index(&sort) =>
            {
                Ok(format!("({text} : {})", self.sort(&sort)?))
            }
            _ => {
                let _ = fresh_nullary;
                Ok(text)
            }
        }
    }

    /// Whether a sort carries an unresolved index term (a fresh carrier index variable), whose
    /// ascription would name a term the surface never bound.
    fn sort_has_open_index(&mut self, sort: &Sort) -> bool {
        match self.sorts.find(sort) {
            Sort::Indexed(name, arguments, terms) => {
                let open = terms.iter().enumerate().any(|(component, term)| {
                    if !self.term_has_meta(term) {
                        return false;
                    }
                    let parameter = self.env.datatype(&name).and_then(|data| {
                        data.value_params
                            .get(component)
                            .or_else(|| {
                                data.indices
                                    .get(component.saturating_sub(data.value_params.len()))
                            })
                            .cloned()
                    });
                    !matches!(&parameter.map(|index| index.sort), Some(SortName::Opaque(carrier)) if self.carrier_binders.contains_key(carrier))
                });
                arguments
                    .iter()
                    .any(|argument| self.sort_has_open_index(argument))
                    || open
            }
            Sort::Applied(_, arguments) => arguments
                .iter()
                .any(|argument| self.sort_has_open_index(argument)),
            Sort::Set(inner) | Sort::Seq(inner) => self.sort_has_open_index(&inner),
            Sort::Product(left, right) => {
                self.sort_has_open_index(&left) || self.sort_has_open_index(&right)
            }
            _ => false,
        }
    }

    fn term_has_meta(&self, term: &Term) -> bool {
        match term {
            Term::Var(name) => self.sorts.is_meta(name),
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
                self.term_has_meta(a) || self.term_has_meta(b)
            }
            Term::Call(_, args) | Term::Apply(_, args) => {
                args.iter().any(|argument| self.term_has_meta(argument))
            }
            _ => false,
        }
    }

    /// Replace an unresolved term metavariable in an indexed family's sort with the index sort's
    /// own base value, so the type an ascription writes is a Lean term and not a metavariable.
    fn close_meta_indices(&self, sort: Sort, family: &Name) -> Sort {
        let Sort::Indexed(name, arguments, terms) = sort else {
            return sort;
        };
        let data = self.env.datatype(family).cloned();
        let terms = terms
            .into_iter()
            .enumerate()
            .map(|(component, term)| {
                let base = data.as_ref().and_then(|data| {
                    let value = data.value_params.get(component);
                    if let Some(parameter) = value
                        && let Some((_, lean)) = self
                            .locals
                            .iter()
                            .rev()
                            .find(|(held, _)| held == &parameter.name)
                    {
                        return Some(close_meta_term(&term, self.sorts, &Term::Var(lean.clone())));
                    }
                    let index = data.value_params.get(component).or_else(|| {
                        data.indices
                            .get(component.saturating_sub(data.value_params.len()))
                    })?;
                    if let Some(index_data) = data.index_data(index, self.env.datatypes().all()) {
                        index_data
                            .constructors
                            .iter()
                            .find(|constructor| constructor.fields.is_empty())
                            .map(|constructor| Term::Var(index_data.term_name(constructor)))
                    } else if matches!(index.sort, ast::SortName::Int) {
                        Some(Term::Int(0))
                    } else {
                        None
                    }
                });
                let Some(base) = base else {
                    return term;
                };
                close_meta_term(&term, self.sorts, &base)
            })
            .collect();
        Sort::Indexed(name, arguments, terms)
    }

    /// A term as one argument of the citation a shape rule writes: the grouping `argument` gives,
    /// without the space that separates it from the name it applies, since Lean reads
    /// `Ledger.gfold f x` as `((Ledger.gfold f) x)`.
    pub fn cited(&mut self, term: &Term, at: &Sort) -> Result<String, String> {
        Ok(self.argument(term, at)?.trim_start().to_owned())
    }

    /// A sort as a type argument, in parentheses when it is itself an application.
    pub fn type_argument(&mut self, sort: &Sort) -> Result<String, String> {
        self.sort_argument(sort)
    }

    /// An argument at the sort the elaboration gave it, grouped where Lean's left-associative
    /// application needs it: a nested application is an argument only in parentheses.
    fn argument(&mut self, argument: &Term, at: &Sort) -> Result<String, String> {
        let rendered = self.term(argument, at)?;
        let applied = match argument {
            Term::Apply(..)
            | Term::Power(_)
            | Term::Universe(_)
            | Term::PairSet(..)
            | Term::Pair(..) => true,
            Term::Call(_, fields) => !fields.is_empty(),
            _ => false,
        };
        Ok(if applied {
            format!(" ({rendered})")
        } else {
            format!(" {rendered}")
        })
    }

    /// The sort a term stands below, when its coercion has to be written: a literal is written at the
    /// position's sort instead, a set never embeds into a number, and a term the elaboration recorded
    /// no sort for keeps the text it renders itself.
    fn narrower(&mut self, term: &Term, at: &Sort) -> Result<Option<Sort>, String> {
        let own = match term {
            Term::Var(_) | Term::Apply(..) | Term::Add(..) | Term::Mul(..) | Term::Sub(..) => {
                self.own(term)?
            }
            Term::Product(..)
            | Term::Length(..)
            | Term::Nth(..)
            | Term::Gfold(..)
            | Term::Fold(..)
            | Term::Match(..) => match self.recorded.term(term, self.sorts) {
                Some(own) => own,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok((own != *at && own.at_most(at)).then_some(own))
    }

    /// The empty set at an element sort: Lean's own `∅`.
    fn empty_set(&mut self, element: &Sort) -> Result<String, String> {
        Ok(format!("(∅ : Set {})", self.sort_argument(element)?))
    }

    /// A `nth` as Lean text, the pin's `Ledger.seq_nth` when the tree defines none.
    fn nth_text(&mut self, list: &Term, index: &Term, fallback: &Term) -> Result<String, String> {
        let sequence = self.own(list)?;
        let Sort::Seq(element) = self.sorts.find(&sequence) else {
            return Err(format!("`nth` reads {sequence}, and not a sequence"));
        };
        let element = self.sorts.find(&element);
        let fallback = self.argument(fallback, &element)?;
        if self.env.function("Nth").is_some() {
            Ok(format!(
                "({}{}{}{fallback})",
                self.spell("Nth"),
                self.argument(list, &sequence)?,
                self.argument(index, &Sort::Int)?
            ))
        } else {
            Ok(format!(
                "(Ledger.seq_nth{}{}{fallback})",
                self.argument(list, &sequence)?,
                self.argument(index, &Sort::Int)?
            ))
        }
    }

    /// A type parameter for a sort the elaboration never fixed, for a binder whose type no
    /// statement determines.
    pub fn fresh_sort(&mut self) -> Result<String, String> {
        let sort = self.sorts.fresh();
        self.sort(&sort)
    }

    /// The mutual auxiliary Lean inductive an indexed family's `Seq` container field emits, when
    /// the element sort is that family: its head name and its type at the element's index tuple.
    fn indexed_leaf_in_sort(
        sorts: &mut kernel::sort::Sorts,
        sort: &Sort,
        depth: usize,
    ) -> Option<(Name, Vec<Sort>, Vec<Term>, usize)> {
        match sorts.find(sort) {
            Sort::Indexed(name, arguments, terms) => Some((name, arguments, terms, depth)),
            Sort::Seq(inner) => Ctx::indexed_leaf_in_sort(sorts, &inner, depth + 1),
            Sort::Applied(_, arguments) => {
                for argument in arguments {
                    if let Some(found) = Ctx::indexed_leaf_in_sort(sorts, &argument, depth + 1) {
                        return Some(found);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn declared_wrapper_ast_target(&self, sort: &ast::SortName) -> Option<Name> {
        let ast::SortName::Applied(container, arguments) = sort else {
            return None;
        };
        self.env.datatype(container)?;
        fn leaf(sort: &ast::SortName, depth: usize) -> Option<(&Name, usize)> {
            match sort {
                ast::SortName::Indexed(name, _, _) => Some((name, depth)),
                ast::SortName::Seq(inner) => leaf(inner, depth + 1),
                ast::SortName::Applied(_, arguments) => {
                    for argument in arguments {
                        if let Some(found) = leaf(argument, depth + 1) {
                            return Some(found);
                        }
                    }
                    None
                }
                _ => None,
            }
        }
        for argument in arguments {
            if let Some((target, 0)) = leaf(argument, 0) {
                let data = self.env.datatype(target)?;
                if data.seq_contained_in(self.env.datatypes().all()) {
                    return Some(target.clone());
                }
            }
        }
        None
    }

    fn declared_helper_head(&self, target: &Name) -> Option<String> {
        let data = self.env.datatype(target)?;
        Some(format!(
            "{}.{}{}",
            self.datatypes(target),
            data.emitted_name(),
            "_Seq"
        ))
    }

    fn declared_wrapper(&mut self, sort: &Sort) -> Option<(Name, Name, Vec<Sort>, Vec<Term>)> {
        let Sort::Applied(container, arguments) = self.sorts.find(sort) else {
            return None;
        };
        self.env.datatype(&container)?;
        for argument in arguments {
            if let Some((target, target_args, target_terms, 0)) =
                Ctx::indexed_leaf_in_sort(self.sorts, &argument, 0)
            {
                let data = self.env.datatype(&target)?;
                if data.seq_contained_in(self.env.datatypes().all()) {
                    return Some((container, target, target_args, target_terms));
                }
            }
        }
        None
    }

    fn seq_helper(&mut self, element: &Sort) -> Result<Option<(String, String)>, String> {
        self.seq_helper_with(element, 1)
    }

    fn seq_helper_full(&mut self, sort: &Sort) -> Result<Option<(String, String)>, String> {
        self.seq_helper_with(sort, 0)
    }

    fn seq_helper_with(
        &mut self,
        element: &Sort,
        extra: usize,
    ) -> Result<Option<(String, String)>, String> {
        fn leaf(sorts: &mut kernel::sort::Sorts, sort: &Sort) -> Option<(Sort, usize)> {
            match sorts.find(sort) {
                Sort::Indexed(..) => Some((sorts.find(sort), 0)),
                Sort::Seq(inner) => leaf(sorts, &inner).map(|(found, depth)| (found, depth + 1)),
                Sort::Applied(_, arguments) => {
                    for argument in arguments {
                        if let Some((found, depth)) = leaf(sorts, &argument) {
                            return Some((found, depth + 1));
                        }
                    }
                    None
                }
                _ => None,
            }
        }
        let Some((found, wrapped)) = leaf(self.sorts, element) else {
            return Ok(None);
        };
        let depth = wrapped + extra;
        if depth == 0 {
            return Ok(None);
        }
        let Sort::Indexed(name, sort_args, terms) = found else {
            return Ok(None);
        };
        let Some(data) = self.env.datatype(&name).cloned() else {
            return Ok(None);
        };
        if !data.seq_contained_in(self.env.datatypes().all()) {
            return Ok(None);
        }
        let block = self.datatypes(&name);
        let full_head = format!("{block}.{}{}", data.emitted_name(), "_Seq".repeat(depth));
        let mut type_text = full_head.clone();
        for argument in &sort_args {
            let rendered = self.sort_argument(argument)?;
            type_text.push(' ');
            type_text.push_str(&rendered);
        }
        for (component, term) in terms.iter().enumerate() {
            let rendered = self.index_term(&name, component, term);
            type_text.push(' ');
            if rendered.contains(' ') && !(rendered.starts_with('(') && rendered.ends_with(')')) {
                type_text.push_str(&format!("({rendered})"));
            } else {
                type_text.push_str(&rendered);
            }
        }
        Ok(Some((full_head, type_text)))
    }

    /// A term written as a sort argument: `Z` is `Int`, `A` its carrier, and a declared sort call
    /// its application.
    fn term_sort_argument(&mut self, term: &Term) -> Result<Sort, String> {
        Ok(match term {
            Term::Ints => Sort::Int,
            Term::Rats => Sort::Rat,
            Term::Reals => Sort::Real,
            Term::Complexes => Sort::Complex,
            Term::Any => Sort::Any,
            Term::Var(name) | Term::Opaque(name) => {
                if let Some(row) = ast::sort::named(name) {
                    sort_name(&row.sort)?
                } else {
                    Sort::Opaque(name.clone())
                }
            }
            Term::Power(inner) | Term::Universe(inner) => {
                Sort::Set(Box::new(self.term_sort_argument(inner)?))
            }
            Term::Seq(sort) => Sort::Seq(Box::new(sort_name(sort)?)),
            Term::Call(name, args) => {
                if let Some(quotient) = self.env.quotient(name) {
                    let total = quotient.params.len() + quotient.value_params.len();
                    if args.len() != total {
                        return Err(format!("`{term}` is no sort argument"));
                    }
                    let leading = quotient.params.len();
                    let sort_args: Vec<Sort> = args[..leading]
                        .iter()
                        .map(|argument| self.term_sort_argument(argument))
                        .collect::<Result<_, _>>()?;
                    return Ok(if quotient.value_params.is_empty() {
                        if quotient.params.is_empty() {
                            Sort::Opaque(name.clone())
                        } else {
                            Sort::Applied(name.clone(), sort_args)
                        }
                    } else {
                        Sort::Indexed(name.clone(), sort_args, args[leading..].to_vec())
                    });
                }
                let Some(data) = self.env.datatype(name) else {
                    return Err(format!("`{term}` is no sort argument"));
                };
                let leading = data.params.len();
                if args.len() < leading {
                    return Err(format!("`{term}` is no sort argument"));
                }
                let sort_args: Vec<Sort> = args[..leading]
                    .iter()
                    .map(|argument| self.term_sort_argument(argument))
                    .collect::<Result<_, _>>()?;
                if data.indexed() || data.parameterised() {
                    Sort::Indexed(name.clone(), sort_args, args[leading..].to_vec())
                } else {
                    Sort::Applied(name.clone(), sort_args)
                }
            }
            _ => return Err(format!("`{term}` is no sort argument")),
        })
    }

    /// A sort as a Lean type, registering a type parameter for one the elaboration never fixed.
    pub fn sort(&mut self, sort: &Sort) -> Result<String, String> {
        Ok(match self.sorts.find(sort) {
            named @ (Sort::Int | Sort::Rat | Sort::Real | Sort::Complex | Sort::Any) => {
                let row = named.row().expect("a named sort is one row");
                row.lean.to_owned()
            }
            Sort::Opaque(name) => self.opaque(&name)?,
            Sort::Applied(name, arguments) => {
                if let Some((_, helper)) = self.seq_helper_full(&sort.clone())? {
                    helper
                } else {
                    self.applied_sort(&name, &arguments)?
                }
            }
            Sort::Indexed(name, arguments, indices) => {
                let mut text = self.applied_sort(&name, &arguments)?;
                for (component, index) in indices.iter().enumerate() {
                    let rendered = self.index_term(&name, component, index);
                    text.push_str(&format!(" ({rendered})"));
                }
                text
            }
            Sort::Set(inner) => format!("Set {}", self.sort_argument(&inner)?),
            Sort::Seq(inner) => {
                let element = self.sorts.find(&inner);
                if let Some((_, helper)) = self.seq_helper(&element)? {
                    helper
                } else {
                    format!("List {}", self.sort_argument(&inner)?)
                }
            }
            Sort::Product(left, right) => format!(
                "{} × {}",
                self.sort_argument(&left)?,
                self.sort_argument(&right)?
            ),
            Sort::Var(index) => {
                self.collected.types.insert(index);
                format!("α{index}")
            }
        })
    }

    /// A declared sort at its arguments: its own generic parameters are the type variables the
    /// declaration emits, and concrete arguments are written as they stand.
    fn applied_sort(&mut self, name: &Name, arguments: &[Sort]) -> Result<String, String> {
        let own = self.env.datatype(name).map(|data| {
            data.params.len() == arguments.len()
                && arguments.iter().zip(&data.params).all(
                    |(argument, param)| matches!(argument, Sort::Opaque(held) if held == param),
                )
        });
        if own == Some(true) {
            return self.opaque(name);
        }
        let head = match self.env.datatype(name) {
            Some(data) => format!("{}.{}", self.datatypes(name), data.emitted_name()),
            None => self.spell(name),
        };
        let parameters: Vec<Name> = self
            .env
            .datatype(name)
            .map(|data| data.params.clone())
            .or_else(|| self.env.quotient(name).map(|info| info.params.clone()))
            .unwrap_or_default();
        let mut text = head;
        for (position, argument) in arguments.iter().enumerate() {
            text.push(' ');
            if let (Sort::Var(index), Some(parameter)) =
                (self.sorts.find(argument), parameters.get(position))
            {
                let bound = match self.collected.opaque_index(parameter) {
                    Some(bound) => bound,
                    None => {
                        self.collected.bind_opaque(parameter, index);
                        index
                    }
                };
                text.push_str(&format!("α{bound}"));
            } else {
                text.push_str(&self.sort_argument(argument)?);
            }
        }
        Ok(text)
    }

    /// A sort name as a Lean type: a declared sort is the `inductive` this emission writes, at one
    /// type variable per parameter, and a parameter is a type variable of its own; every other name
    /// is the carrier the file declares, spelled by its module.
    fn opaque(&mut self, name: &Name) -> Result<String, String> {
        let parameters = match self.env.datatype(name) {
            Some(data) => Some((data.emitted_name().to_owned(), data.params.clone())),
            None if self.env.datatype_parameter(name) => Some((String::new(), vec![name.clone()])),
            None if !self.env.is_carrier(name) => Some((String::new(), vec![name.clone()])),
            None => None,
        };
        let Some((head, parameters)) = parameters else {
            return Ok(self.spell(name));
        };
        let mut text = head;
        if !text.is_empty() {
            text = format!("{}.{text}", self.datatypes(name));
        }
        if self.env.datatype(name).is_some()
            && let Some(container) = self.sorts.container(name).cloned()
        {
            let container_sort = sort_name(&container)?;
            if let Some((_, target, target_args, target_terms)) =
                self.declared_wrapper(&container_sort)
                && let Some(head) = self.declared_helper_head(&target)
            {
                let mut text = head;
                for argument in &target_args {
                    text.push(' ');
                    text.push_str(&self.sort_argument(argument)?);
                }
                for (component, term) in target_terms.iter().enumerate() {
                    let rendered = self.index_term(&target, component, term);
                    text.push(' ');
                    if rendered.contains(' ')
                        && !(rendered.starts_with('(') && rendered.ends_with(')'))
                    {
                        text.push_str(&format!("({rendered})"));
                    } else {
                        text.push_str(&rendered);
                    }
                }
                return Ok(text);
            }
            let arguments = match container {
                SortName::Applied(_, arguments) => arguments,
                argument => vec![argument],
            };
            for argument in arguments {
                let argument = sort_name(&argument)?;
                let argument = self.sort_argument(&argument)?;
                text.push(' ');
                text.push_str(&argument);
            }
            return Ok(text);
        }
        for parameter in parameters {
            let index = self.collected.opaque_type(self.sorts, &parameter);
            if text.is_empty() {
                text.push_str(&format!("α{index}"));
            } else {
                text.push_str(&format!(" α{index}"));
            }
        }
        Ok(text)
    }

    /// A sort as a type constructor's argument, in parentheses when it is itself an application:
    /// Lean reads `Set Set ℤ` as `(Set Set) ℤ`, which does not typecheck.
    fn sort_argument(&mut self, sort: &Sort) -> Result<String, String> {
        let text = self.sort(sort)?;
        Ok(match self.sorts.find(sort) {
            Sort::Set(_) | Sort::Seq(_) | Sort::Product(..) => format!("({text})"),
            // A declared sort at one or more parameters is an application too.
            Sort::Opaque(name)
                if self
                    .env
                    .datatype(&name)
                    .is_some_and(|data| !data.params.is_empty()) =>
            {
                format!("({text})")
            }
            Sort::Applied(..) | Sort::Indexed(..) => format!("({text})"),
            _ => text,
        })
    }

    /// A symbol's signature as a Lean type: the arguments, then the result, which is `Prop` when
    /// `result` is `None`.
    pub fn signature(
        &mut self,
        arguments: &[SortName],
        result: Option<&SortName>,
    ) -> Result<String, String> {
        let mut text = String::new();
        for name in arguments {
            text.push_str(&self.sort(&sort_name(name)?)?);
            text.push_str(" → ");
        }
        match result {
            Some(name) => text.push_str(&self.sort(&sort_name(name)?)?),
            None => text.push_str("Prop"),
        }
        Ok(text)
    }

    /// The binder a value parameter or a given premise becomes.
    pub fn binder(&mut self, name: &str, sort: &Sort) -> Result<String, String> {
        Ok(format!("({name} : {})", self.sort(sort)?))
    }

    /// A recorded sort, resolved through the file's `Sorts`.
    pub fn resolve(&mut self, sort: &Sort) -> Sort {
        self.sorts.find(sort)
    }

    /// The type parameters collected so far.
    pub fn collected_types(&self) -> &BTreeSet<u32> {
        self.collected.types()
    }

    /// The sorts a predicate parameter's arguments were collected at.
    pub fn collected_parameter(&self, name: &str) -> Option<&[Option<Sort>]> {
        self.collected.parameter_sorts(name)
    }

    fn atom(&mut self, atom: &Atom) -> Result<String, String> {
        match atom {
            Atom::Eq(a, b) => {
                let sa = self.own(a)?;
                let sb = self.own(b)?;
                if let (Sort::Indexed(la, _, ia), Sort::Indexed(lb, _, ib)) =
                    (self.sorts.find(&sa), self.sorts.find(&sb))
                    && la == lb
                    && (ia.len() != ib.len()
                        || !ia
                            .iter()
                            .zip(&ib)
                            .all(|(left, right)| kernel::sort::index_equal(left, right)))
                {
                    return Ok("False".to_owned());
                }
                let at = self.relation(atom)?;
                Ok(format!("{} = {}", self.term(a, &at)?, self.term(b, &at)?))
            }
            Atom::Lt(a, b) => {
                let at = self.relation(atom)?;
                Ok(format!("{} < {}", self.term(a, &at)?, self.term(b, &at)?))
            }
            Atom::In(a, b) => {
                let element = self.relation(atom)?;
                if is_sequence_constant(b) {
                    return Ok("True".to_owned());
                }
                let set = self.own(b)?;
                Ok(format!(
                    "{} ∈ {}",
                    self.term(a, &element)?,
                    self.term(b, &set)?
                ))
            }
            Atom::Call(name, args) => {
                if let Some(shape) = self.env.relation(name) {
                    let (predicates, columns) = (shape.predicates.to_vec(), shape.columns.to_vec());
                    // An imported relation spells its module once: the block names it, so the name is short.
                    let spelled = self.spell(name);
                    let short = spelled.rsplit('.').next().unwrap_or(&spelled).to_owned();
                    let mut text = format!("{}.{}", self.datatypes(name), short);
                    let sorts = self
                        .env
                        .relations()
                        .predicate_sorts(name)
                        .map(<[Vec<Sort>]>::to_vec)
                        .unwrap_or_else(|| vec![Vec::new(); predicates.len()]);
                    let mut position = 0;
                    for (index, (_predicate, arity)) in predicates.iter().enumerate() {
                        let Term::Var(relation) = &args[position] else {
                            return Err(format!(
                                "{name} takes a relation, and `{}` is no relation's name",
                                args[position]
                            ));
                        };
                        text.push_str(&format!(" {relation}"));
                        // The declaration fixes what the parameter relates, so every use site reads
                        // the sorts the clauses applied it at.
                        for (at, sort) in sorts[index].iter().enumerate() {
                            let sort = self.sorts.find(sort);
                            self.collected
                                .applied(self.sorts, relation, at, *arity, &sort)?;
                        }
                        position += 1;
                    }
                    for _ in &columns {
                        let sort = self.own(&args[position])?;
                        text.push_str(&self.argument(&args[position], &sort)?);
                        position += 1;
                    }
                    return Ok(text);
                }
                if let Some(signature) = self.env.function(name)
                    && signature.result.is_none()
                {
                    let signature = signature.clone();
                    let mut text = self.spell(name);
                    for (argument, formal) in args.iter().zip(&signature.arguments) {
                        match formal {
                            kernel::function::Formal::Value(_) => {
                                let sort = self.own(argument)?;
                                text.push_str(&self.argument(argument, &sort)?);
                            }
                            kernel::function::Formal::Predicate(_) => {
                                text.push_str(&format!(" {argument}"));
                            }
                        }
                    }
                    return Ok(text);
                }
                let parameter = self.env.parameter(name);
                let mut text = match builtin(name) {
                    Some(constant) => constant.to_owned(),
                    None => self.spell(name),
                };
                for (position, argument) in args.iter().enumerate() {
                    let sort = self.own(argument)?;
                    if let Some(arity) = parameter {
                        self.collected
                            .applied(self.sorts, name, position, arity, &sort)?;
                    }
                    text.push_str(&self.argument(argument, &sort)?);
                }
                Ok(text)
            }
            Atom::Falsum => Ok("False".to_owned()),
        }
    }

    /// Whether every variable an indexed sort writes is a bound Lean name or a constant, so the
    /// sort can be written as an ascription.
    fn sort_bound(&self, sort: &Sort) -> bool {
        fn term_ok(term: &Term, ctx: &Ctx<'_>) -> bool {
            match term {
                Term::Var(name) => {
                    !ctx.sorts.is_meta(name)
                        && (ctx.env.constructor(name).is_some()
                            || ctx.env.datatype(name).is_some()
                            || ctx.locals.iter().any(|(held, _)| held == name))
                }
                Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
                    term_ok(a, ctx) && term_ok(b, ctx)
                }
                Term::Call(_, args) | Term::Apply(_, args) => {
                    args.iter().all(|arg| term_ok(arg, ctx))
                }
                _ => true,
            }
        }
        let resolved = {
            let mut copy = self.sorts.clone();
            copy.find(sort)
        };
        match resolved {
            Sort::Indexed(_, _, terms) => terms.iter().all(|term| term_ok(term, self)),
            Sort::Set(inner) | Sort::Seq(inner) => self.sort_bound(&inner),
            Sort::Product(left, right) => self.sort_bound(&left) && self.sort_bound(&right),
            _ => true,
        }
    }

    /// The sort the elaboration gave a term, resolved.
    fn own(&mut self, term: &Term) -> Result<Sort, String> {
        self.recorded
            .term(term, self.sorts)
            .ok_or_else(|| format!("the elaboration recorded no sort for `{term}`"))
    }

    /// The quotient base sort instantiated from the argument's actual base sort.
    fn quotient_base_sort(&mut self, info: &QuotientInfo, actual: &Sort) -> Sort {
        let formal = self.env.sort_of_name(&info.base);
        if info.params.is_empty() {
            return formal;
        }
        let mut bound = BTreeMap::new();
        let mut trial = self.sorts.clone();
        if kernel::function::match_formal(&formal, actual, &info.params, &mut bound, &mut trial)
            .is_err()
        {
            return formal;
        }
        kernel::function::substitute_sort(&formal, &bound, &info.params)
    }

    /// The sort the elaboration embedded a relation's operands at.
    fn relation(&mut self, atom: &Atom) -> Result<Sort, String> {
        self.recorded
            .relation(atom, self.sorts)
            .ok_or_else(|| format!("the elaboration recorded no sort for `{atom}`"))
    }

    /// The element sort of a set term, read from the sort the elaboration gave it.
    fn element_of(&mut self, set: &Term) -> Result<Sort, String> {
        let sort = self.own(set)?;
        self.element(&sort)
    }

    /// The declared sort a bare set constant names, at the instantiation its position fixed: a
    /// bound container set reads the element sort of its own set position.
    fn declared_set_element(&mut self, name: &str, at: &Sort) -> Sort {
        match self.sorts.find(at) {
            Sort::Set(inner) => match self.sorts.find(&inner) {
                declared @ (Sort::Applied(..) | Sort::Indexed(..)) => {
                    let held = match &declared {
                        Sort::Applied(held, _) | Sort::Indexed(held, _, _) => held.clone(),
                        _ => unreachable!(),
                    };
                    if held == name {
                        declared
                    } else {
                        Sort::Opaque(name.to_owned())
                    }
                }
                declared @ Sort::Opaque(_) => declared,
                _ => Sort::Opaque(name.to_owned()),
            },
            _ => Sort::Opaque(name.to_owned()),
        }
    }

    /// The element sort of a set sort.
    fn element(&mut self, sort: &Sort) -> Result<Sort, String> {
        match self.sorts.find(sort) {
            Sort::Set(element) => Ok(self.sorts.find(&element)),
            found => Err(format!("`{found}` is not a set")),
        }
    }

    /// A set operator's sort, which the elaboration must have fixed as a set.
    fn set_sort(&mut self, sort: &Sort, term: &Term) -> Result<Sort, String> {
        match self.sorts.find(sort) {
            found @ Sort::Set(_) => Ok(found),
            Sort::Any => Err(format!("`{term}` is at Any, and not a set")),
            Sort::Var(_) => Err(refuse_set_or_number(term)),
            found => Err(format!("`{term}` is a {found}, and not a set")),
        }
    }

    /// A literal's sort: the position it fills, and never a sort the numeral chooses for itself.
    fn numeric(&mut self, at: &Sort) -> Result<String, String> {
        match self.sorts.find(at) {
            Sort::Var(index) => Err(format!(
                "a numeral sits at ?{index}, which the elaboration never fixed"
            )),
            Sort::Any => Err("a numeral sits at Any, which is not a number".to_owned()),
            found => self.sort(&found),
        }
    }

    /// A rational literal: the quotient at the Lean type of `Rat`, cast when the position is another.
    fn rational(&mut self, ratio: &Ratio, at: &Sort) -> Result<String, String> {
        let quotient = format!(
            "({} : {}) / {}",
            ratio.num(),
            self.sort(&Sort::Rat)?,
            ratio.den()
        );
        Ok(match self.sorts.find(at) {
            Sort::Rat => format!("({quotient})"),
            Sort::Var(index) => {
                return Err(format!(
                    "a rational sits at ?{index}, which the elaboration never fixed"
                ));
            }
            Sort::Any => return Err("a rational sits at Any, which is not a number".to_owned()),
            found => format!("(↑({quotient}) : {})", self.sort(&found)?),
        })
    }

    /// `i` as one `Imag` node: the ratio `1/1` is `Complex.I`, the ratio `0/1` is `Complex`'s zero —
    /// a zero factor times `i`, written as the numeral it denotes — and any other is a rational times
    /// it. The zero is a literal and not a product, so the product law reads the term as it stands.
    fn imaginary(&mut self, ratio: &Ratio) -> Result<String, String> {
        if *ratio == Ratio::ONE {
            return Ok("Complex.I".to_owned());
        }
        if *ratio == Ratio::ZERO {
            return Ok(format!("(0 : {})", self.sort(&Sort::Complex)?));
        }
        Ok(format!(
            "((↑(({} : {}) / {}) : {}) * Complex.I)",
            ratio.num(),
            self.sort(&Sort::Rat)?,
            ratio.den(),
            self.sort(&Sort::Complex)?
        ))
    }
}

/// Elaborate one statement of a translation's own walk, so the translation reads the sorts the
/// elaboration unified rather than asking `sort_of` again. The recording spans the declaration the
/// caller is translating, because the sorts it holds are only final when that declaration is done.
pub fn elaborate(
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut Recorded,
    formula: &Formula,
    scope: &Scope,
) -> Result<(), String> {
    kernel::env::well_sorted(formula, scope, env, sorts, recorded)
}

/// Whether a set term is the sequence sort's own constant: a binder over it is a Lean list binder,
/// and every term is in it, so a membership in it is `True`.
fn is_sequence_constant(set: &Term) -> bool {
    matches!(ast::sort::constant_sort(set), Some(SortName::Seq(_)))
}

/// Whether a sort's members are the whole type, which a sequence's are: `all x in Seq T` writes a
/// typed binder and no membership, so a rule whose conclusion binds the sort passes none.
pub(crate) fn typed_binder(sort: &Sort) -> bool {
    matches!(sort, Sort::Seq(_))
}

/// Whether an index term mentions a local index variable, so a constructor whose result index is
/// constant can carry its own sort annotation while one constrained by a field's index infers it.
fn index_term_has_var(term: &Term, index_sort: Option<&ast::Data>) -> bool {
    match term {
        Term::Var(name) => !index_sort.is_some_and(|sort| {
            sort.constructors
                .iter()
                .any(|constructor| sort.term_name(constructor) == *name)
        }),
        Term::Int(_) => false,
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            index_term_has_var(a, index_sort) || index_term_has_var(b, index_sort)
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            args.iter().any(|arg| index_term_has_var(arg, index_sort))
        }
        _ => false,
    }
}

fn close_meta_term(term: &Term, sorts: &Sorts, base: &Term) -> Term {
    match term {
        Term::Var(name) if sorts.is_meta(name) => base.clone(),
        Term::Add(a, b) => Term::Add(
            close_meta_term(a, sorts, base).boxed(),
            close_meta_term(b, sorts, base).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            close_meta_term(a, sorts, base).boxed(),
            close_meta_term(b, sorts, base).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            close_meta_term(a, sorts, base).boxed(),
            close_meta_term(b, sorts, base).boxed(),
        ),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| close_meta_term(arg, sorts, base))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| close_meta_term(arg, sorts, base))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn term_contains_var(term: &Term, name: &str) -> bool {
    match term {
        Term::Var(held) => held == name,
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            term_contains_var(a, name) || term_contains_var(b, name)
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            args.iter().any(|arg| term_contains_var(arg, name))
        }
        _ => false,
    }
}

pub(crate) fn sort_name(name: &SortName) -> Result<Sort, String> {
    Ok(match name {
        SortName::Int => Sort::Int,
        SortName::Rat => Sort::Rat,
        SortName::Real => Sort::Real,
        SortName::Complex => Sort::Complex,
        SortName::Any => Sort::Any,
        SortName::Seq(inner) => Sort::Seq(Box::new(sort_name(inner)?)),
        SortName::Set(inner) => Sort::Set(Box::new(sort_name(inner)?)),
        SortName::Product(left, right) => {
            Sort::Product(Box::new(sort_name(left)?), Box::new(sort_name(right)?))
        }
        SortName::Opaque(name) => Sort::Opaque(name.clone()),
        SortName::Applied(name, arguments) => Sort::Applied(
            name.clone(),
            arguments.iter().map(sort_name).collect::<Result<_, _>>()?,
        ),
        SortName::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments.iter().map(sort_name).collect::<Result<_, _>>()?,
            terms.clone(),
        ),
    })
}

/// One justification, as a Lean comment names it: the rule or the cited lemma, the steps it reads, the
/// schema arguments it supplies, and the terms it carries.
pub fn justification(justification: &Justification) -> String {
    match justification {
        Justification::Rule {
            rule,
            refs,
            terms,
            arguments,
        } => {
            let mut text = rule_comment(*rule, refs, arguments);
            for term in terms {
                text.push_str(&format!(" [{term}]"));
            }
            text
        }
        Justification::Block {
            rule,
            refs,
            arguments,
            ..
        } => rule_comment(*rule, refs, arguments),
        Justification::Cite {
            lemma,
            refs,
            arguments,
        } => format!("{lemma}({})", list(refs, arguments)),
        Justification::Invoked { primitive, refs } => {
            let parts: Vec<String> = refs.iter().map(reference).collect();
            if parts.is_empty() {
                primitive.to_string()
            } else {
                format!("{primitive} ({})", parts.join(", "))
            }
        }
    }
}

/// A rule's comment text and, when it names any, its parenthesis list.
fn rule_comment(rule: ast::Rule, refs: &[ast::Ref], arguments: &[ast::Argument]) -> String {
    let parts = list(refs, arguments);
    if parts.is_empty() {
        rule.spelling().to_owned()
    } else {
        format!("{} ({parts})", rule.spelling())
    }
}

/// The steps a justification reads and the schema arguments it supplies, as one list.
fn list(refs: &[ast::Ref], arguments: &[ast::Argument]) -> String {
    let mut parts: Vec<String> = refs.iter().map(reference).collect();
    for argument in arguments {
        parts.push(format!("{} := {}", argument.param, argument.value));
    }
    parts.join(", ")
}

/// The hypothesis an emitted step or premise is named.
pub fn reference(held: &ast::Ref) -> String {
    match held {
        ast::Ref::Given(number) | ast::Ref::Step(number) => format!("h{number}"),
    }
}

fn refuse_set_or_number(term: &Term) -> String {
    format!(
        "`{term}` is a set or a number and the elaboration fixed neither, so no operator has a sort"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use ast::{Argument, Bind, Predicate, Rule, Symbol, Value};
    use kernel::subst::{Fresh, substitute};

    fn env() -> Env {
        let mut env = Env::default();
        env.declare_predicate(&Predicate {
            name: "P".to_owned(),
            arguments: vec![SortName::Int],
            from: None,
        })
        .expect("P : Int -> Prop");
        env.declare_symbol(&Symbol {
            name: "f".to_owned(),
            arguments: vec![SortName::Int],
            result: SortName::Int,
            from: None,
        })
        .expect("f : Int -> Int");
        env
    }

    /// The Lean text of a statement, elaborated first: the translation reads what the elaboration
    /// recorded, so a test that skipped the elaboration would translate a tree with no sorts.
    fn render(formula: &Formula, scope: &[(&str, Sort)], env: &Env) -> Result<String, String> {
        let mut sorts = Sorts::default();
        let mut bound = Scope::default();
        let mut named: BTreeMap<u32, Sort> = BTreeMap::new();
        for (name, sort) in scope {
            let sort = match sort {
                Sort::Var(index) => named.entry(*index).or_insert_with(|| sorts.fresh()).clone(),
                other => other.clone(),
            };
            bound.bind((*name).to_owned(), sort);
        }
        let mut recorded = Recorded::default();
        let normalized = env.normalize(formula)?;
        elaborate(env, &mut sorts, &mut recorded, &normalized, &bound)?;
        let mut collected = Collected::default();
        let mut ctx = Ctx::new(env, &mut sorts, &recorded, &mut collected);
        ctx.formula(&normalized)
    }

    fn int() -> Sort {
        Sort::Int
    }

    fn set(sort: Sort) -> Sort {
        Sort::Set(Box::new(sort))
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    fn int_literal(value: i64) -> Term {
        Term::Int(value)
    }

    fn eq(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    fn p(term: Term) -> Formula {
        Formula::Atom(Atom::Call("P".to_owned(), vec![term]))
    }

    fn f(term: Term) -> Term {
        Term::Apply("f".to_owned(), vec![term])
    }

    fn all(var: &str, set: Term, body: Formula) -> Formula {
        Formula::All(Bind {
            var: var.to_owned(),
            set,
            body: body.boxed(),
        })
    }

    fn some(var: &str, set: Term, body: Formula) -> Formula {
        Formula::Some(Bind {
            var: var.to_owned(),
            set,
            body: body.boxed(),
        })
    }

    fn text(formula: &Formula, scope: &[(&str, Sort)]) -> String {
        render(formula, scope, &env()).expect("the statement translates")
    }

    #[test]
    fn atom_eq_is_lean_equality_at_the_position_sort() {
        assert_eq!(
            text(&eq(var("x"), int_literal(1)), &[("x", Sort::Real)]),
            "x = (1 : ℝ)"
        );
    }

    #[test]
    fn atom_lt_is_lean_less_than() {
        assert_eq!(
            text(
                &Formula::Atom(Atom::Lt(int_literal(0), var("x"))),
                &[("x", Sort::Real)]
            ),
            "(0 : ℝ) < x"
        );
    }

    #[test]
    fn atom_in_is_lean_membership() {
        assert_eq!(
            text(
                &Formula::Atom(Atom::In(var("x"), Term::Empty)),
                &[("x", int())]
            ),
            "x ∈ (∅ : Set ℤ)"
        );
    }

    /// `power_set(a)` is Lean's `𝒫 a`, and `a` fills that argument's own sort: under `𝒫` the empty
    /// set is a set of the element type and not a set of sets, so Lean's `𝒫` reads it.
    #[test]
    fn a_power_set_writes_its_argument_at_the_argument_sort() {
        let statement = Formula::Atom(Atom::In(var("xs"), Term::Power(Term::Empty.boxed())));
        let scope = [("xs", set(Sort::Var(0)))];
        let rendered = text(&statement, &scope);
        assert!(
            rendered.ends_with("𝒫 (∅ : Set α0)"),
            "the power set's argument is not at its own sort: {rendered}"
        );
    }

    #[test]
    fn atom_call_is_a_lean_application() {
        assert_eq!(text(&p(var("x")), &[("x", int())]), "P x");
    }

    /// Lean's application is left-associative, so an argument that is itself an application is
    /// written in parentheses: `f (f x)` is `f` of `f x`, and `f f x` is `f` of `f`. A predicate is
    /// a Lean application too, so `P f x` is `P` of `f`.
    #[test]
    fn a_nested_application_is_parenthesised() {
        let nested = Term::Apply("f".to_owned(), vec![f(var("x"))]);
        assert_eq!(text(&eq(nested, var("x")), &[("x", int())]), "f (f x) = x");
        assert_eq!(text(&p(f(var("x"))), &[("x", int())]), "P (f x)");
    }

    #[test]
    fn atom_falsum_is_lean_false() {
        assert_eq!(text(&Formula::falsum(), &[]), "False");
    }

    #[test]
    fn not_is_lean_negation() {
        assert_eq!(
            text(&Formula::Not(p(var("x")).boxed()), &[("x", int())]),
            "¬(P x)"
        );
    }

    #[test]
    fn and_is_lean_conjunction_with_both_operands_grouped() {
        assert_eq!(
            text(
                &Formula::And(p(var("x")).boxed(), p(var("x")).boxed()),
                &[("x", int())]
            ),
            "(P x) ∧ (P x)"
        );
    }

    #[test]
    fn or_is_lean_disjunction_with_both_operands_grouped() {
        assert_eq!(
            text(
                &Formula::Or(p(var("x")).boxed(), p(var("x")).boxed()),
                &[("x", int())]
            ),
            "(P x) ∨ (P x)"
        );
    }

    #[test]
    fn imply_is_lean_implication_with_both_operands_grouped() {
        assert_eq!(
            text(
                &Formula::Imply(p(var("x")).boxed(), p(var("x")).boxed()),
                &[("x", int())]
            ),
            "(P x) → (P x)"
        );
    }

    #[test]
    fn all_is_lean_for_all_with_the_membership_as_its_guard() {
        assert_eq!(
            text(
                &all(
                    "n",
                    Term::Ints,
                    Formula::Atom(Atom::In(var("n"), Term::Ints))
                ),
                &[]
            ),
            "∀ n, n ∈ (Set.univ : Set ℤ) → (n ∈ (Set.univ : Set ℤ))"
        );
    }

    #[test]
    fn some_is_lean_exists_with_the_membership_as_its_conjunct() {
        assert_eq!(
            text(
                &some(
                    "n",
                    Term::Ints,
                    Formula::Atom(Atom::In(var("n"), Term::Ints))
                ),
                &[]
            ),
            "∃ n, n ∈ (Set.univ : Set ℤ) ∧ (n ∈ (Set.univ : Set ℤ))"
        );
    }

    #[test]
    fn var_is_its_name() {
        assert_eq!(text(&eq(var("x"), var("x")), &[("x", int())]), "x = x");
    }

    #[test]
    fn call_is_refused_because_a_macro_is_unfolded() {
        let env = env();
        let mut sorts = Sorts::default();
        let recorded = Recorded::default();
        let mut collected = Collected::default();
        let mut ctx = Ctx::new(&env, &mut sorts, &recorded, &mut collected);
        let error = ctx
            .term(&Term::Call("d".to_owned(), Vec::new()), &Sort::Int)
            .expect_err("an unfolded call has no Lean text");
        assert!(error.contains("not unfolded"), "{error}");
    }

    #[test]
    fn apply_is_a_lean_application() {
        assert_eq!(
            text(
                &eq(
                    Term::Apply("f".to_owned(), vec![var("x")]),
                    Term::Apply("f".to_owned(), vec![var("x")])
                ),
                &[("x", int())]
            ),
            "f x = f x"
        );
    }

    #[test]
    fn int_is_a_numeral_at_its_position() {
        assert_eq!(
            text(&eq(int_literal(3), int_literal(3)), &[]),
            "(3 : ℤ) = (3 : ℤ)"
        );
    }

    /// A numeral at each row's sort is written at that row's Lean type.
    #[test]
    fn every_row_writes_the_lean_type_it_names() {
        for row in ast::sort::ROWS.iter().filter(|row| row.rank.is_some()) {
            let sort = sort_name(&row.sort).expect("a row translates to a sort");
            assert_eq!(
                text(&eq(var("x"), int_literal(1)), &[("x", sort)]),
                format!("x = (1 : {})", row.lean),
                "{}",
                row.name
            );
        }
    }

    #[test]
    fn rat_is_a_quotient_at_rational_and_a_cast_elsewhere() {
        let half = Term::Rat(Ratio::new(1, 2).expect("1/2"));
        assert_eq!(
            text(&eq(half.clone(), half.clone()), &[]),
            "((1 : ℚ) / 2) = ((1 : ℚ) / 2)"
        );
        assert_eq!(
            text(&eq(half, var("x")), &[("x", Sort::Real)]),
            "(↑((1 : ℚ) / 2) : ℝ) = x"
        );
    }

    #[test]
    fn a_narrower_term_is_cast_into_the_wider_position() {
        let half = Term::Rat(Ratio::new(1, 2).expect("1/2"));
        assert_eq!(
            text(&eq(var("x"), half), &[("x", int())]),
            "(↑x : ℚ) = ((1 : ℚ) / 2)"
        );
        let sum = Term::Add(var("x").boxed(), int_literal(1).boxed());
        assert_eq!(
            text(&eq(sum, var("y")), &[("x", int()), ("y", Sort::Real)]),
            "(↑(x + (1 : ℤ)) : ℝ) = y"
        );
    }

    #[test]
    fn imag_is_one_complex_node() {
        let one = Term::Imag(Ratio::ONE);
        assert_eq!(text(&eq(one.clone(), one), &[]), "Complex.I = Complex.I");
        let three_halves = Term::Imag(Ratio::new(3, 2).expect("3/2"));
        assert_eq!(
            text(&eq(three_halves.clone(), three_halves), &[]),
            "((↑((3 : ℚ) / 2) : ℂ) * Complex.I) = ((↑((3 : ℚ) / 2) : ℂ) * Complex.I)"
        );
        // A zero before `i` is a zero factor, and the numeral is what it denotes.
        let zero = Term::Imag(Ratio::ZERO);
        assert_eq!(text(&eq(zero.clone(), zero), &[]), "(0 : ℂ) = (0 : ℂ)");
    }

    #[test]
    fn ints_is_set_univ_at_the_integers() {
        assert_eq!(
            text(&eq(Term::Ints, Term::Ints), &[]),
            "(Set.univ : Set ℤ) = (Set.univ : Set ℤ)"
        );
    }

    #[test]
    fn rats_is_set_univ_at_the_rationals() {
        assert_eq!(
            text(&eq(Term::Rats, Term::Rats), &[]),
            "(Set.univ : Set ℚ) = (Set.univ : Set ℚ)"
        );
    }

    #[test]
    fn reals_is_set_univ_at_the_reals() {
        assert_eq!(
            text(&eq(Term::Reals, Term::Reals), &[]),
            "(Set.univ : Set ℝ) = (Set.univ : Set ℝ)"
        );
    }

    #[test]
    fn complexes_is_set_univ_at_the_complexes() {
        assert_eq!(
            text(&eq(Term::Complexes, Term::Complexes), &[]),
            "(Set.univ : Set ℂ) = (Set.univ : Set ℂ)"
        );
    }

    #[test]
    fn any_is_set_univ_at_the_opaque_type() {
        assert_eq!(
            text(&eq(Term::Any, Term::Any), &[]),
            "(Set.univ : Set Any) = (Set.univ : Set Any)"
        );
    }

    #[test]
    fn a_signature_at_any_is_the_opaque_type() {
        let env = env();
        let mut sorts = Sorts::default();
        let mut collected = Collected::default();
        let recorded = Recorded::default();
        let mut ctx = Ctx::new(&env, &mut sorts, &recorded, &mut collected);
        assert_eq!(
            ctx.signature(&[SortName::Any], Some(&SortName::Any))
                .expect("Any is a sort"),
            "Any → Any"
        );
        assert_eq!(
            ctx.signature(&[SortName::Any], None)
                .expect("Any is a sort"),
            "Any → Prop"
        );
    }

    #[test]
    fn empty_is_the_empty_set_at_its_element_sort() {
        assert_eq!(
            text(
                &Formula::Atom(Atom::In(var("x"), Term::Empty)),
                &[("x", int())]
            ),
            "x ∈ (∅ : Set ℤ)"
        );
    }

    #[test]
    fn add_is_lean_addition_with_each_operand_at_the_sum_sort() {
        let sum = Term::Add(var("x").boxed(), int_literal(1).boxed());
        assert_eq!(
            text(&eq(sum.clone(), sum), &[("x", int())]),
            "(x + (1 : ℤ)) = (x + (1 : ℤ))"
        );
    }

    #[test]
    fn mul_is_lean_multiplication() {
        let product = Term::Mul(var("x").boxed(), int_literal(2).boxed());
        assert_eq!(
            text(&eq(product.clone(), product), &[("x", int())]),
            "(x * (2 : ℤ)) = (x * (2 : ℤ))"
        );
    }

    #[test]
    fn sub_is_subtraction_at_a_number_and_difference_at_a_set() {
        let numbers = Term::Sub(var("x").boxed(), var("y").boxed());
        assert_eq!(
            text(&eq(numbers.clone(), numbers), &[("x", int()), ("y", int())]),
            "(x - y) = (x - y)"
        );
        let sets = Term::Sub(var("x").boxed(), var("y").boxed());
        assert_eq!(
            text(
                &eq(sets.clone(), sets),
                &[("x", set(int())), ("y", set(int()))]
            ),
            "(x \\ y) = (x \\ y)"
        );
    }

    #[test]
    fn union_is_lean_union() {
        let union = Term::Union(var("x").boxed(), var("y").boxed());
        assert_eq!(
            text(
                &eq(union.clone(), union),
                &[("x", set(int())), ("y", set(int()))]
            ),
            "(x ∪ y) = (x ∪ y)"
        );
    }

    #[test]
    fn inter_is_lean_intersection() {
        let inter = Term::Inter(var("x").boxed(), var("y").boxed());
        assert_eq!(
            text(
                &eq(inter.clone(), inter),
                &[("x", set(int())), ("y", set(int()))]
            ),
            "(x ∩ y) = (x ∩ y)"
        );
    }

    #[test]
    fn power_is_lean_powerset() {
        let power = Term::Power(Term::Ints.boxed());
        assert_eq!(
            text(&eq(power.clone(), power), &[]),
            "𝒫 (Set.univ : Set ℤ) = 𝒫 (Set.univ : Set ℤ)"
        );
    }

    #[test]
    fn comprehend_is_a_lean_set_builder() {
        let set = Term::Comprehend(Box::new(Bind {
            var: "n".to_owned(),
            set: Term::Ints,
            body: Formula::Atom(Atom::Lt(int_literal(0), var("n"))).boxed(),
        }));
        assert_eq!(
            text(&Formula::Atom(Atom::In(var("x"), set)), &[("x", int())]),
            "x ∈ {n ∈ (Set.univ : Set ℤ) | (0 : ℤ) < n}"
        );
    }

    #[test]
    fn rule_justification_names_the_rule_and_its_citations() {
        let written = Justification::Rule {
            rule: Rule::Hypothesis,
            refs: vec![ast::Ref::Given(1)],
            terms: vec![int_literal(1)],
            arguments: Vec::new(),
        };
        assert_eq!(justification(&written), "hypothesis (h1) [1]");
    }

    #[test]
    fn cite_justification_names_the_lemma_and_its_arguments() {
        let written = Justification::Cite {
            lemma: "Nonneg_of_subset".to_owned(),
            refs: vec![ast::Ref::Step(2)],
            arguments: vec![Argument {
                param: "P".to_owned(),
                value: Value::Formula(p(var("n"))),
            }],
        };
        assert_eq!(justification(&written), "Nonneg_of_subset(h2, P := P(n))");
    }

    #[test]
    fn block_justification_names_the_rule_and_the_fact_it_eliminates() {
        let written = Justification::Block {
            rule: Rule::OrElim,
            refs: vec![ast::Ref::Step(1)],
            blocks: Vec::new(),
            arguments: Vec::new(),
        };
        assert_eq!(justification(&written), "or_elim (h1)");
    }

    /// A block rule's comment names the argument it carries, as the printer does: one list, whichever
    /// rule of the three the step is.
    #[test]
    fn block_justification_names_its_argument() {
        let written = Justification::Block {
            rule: Rule::AllIntro,
            refs: vec![ast::Ref::Step(1)],
            blocks: Vec::new(),
            arguments: vec![Argument {
                param: "P".to_owned(),
                value: Value::Formula(p(var("n"))),
            }],
        };
        assert_eq!(justification(&written), "all_intro (h1, P := P(n))");
    }

    #[test]
    fn a_difference_at_an_unresolved_sort_is_refused() {
        let difference = Term::Sub(var("a").boxed(), var("b").boxed());
        let error = render(
            &eq(difference.clone(), difference),
            &[("a", Sort::Var(0)), ("b", Sort::Var(1))],
            &env(),
        )
        .expect_err("no sort is fixed");
        assert!(error.contains("set or a number"), "{error}");
    }

    #[test]
    fn a_union_at_an_unresolved_sort_is_refused() {
        let union = Term::Union(var("a").boxed(), var("b").boxed());
        let error = render(
            &eq(union.clone(), union),
            &[("a", Sort::Var(0)), ("b", Sort::Var(1))],
            &env(),
        )
        .expect_err("no sort is fixed");
        assert!(error.contains("set or a number"), "{error}");
    }

    #[test]
    fn an_intersection_at_an_unresolved_sort_is_refused() {
        let inter = Term::Inter(var("a").boxed(), var("b").boxed());
        let error = render(
            &eq(inter.clone(), inter),
            &[("a", Sort::Var(0)), ("b", Sort::Var(1))],
            &env(),
        )
        .expect_err("no sort is fixed");
        assert!(error.contains("set or a number"), "{error}");
    }

    /// A sort constructor's argument that is itself a constructor is parenthesized: a set of sets
    /// is `Set (Set ℤ)`, and Lean reads an unparenthesized `Set Set ℤ` as `(Set Set) ℤ`, which does
    /// not typecheck.
    #[test]
    fn a_nested_sort_constructor_is_parenthesized() {
        fn sort_text(sort: Sort) -> String {
            let env = env();
            let mut sorts = Sorts::default();
            let recorded = Recorded::default();
            let mut collected = Collected::default();
            let mut ctx = Ctx::new(&env, &mut sorts, &recorded, &mut collected);
            ctx.sort(&sort).expect("the sort translates")
        }
        assert_eq!(sort_text(set(int())), "Set ℤ");
        assert_eq!(sort_text(set(set(int()))), "Set (Set ℤ)");
        assert_eq!(sort_text(set(seq(int()))), "Set (List ℤ)");
        assert_eq!(sort_text(seq(set(int()))), "List (Set ℤ)");
    }

    /// A term's own type annotation is a constructor's argument too: an empty set of sets and a
    /// sequence of sets parenthesize the element sort, so Lean does not read `Set Set ℤ`.
    #[test]
    fn a_nested_element_sort_is_parenthesized_in_an_annotation() {
        assert_eq!(
            text(
                &Formula::Atom(Atom::In(var("x"), Term::Empty)),
                &[("x", set(int()))]
            ),
            "x ∈ (∅ : Set (Set ℤ))"
        );
        assert_eq!(
            text(&eq(Term::Nil, var("xs")), &[("xs", seq(set(int())))]),
            "([] : List (Set ℤ)) = xs"
        );
    }

    #[test]
    fn an_unresolved_value_sort_becomes_a_type_parameter() {
        assert_eq!(
            text(
                &eq(var("x"), var("y")),
                &[("x", Sort::Var(3)), ("y", Sort::Var(3))]
            ),
            "x = y"
        );
    }

    #[test]
    fn a_left_associative_join_keeps_the_tree_it_was_given() {
        let joined = Formula::Or(
            Formula::Or(p(var("x")).boxed(), p(var("x")).boxed()).boxed(),
            p(var("x")).boxed(),
        );
        assert_eq!(text(&joined, &[("x", int())]), "((P x) ∨ (P x)) ∨ (P x)");
        let nested = Formula::Or(
            p(var("x")).boxed(),
            Formula::Or(p(var("x")).boxed(), p(var("x")).boxed()).boxed(),
        );
        assert_eq!(text(&nested, &[("x", int())]), "(P x) ∨ ((P x) ∨ (P x))");
    }

    #[test]
    fn a_set_join_at_one_level_keeps_the_tree_it_was_given() {
        let inter = Term::Inter(
            Term::Union(var("a").boxed(), var("b").boxed()).boxed(),
            var("c").boxed(),
        );
        let scope = [("a", set(int())), ("b", set(int())), ("c", set(int()))];
        assert_eq!(
            text(&eq(inter.clone(), inter), &scope),
            "((a ∪ b) ∩ c) = ((a ∪ b) ∩ c)"
        );
    }

    #[test]
    fn the_translation_commutes_with_substitute_and_rename() {
        let formula = Formula::And(
            Formula::Atom(Atom::In(var("x"), Term::Ints)).boxed(),
            eq(
                Term::Add(var("x").boxed(), int_literal(1).boxed()),
                var("y"),
            )
            .boxed(),
        );
        let scope = [("x", int()), ("y", int())];
        let before = text(&formula, &scope);
        assert!(before.contains(" y"), "{before}");
        let substituted = substitute(&formula, "y", &var("x"), &mut Fresh::default());
        let renamed = formula.rename("y", &"x".to_owned());
        assert_eq!(
            text(&substituted, &scope),
            text(&renamed, &scope),
            "substitute and rename agree"
        );
        assert_eq!(text(&substituted, &scope), before.replace(" y", " x"));
    }

    fn seq(sort: Sort) -> Sort {
        Sort::Seq(Box::new(sort))
    }

    fn sequence() -> Term {
        Term::Seq(Box::new(SortName::Int))
    }

    #[test]
    fn a_sequence_sort_is_a_lean_list() {
        let env = env();
        let mut sorts = Sorts::default();
        let mut collected = Collected::default();
        let recorded = Recorded::default();
        let mut ctx = Ctx::new(&env, &mut sorts, &recorded, &mut collected);
        assert_eq!(ctx.sort(&seq(int())).expect("a sort"), "List ℤ");
        assert_eq!(ctx.sort(&seq(set(int()))).expect("a sort"), "List (Set ℤ)");
    }

    #[test]
    fn a_sequence_term_is_a_lean_list_operation() {
        let list = Term::Cons(int_literal(1).boxed(), Term::Nil.boxed());
        assert_eq!(
            text(&eq(list.clone(), list), &[]),
            "(List.cons (1 : ℤ) ([] : List ℤ)) = (List.cons (1 : ℤ) ([] : List ℤ))"
        );
        let scope = [("xs", seq(int()))];
        let xs = || var("xs");
        assert_eq!(
            text(&eq(Term::Length(xs().boxed()), int_literal(1)), &scope),
            "(Ledger.length xs) = (1 : ℤ)"
        );
        assert_eq!(
            text(&eq(Term::Product(xs().boxed()), int_literal(1)), &scope),
            "(List.prod xs) = (1 : ℤ)"
        );
        assert_eq!(
            text(
                &eq(
                    Term::Nth(xs().boxed(), int_literal(0).boxed(), Term::Int(0).boxed()),
                    int_literal(1)
                ),
                &scope
            ),
            "(Ledger.seq_nth xs (0 : ℤ) (0 : ℤ)) = (1 : ℤ)"
        );
        assert_eq!(
            text(&eq(Term::Append(xs().boxed(), xs().boxed()), xs()), &scope),
            "(List.append xs xs) = xs"
        );
        assert_eq!(
            text(&eq(sequence(), sequence()), &[]),
            "(Set.univ : Set (List ℤ)) = (Set.univ : Set (List ℤ))"
        );
    }

    /// The ledger's `length` is an `Int`, so it adds into an integer sum: Lean's `List.length` is a
    /// `ℕ`, and `(1 : ℤ) + List.length xs` is not a term.
    #[test]
    fn length_is_the_int_the_ledger_term_is() {
        let sum = Term::Add(
            int_literal(1).boxed(),
            Term::Length(var("xs").boxed()).boxed(),
        );
        assert_eq!(
            text(&eq(sum, var("y")), &[("xs", seq(int())), ("y", int())]),
            "((1 : ℤ) + (Ledger.length xs)) = y"
        );
    }

    /// `nth` takes the ledger's `ℤ` index at any value, so a symbolic one is a term: the Lean
    /// `List.get` takes a `Fin`, which no `ℤ` is.
    #[test]
    fn nth_is_the_total_helper_at_an_int_index() {
        assert_eq!(
            text(
                &eq(
                    Term::Nth(var("xs").boxed(), var("k").boxed(), Term::Int(0).boxed()),
                    int_literal(0)
                ),
                &[("xs", seq(int())), ("k", int())]
            ),
            "(Ledger.seq_nth xs k (0 : ℤ)) = (0 : ℤ)"
        );
    }

    /// `all xs in Seq T: F` is a `∀ xs : List T, F`, and a membership in the sort constant is `True`.
    #[test]
    fn a_sequence_binder_states_no_membership_guard() {
        let member = Formula::Atom(Atom::In(var("xs"), sequence()));
        assert_eq!(
            text(&all("xs", sequence(), member.clone()), &[]),
            "∀ xs : List ℤ, True"
        );
        assert_eq!(text(&member, &[("xs", seq(int()))]), "True");
    }

    /// A list element that is a symbol's application is parenthesized: without the parentheses
    /// `List.cons f x ...` applies `f` to the rest of the list instead of consing `f(x)`.
    #[test]
    fn an_applied_element_of_a_list_is_parenthesized() {
        let one = || Term::Cons(f(var("x")).boxed(), Term::Nil.boxed());
        assert_eq!(
            text(&eq(one(), one()), &[("x", int())]),
            "(List.cons (f x) ([] : List ℤ)) = (List.cons (f x) ([] : List ℤ))"
        );
    }
}
