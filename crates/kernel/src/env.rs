#[path = "pattern.rs"]
pub mod pattern;

use std::collections::{BTreeMap, BTreeSet};

use ast::decl::Pattern;
use ast::{
    Atom, Bind, Body, Carrier, Clauses, Data, Def, FBind, FoldBind, Formula, FormulaLet, Function,
    Lemma, MatchArm, Name, Opaque, Param, Predicate, Relation, SortName, Symbol, TBind, Term,
    TermLet, Value,
};

use crate::datatype::Datatypes;
use crate::function::Functions;
use crate::quotient::{CanonInfo, QuotientInfo};
use crate::relation::Relations;

use crate::sort::{Nils, Scope, Sort, Sorts, Written};
use crate::subst::{Fresh, Instantiation, instantiate, instantiate_term, own_vars_term};

/// A lemma's statement, without its proof: what a citation is checked against, and the sort
/// parameters its signature mentions, which a citation instantiates at the caller's sort.
#[derive(Clone)]
pub struct Signature {
    pub params: Vec<Param>,
    pub given: Vec<Formula>,
    pub prove: Formula,
    pub parameters: Vec<Name>,
}

/// A symbol's signature as the kernel holds it: the sort of each argument, and the sort of the
/// value the whole application has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSignature {
    pub arguments: Vec<Sort>,
    pub result: Sort,
    /// The sort parameters the signature mentions, which an application instantiates.
    pub parameters: Vec<Name>,
}

impl SymbolSignature {
    fn of(
        symbol: &Symbol,
        datatypes: &Datatypes,
        bound: &BTreeSet<Name>,
        carriers: &BTreeSet<Name>,
    ) -> SymbolSignature {
        let sorts: Vec<SortName> = symbol
            .arguments
            .iter()
            .chain(std::iter::once(&symbol.result))
            .cloned()
            .collect();
        let mut parameters = BTreeSet::new();
        for sort in &sorts {
            collect_parameters(sort, datatypes, bound, carriers, &mut parameters);
        }
        SymbolSignature {
            arguments: symbol
                .arguments
                .iter()
                .map(|sort| sort_of_name_with(sort, Some(datatypes)))
                .collect(),
            result: sort_of_name_with(&symbol.result, Some(datatypes)),
            parameters: parameters.into_iter().collect(),
        }
    }
}

/// The sort parameters a definition's formal sorts mention: a carrier of a declared sort's
/// parameter, or an opaque sort name no declaration owns, which a defining module's parameter
/// still reads as polymorphic once the definition is imported without its carrier line.
fn collect_parameters(
    name: &SortName,
    datatypes: &Datatypes,
    bound: &BTreeSet<Name>,
    carriers: &BTreeSet<Name>,
    into: &mut BTreeSet<Name>,
) {
    match name {
        SortName::Opaque(held) => {
            if datatypes.parameter(held)
                || bound.contains(held)
                || (!carriers.contains(held) && !declared_sort(held, datatypes))
            {
                into.insert(held.clone());
            }
        }
        SortName::Seq(inner) | SortName::Set(inner) => {
            collect_parameters(inner, datatypes, bound, carriers, into);
        }
        SortName::Applied(name, arguments) => {
            collect_parameters(
                &SortName::Opaque(name.clone()),
                datatypes,
                bound,
                carriers,
                into,
            );
            for argument in arguments {
                collect_parameters(argument, datatypes, bound, carriers, into);
            }
        }
        SortName::Indexed(name, arguments, _) => {
            collect_parameters(
                &SortName::Opaque(name.clone()),
                datatypes,
                bound,
                carriers,
                into,
            );
            for argument in arguments {
                collect_parameters(argument, datatypes, bound, carriers, into);
            }
        }
        SortName::Product(left, right) => {
            collect_parameters(left, datatypes, bound, carriers, into);
            collect_parameters(right, datatypes, bound, carriers, into);
        }
        SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {}
    }
}

fn declared_sort(name: &str, datatypes: &Datatypes) -> bool {
    datatypes.declares(name)
}

/// Bind a container field's recursive occurrence against the actual argument sort, descending the
/// `Seq` steps to the occurrence at its index tuple so the constructor's local index variables are
/// bound as a direct recursive field's are.
fn bind_container_walk(
    node: &ast::decl::Nest,
    actual: &Sort,
    data: &Data,
    datatypes: &Datatypes,
    value_terms: &BTreeMap<Name, Term>,
    indices: &mut BTreeMap<Name, Term>,
    sorts: &mut Sorts,
) -> Result<(), String> {
    use ast::decl::Nest;
    match node {
        Nest::Seq { sort, inner } => match sorts.find(actual) {
            Sort::Seq(element) => bind_container_walk(
                inner,
                &element,
                data,
                datatypes,
                value_terms,
                indices,
                sorts,
            ),
            other => sorts
                .unify(&sort_of_name_with(sort, Some(datatypes)), &other)
                .map_err(|reason| reason.to_string()),
        },
        Nest::Leaf { arguments, terms } => {
            let written = SortName::Indexed(data.name.clone(), arguments.clone(), terms.clone());
            let actual = sorts.find(actual);
            let actual_terms = match &actual {
                Sort::Indexed(other, _, actual_terms)
                    if other == &data.name && actual_terms.len() == data.term_arity() =>
                {
                    actual_terms.clone()
                }
                Sort::Var(_) => {
                    let mut fresh = Vec::with_capacity(data.term_arity());
                    for _ in 0..data.value_params.len() {
                        fresh.push(sorts.fresh_term());
                    }
                    for _ in 0..data.indices.len() {
                        fresh.push(sorts.fresh_term());
                    }
                    let sort_args = data.params.iter().cloned().map(Sort::Opaque).collect();
                    sorts
                        .unify(
                            &actual,
                            &Sort::Indexed(data.name.clone(), sort_args, fresh.clone()),
                        )
                        .map_err(|reason| reason.to_string())?;
                    fresh
                }
                other => {
                    return Err(format!(
                        "the recursive occurrence is at {}, and the field writes {written}",
                        other
                    ));
                }
            };
            let leading = data.value_params.len();
            for (pattern, actual_term) in terms[..leading].iter().zip(&actual_terms[..leading]) {
                let resolved = crate::datatype::substitute_index(pattern, value_terms)?;
                let resolved = sorts.resolve_term(&resolved);
                sorts
                    .unify_term(&resolved, actual_term)
                    .map_err(|reason| reason.to_string())?;
            }
            crate::datatype::bind_index_tuple(&terms[leading..], &actual_terms[leading..], indices)
        }
        Nest::Container { positions, .. } => {
            let Sort::Applied(_, arguments) = sorts.find(actual) else {
                return Err(format!(
                    "the recursive occurrence is at {}, and the field writes a container",
                    sorts.find(actual)
                ));
            };
            for (position, child) in positions {
                let Some(argument) = arguments.get(*position) else {
                    return Err(format!(
                        "the container has no argument {position}, and the field writes its recursive occurrence there"
                    ));
                };
                bind_container_walk(
                    child,
                    argument,
                    data,
                    datatypes,
                    value_terms,
                    indices,
                    sorts,
                )?;
            }
            Ok(())
        }
    }
}

/// Bind a container field's recursive occurrence against the actual argument sort, descending the
/// `Seq` steps to the occurrence at its index tuple so the constructor's local index variables are
/// bound as a direct recursive field's are.
fn bind_container_field(
    nesting: &ast::Recursion,
    actual: &Sort,
    data: &Data,
    datatypes: &Datatypes,
    value_terms: &BTreeMap<Name, Term>,
    indices: &mut BTreeMap<Name, Term>,
    sorts: &mut Sorts,
) -> Result<(), String> {
    let Some(_first) = nesting.first_container_sort() else {
        return Ok(());
    };
    bind_container_walk(
        &nesting.root,
        actual,
        data,
        datatypes,
        value_terms,
        indices,
        sorts,
    )
}

/// The kernel sort a signature's name denotes.
pub(crate) fn sort_of_name(name: &SortName) -> Sort {
    sort_of_name_with(name, None)
}

/// The same, reading a declared sort's applied arguments: a parameterized sort at its own
/// parameters is `Opaque`, and one at any other arguments carries them as `Applied`; an indexed
/// family carries both its sort arguments and its index tuple.
pub(crate) fn sort_of_name_with(name: &SortName, _datatypes: Option<&Datatypes>) -> Sort {
    let convert = |inner: &SortName| sort_of_name_with(inner, None);
    match name {
        SortName::Int => Sort::Int,
        SortName::Rat => Sort::Rat,
        SortName::Real => Sort::Real,
        SortName::Complex => Sort::Complex,
        SortName::Any => Sort::Any,
        SortName::Seq(inner) => Sort::Seq(Box::new(convert(inner))),
        SortName::Set(inner) => Sort::Set(Box::new(convert(inner))),
        SortName::Product(left, right) => {
            Sort::Product(Box::new(convert(left)), Box::new(convert(right)))
        }
        SortName::Opaque(name) => Sort::Opaque(name.clone()),
        SortName::Applied(name, arguments) => {
            Sort::Applied(name.clone(), arguments.iter().map(convert).collect())
        }
        SortName::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments.iter().map(convert).collect(),
            terms.clone(),
        ),
    }
}

/// A written sort with a declaration's parameters replaced by the kernel sorts of one application.
fn sort_of_named_with(
    name: &SortName,
    parameters: &BTreeMap<Name, Sort>,
    datatypes: &Datatypes,
) -> Sort {
    let convert = |inner: &SortName| sort_of_named_with(inner, parameters, datatypes);
    match name {
        SortName::Opaque(held) if parameters.contains_key(held) => parameters[held].clone(),
        SortName::Seq(inner) => Sort::Seq(Box::new(convert(inner))),
        SortName::Set(inner) => Sort::Set(Box::new(convert(inner))),
        SortName::Product(left, right) => {
            Sort::Product(Box::new(convert(left)), Box::new(convert(right)))
        }
        SortName::Applied(name, arguments) => {
            Sort::Applied(name.clone(), arguments.iter().map(convert).collect())
        }
        SortName::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments.iter().map(convert).collect(),
            terms.clone(),
        ),
        other => sort_of_name_with(other, Some(datatypes)),
    }
}

/// Infer a declaration's sort parameters from a field pattern and the sort an application supplies.
fn infer_sort_arguments(
    written: &SortName,
    found: &Sort,
    data: &Data,
    map: &mut BTreeMap<Name, Sort>,
    sorts: &mut Sorts,
) {
    match (written, found) {
        (SortName::Opaque(parameter), found) if data.params.contains(parameter) => {
            let found = sorts.find(found);
            if !map.contains_key(parameter)
                && !matches!(found, Sort::Var(_))
                && found != Sort::Opaque(data.name.clone())
            {
                map.insert(parameter.clone(), found);
            }
        }
        (SortName::Applied(written, wargs), Sort::Applied(actual, fargs))
            if written == actual && wargs.len() == fargs.len() =>
        {
            for (written, found) in wargs.iter().zip(fargs) {
                infer_sort_arguments(written, found, data, map, sorts);
            }
        }
        (SortName::Indexed(written, wargs, _), Sort::Indexed(actual, fargs, _))
            if written == actual && wargs.len() == fargs.len() =>
        {
            for (written, found) in wargs.iter().zip(fargs) {
                infer_sort_arguments(written, found, data, map, sorts);
            }
        }
        (SortName::Seq(written), Sort::Seq(found)) | (SortName::Set(written), Sort::Set(found)) => {
            infer_sort_arguments(written, found, data, map, sorts);
        }
        (SortName::Product(wl, wr), Sort::Product(fl, fr)) => {
            infer_sort_arguments(wl, fl, data, map, sorts);
            infer_sort_arguments(wr, fr, data, map, sorts);
        }
        _ => {}
    }
}

/// A term written as a sort argument: `Z` is `Int`, `A` its carrier, and a declared sort call its
/// application.
fn sort_of_term_argument(term: &Term, env: &Env) -> Option<Sort> {
    match term {
        Term::Ints => Some(Sort::Int),
        Term::Rats => Some(Sort::Rat),
        Term::Reals => Some(Sort::Real),
        Term::Complexes => Some(Sort::Complex),
        Term::Any => Some(Sort::Any),
        Term::Var(name) | Term::Opaque(name) => {
            if let Some(row) = ast::sort::named(name) {
                Some(sort_of_name_with(&row.sort, Some(env.datatypes())))
            } else {
                Some(Sort::Opaque(name.clone()))
            }
        }
        Term::Power(inner) => Some(Sort::Set(Box::new(sort_of_term_argument(inner, env)?))),
        Term::Seq(sort) => Some(Sort::Seq(Box::new(sort_of_name_with(
            sort,
            Some(env.datatypes()),
        )))),
        Term::Universe(inner) => Some(Sort::Set(Box::new(sort_of_term_argument(inner, env)?))),
        Term::Call(name, args) => {
            if let Some(quotient) = env.quotient(name) {
                let total = quotient.params.len() + quotient.value_params.len();
                if args.len() != total {
                    return None;
                }
                let leading = quotient.params.len();
                let sort_args: Vec<Sort> = args[..leading]
                    .iter()
                    .map(|argument| sort_of_term_argument(argument, env))
                    .collect::<Option<_>>()?;
                return Some(if quotient.value_params.is_empty() {
                    if quotient.params.is_empty() {
                        Sort::Opaque(name.clone())
                    } else {
                        Sort::Applied(name.clone(), sort_args)
                    }
                } else {
                    Sort::Indexed(name.clone(), sort_args, args[leading..].to_vec())
                });
            }
            let data = env.datatypes().sort(name)?;
            let leading = data.params.len();
            let sort_args: Vec<Sort> = args
                .get(..leading)?
                .iter()
                .map(|argument| sort_of_term_argument(argument, env))
                .collect::<Option<_>>()?;
            if data.indexed() {
                Some(Sort::Indexed(
                    name.clone(),
                    sort_args,
                    args[leading..].to_vec(),
                ))
            } else {
                Some(Sort::Applied(name.clone(), sort_args))
            }
        }
        _ => None,
    }
}

/// The written sort a kernel sort is, and `None` for one nothing has solved: the inverse of
/// `sort_of_name`. An indexed family is written at its declaration's sort parameters and its index
/// tuple, so its set constant is `Vec(A, n)` and not an unparameterised `Vec(n)`.
pub(crate) fn sort_name_of<'a, F>(sort: &Sort, parameters: &F) -> Option<SortName>
where
    F: Fn(&str) -> Option<&'a [Name]>,
{
    let _ = parameters;
    sort_name_of_inner(sort)
}

fn sort_name_of_inner(sort: &Sort) -> Option<SortName> {
    Some(match sort {
        Sort::Int => SortName::Int,
        Sort::Rat => SortName::Rat,
        Sort::Real => SortName::Real,
        Sort::Complex => SortName::Complex,
        Sort::Any => SortName::Any,
        Sort::Opaque(name) => SortName::Opaque(name.clone()),
        Sort::Applied(name, arguments) => SortName::Applied(
            name.clone(),
            arguments
                .iter()
                .map(sort_name_of_inner)
                .collect::<Option<_>>()?,
        ),
        Sort::Indexed(name, arguments, indices) => SortName::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(sort_name_of_inner)
                .collect::<Option<_>>()?,
            indices.clone(),
        ),
        Sort::Set(inner) => SortName::Set(Box::new(sort_name_of_inner(inner)?)),
        Sort::Seq(inner) => SortName::Seq(Box::new(sort_name_of_inner(inner)?)),
        Sort::Product(left, right) => SortName::Product(
            Box::new(sort_name_of_inner(left)?),
            Box::new(sort_name_of_inner(right)?),
        ),
        Sort::Var(_) => return None,
    })
}

/// The sort of a carrier's set constant: `Group` as a term is the set of its elements, so a
/// quantifier or a membership over it has the carrier's own sort.
pub(crate) fn set_constant(name: &Name) -> Sort {
    set_constant_of(&Term::Opaque(name.clone()))
}

/// The sort of a term that is a sort's set constant: the sort naming it, one `Set` above, so the
/// universe a quantifier ranges over and the sort it was written for are one fact of the table.
fn set_constant_of(term: &Term) -> Sort {
    let sort = ast::sort::constant_sort(term).expect("a set constant names one sort");
    Sort::Set(Box::new(sort_of_name(&sort)))
}

/// Every declaration read so far.
pub struct Env {
    defs: BTreeMap<Name, Def>,
    scoped: Vec<BTreeMap<Name, Def>>,
    lemmas: BTreeMap<Name, Signature>,
    symbols: BTreeMap<Name, SymbolSignature>,
    predicates: BTreeMap<Name, Vec<Sort>>,
    predicate_parameters: BTreeMap<Name, Vec<Name>>,
    /// The declared carriers: a name that is both a sort and the set constant of its elements.
    carriers: BTreeSet<Name>,
    bound: BTreeSet<Name>,
    datatypes: Datatypes,
    functions: Functions,
    relations: Relations,
    quotients: BTreeMap<Name, QuotientInfo>,
    quotient_maps: BTreeMap<Name, Name>,
    quotient_reps: BTreeMap<Name, Name>,
    quotient_canons: BTreeMap<Name, CanonInfo>,
    proved: BTreeSet<Name>,
    /// The predicate parameters of the lemma being checked: a name and its arity.
    parameters: Vec<BTreeMap<Name, usize>>,
    defining: Option<Name>,
    defining_group: BTreeSet<Name>,
    premises: Vec<Formula>,
}

impl Default for Env {
    /// The registry every environment starts with: the built-in sequence's declaration, which no
    /// `data` line writes and no module owns.
    fn default() -> Env {
        Env {
            defs: BTreeMap::new(),
            scoped: Vec::new(),
            lemmas: BTreeMap::new(),
            symbols: BTreeMap::new(),
            predicates: BTreeMap::new(),
            predicate_parameters: BTreeMap::new(),
            carriers: BTreeSet::new(),
            bound: BTreeSet::new(),
            datatypes: Datatypes::new(),
            functions: Functions::default(),
            relations: Relations::default(),
            quotients: BTreeMap::new(),
            quotient_maps: BTreeMap::new(),
            quotient_reps: BTreeMap::new(),
            quotient_canons: BTreeMap::new(),
            proved: BTreeSet::new(),
            parameters: Vec::new(),
            defining: None,
            defining_group: BTreeSet::new(),
            premises: Vec::new(),
        }
    }
}

/// The five set formers whose keyword spelling elaborates to a definition when one is in scope.
pub const SET_FORMERS: [&str; 5] = ["Power_set", "Union", "S_union", "Pair_set", "Empty_set"];

impl Env {
    /// A definition may name this tree's statements and sets, and nothing may reuse its name.
    pub fn define(&mut self, def: &Def, bound: &[Name]) -> Result<(), String> {
        self.refuse_reused(&def.name, bound)?;
        let mut resolved = def.clone();
        resolved.body = self.resolve_body(def)?;
        match self.scoped.last_mut() {
            Some(scope) => {
                scope.insert(def.name.clone(), resolved);
            }
            None => {
                self.defs.insert(def.name.clone(), resolved);
            }
        }
        Ok(())
    }

    /// Refuse a name already carried by a declaration, or a variable in scope.
    fn refuse_reused(&self, name: &str, bound: &[Name]) -> Result<(), String> {
        if self.taken(name) || bound.iter().any(|held| held == name) {
            return Err(format!(
                "{name} is already a name, so it cannot be defined again"
            ));
        }
        Ok(())
    }

    /// Whether a name already belongs to a declaration: a definition, a lemma, a symbol, a
    /// predicate, or a carrier, whose name is both a sort and a set constant. The one read of a
    /// name the environment owns.
    fn taken(&self, name: &str) -> bool {
        self.defines(name)
            || self.lemmas.contains_key(name)
            || self.symbols.contains_key(name)
            || self.predicates.contains_key(name)
            || self.carriers.contains(name)
            || self.datatypes.declares(name)
            || self.functions.contains(name)
            || self.relations.contains(name)
            || self.quotients.contains_key(name)
            || self.quotient_maps.contains_key(name)
            || self.quotient_reps.contains_key(name)
            || self
                .quotient_canons
                .keys()
                .any(|sort| format!("{sort}_canon") == name)
            || self.relations.fact(name).is_some()
    }

    /// Record a symbol's signature. A symbol is a name no declaration may reuse, and its signature
    /// is all there is to it: nothing in the tree justifies a symbol, so nothing is unfolded.
    pub fn declare_symbol(&mut self, symbol: &Symbol) -> Result<(), String> {
        let name = &symbol.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as a symbol"
            ));
        }
        self.symbols.insert(
            name.clone(),
            SymbolSignature::of(symbol, &self.datatypes, &self.bound, &self.carriers),
        );
        Ok(())
    }

    /// Record a predicate's signature. A predicate is trusted to denote a relation of its signature,
    /// so it is part of the trusted base like a symbol, and its application is a statement.
    pub fn declare_predicate(&mut self, predicate: &Predicate) -> Result<(), String> {
        let name = &predicate.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as a predicate"
            ));
        }
        let arguments = predicate
            .arguments
            .iter()
            .map(|sort| self.sort_of_name(sort))
            .collect();
        let mut parameters = BTreeSet::new();
        for sort in &predicate.arguments {
            collect_parameters(
                sort,
                &self.datatypes,
                &self.bound,
                &self.carriers,
                &mut parameters,
            );
        }
        self.predicates.insert(name.clone(), arguments);
        self.predicate_parameters
            .insert(name.clone(), parameters.into_iter().collect());
        Ok(())
    }

    /// Record a declared carrier. Its name is a sort a signature may take and the set constant its
    /// elements belong to, so no other declaration and no binder may claim it.
    pub fn declare_opaque(&mut self, opaque: &Opaque) -> Result<(), String> {
        let name = &opaque.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as an opaque sort"
            ));
        }
        self.carriers.insert(name.clone());
        self.datatypes.record_carrier(name);
        Ok(())
    }

    /// Record a carrier: a sort parameter a declaration binds, free when its name is free and backed
    /// by the declared sort when the name is already one of that sort's parameters. Its name is both
    /// a sort and the set constant of its members, so no other declaration and no binder may claim it.
    pub fn declare_carrier(&mut self, carrier: &Carrier) -> Result<(), String> {
        let name = &carrier.name;
        if self.bound.contains(name) || (self.taken(name) && !self.is_declared_sort_parameter(name))
        {
            return Err(format!(
                "{name} is already a name, so it cannot be declared as a carrier"
            ));
        }
        self.carriers.insert(name.clone());
        self.datatypes.record_carrier(name);
        self.bound.insert(name.clone());
        Ok(())
    }

    /// The declared carrier sorts, whose names an index may be written at.
    pub fn declared_carriers(&self) -> &BTreeSet<Name> {
        self.datatypes.carriers()
    }

    /// Record a carrier sort name before its declaration is gated, for a data line registered first.
    pub fn reserve_carrier_sort(&mut self, name: &Name) {
        self.datatypes.record_carrier(name);
    }

    /// Whether a name is a parameter of a declared sort, a `data` line's or the built-in sequence
    /// declaration's own, which no `data` line registers.
    fn is_declared_sort_parameter(&self, name: &str) -> bool {
        self.datatypes.parameter(name)
            || self
                .datatypes
                .sort(ast::SEQUENCE)
                .is_some_and(|family| family.params.iter().any(|param| param == name))
    }

    /// Whether a name is a declared carrier, whose set constant a term of that sort names.
    pub fn is_carrier(&self, name: &str) -> bool {
        self.carriers.contains(name)
    }

    /// Record a declared inductive sort: its constructors, and the declaration they are written by.
    /// Its name and each parameter name the set their elements belong to, so `all u in Tree(A)` and
    /// `all x in A` are statements.
    pub fn declare_datatype(&mut self, data: &Data) -> Result<(), String> {
        self.datatypes.declare(data)?;
        self.carriers.insert(data.name.clone());
        self.carriers.extend(data.params.iter().cloned());
        Ok(())
    }

    /// Record a file's declared sorts, each materialized with the siblings of its mutual block in
    /// scope so a peer indexed field binds the constructor's local index variable.
    pub fn declare_datatypes(&mut self, datas: &[Data]) -> Result<(), String> {
        let all: BTreeMap<Name, Data> = datas
            .iter()
            .map(|data| (data.name.clone(), data.clone()))
            .collect();
        for data in datas {
            let siblings: BTreeMap<Name, Data> = data
                .mutual_siblings(&all)
                .into_iter()
                .filter_map(|name| all.get(&name).map(|held| (name, held.clone())))
                .collect();
            self.datatypes.declare_with(data, &siblings)?;
            self.carriers.insert(data.name.clone());
            self.carriers.extend(data.params.iter().cloned());
        }
        Ok(())
    }

    /// Record a quotient declaration after its obligations were checked: the quotient sort is a
    /// carrier whose set constant a quantifier ranges over, the class map is a term former, and
    /// the one law fact states both directions of the class map equality.
    pub fn declare_quotient(
        &mut self,
        info: &QuotientInfo,
        canon: Option<&CanonInfo>,
    ) -> Result<(), String> {
        let law = info.law_name();
        let rep = info.rep_name();
        let rep_law = info.rep_law_name();
        let mut names = vec![
            info.name.clone(),
            info.map.clone(),
            law.clone(),
            rep.clone(),
            rep_law.clone(),
        ];
        if canon.is_some() {
            names.push(info.rep_canon_name());
            names.push(info.canon_rep_name());
        }
        for name in &names {
            if self.taken(name) {
                return Err(format!(
                    "{name} is already a name, so it cannot be declared as a quotient{}",
                    if name == &info.name { " sort" } else { "" }
                ));
            }
        }
        for parameter in &info.params {
            if self.taken(parameter)
                && !self.is_declared_sort_parameter(parameter)
                && !self.carriers.contains(parameter)
            {
                return Err(format!(
                    "{parameter} is already a name, so it cannot be a parameter of {}",
                    info.name
                ));
            }
        }
        for parameter in &info.params {
            self.bound.insert(parameter.clone());
            self.carriers.insert(parameter.clone());
            self.datatypes.record_carrier(parameter);
        }
        self.carriers.insert(info.name.clone());
        self.quotients.insert(info.name.clone(), info.clone());
        self.quotient_maps
            .insert(info.map.clone(), info.name.clone());
        self.quotient_reps.insert(rep, info.name.clone());
        self.lemmas.insert(
            law,
            Signature {
                parameters: self.sort_parameters(info.law_params().iter().filter_map(|param| {
                    match param {
                        Param::Value { sort, .. } => sort.as_ref(),
                        Param::Predicate { .. } => None,
                    }
                })),
                params: info.law_params(),
                given: Vec::new(),
                prove: info.law_formula(),
            },
        );
        self.lemmas.insert(
            rep_law,
            Signature {
                parameters: self.sort_parameters(info.rep_params().iter().filter_map(|param| {
                    match param {
                        Param::Value { sort, .. } => sort.as_ref(),
                        Param::Predicate { .. } => None,
                    }
                })),
                params: info.rep_params(),
                given: Vec::new(),
                prove: info.rep_formula(),
            },
        );
        if let Some(canon) = canon {
            self.lemmas.insert(
                info.rep_canon_name(),
                Signature {
                    parameters: Vec::new(),
                    params: info.rep_canon_params(),
                    given: Vec::new(),
                    prove: info.rep_canon_formula(canon),
                },
            );
            self.lemmas.insert(
                info.canon_rep_name(),
                Signature {
                    parameters: Vec::new(),
                    params: info.canon_rep_params(),
                    given: Vec::new(),
                    prove: info.canon_rep_formula(canon),
                },
            );
            self.quotient_canons
                .insert(info.name.clone(), canon.clone());
        }
        Ok(())
    }

    /// The canonical-form obligation a quotient declared with one supplies.
    pub fn quotient_canon(&self, sort: &str) -> Option<&CanonInfo> {
        self.quotient_canons.get(sort)
    }

    /// The quotient a representative returns a base element of, when the name is one.
    pub fn quotient_of_rep(&self, name: &str) -> Option<&QuotientInfo> {
        self.quotient_reps
            .get(name)
            .and_then(|sort| self.quotients.get(sort))
    }

    /// The quotient a class map returns, when the name is one.
    pub fn quotient_of_map(&self, name: &str) -> Option<&QuotientInfo> {
        self.quotient_maps
            .get(name)
            .and_then(|sort| self.quotients.get(sort))
    }

    /// The quotient a sort name names, when it is one.
    pub fn quotient(&self, name: &str) -> Option<&QuotientInfo> {
        self.quotients.get(name)
    }

    /// Record a lemma as proved in this tree, so a quotient obligation cannot be an axiom or an
    /// import.
    pub fn mark_proved(&mut self, name: &Name) {
        self.proved.insert(name.clone());
    }

    pub fn is_proved(&self, name: &str) -> bool {
        self.proved.contains(name)
    }

    /// The declaration of the sort a name writes, when one declares it.
    pub fn datatype(&self, name: &str) -> Option<&Data> {
        self.datatypes.sort(name)
    }

    /// Every declared inductive sort, so a rule reads a declaration rather than a name.
    pub fn datatypes(&self) -> &Datatypes {
        &self.datatypes
    }

    /// The kernel sort a written sort denotes, carrying a declared sort's concrete arguments.
    pub fn sort_of_name(&self, name: &SortName) -> Sort {
        sort_of_name_with(name, Some(&self.datatypes))
    }

    /// A declaration field's kernel sort, with the arguments a field parser folded into it.
    pub fn field_sort(&self, field: &ast::Field) -> Sort {
        self.sort_of_name(&field.sort_name())
    }

    /// The clauses a `match` on this sort reads, when it reads any: a declared sort's constructors, or
    /// the built-in sequence's two.
    pub fn clauses(&self, sort: &ast::SortName) -> Option<Clauses> {
        self.datatypes.clauses(sort)
    }

    /// The clauses a `match` term reads at the scrutinee's sort: a declared sort's constructors, or
    /// the built-in sequence's two. Any other sort is refused, naming the sort it found.
    pub fn match_clauses(&self, sort: &Sort, sorts: &mut Sorts) -> Result<Clauses, String> {
        let found = sorts.find(sort);
        match &found {
            Sort::Seq(element) => {
                let parameters =
                    |name: &str| self.datatypes.sort(name).map(|data| data.params.as_slice());
                let name = sort_name_of(&sorts.find(element), &parameters).ok_or_else(|| {
                    format!("match reads {found}, and {found} is no declared sort")
                })?;
                Ok(Clauses::sequence(name))
            }
            Sort::Product(left, right) => {
                let parameters =
                    |name: &str| self.datatypes.sort(name).map(|data| data.params.as_slice());
                let left = sort_name_of(&sorts.find(left), &parameters).ok_or_else(|| {
                    format!("match reads {found}, and {found} is no declared sort")
                })?;
                let right = sort_name_of(&sorts.find(right), &parameters).ok_or_else(|| {
                    format!("match reads {found}, and {found} is no declared sort")
                })?;
                Ok(Clauses::product(left, right))
            }
            Sort::Opaque(name) => match self.datatype(name) {
                Some(data) => Ok(Clauses::declared(data)),
                None => Err(format!(
                    "match reads {found}, and {found} is no declared sort"
                )),
            },
            Sort::Applied(name, arguments) | Sort::Indexed(name, arguments, _) => {
                let Some(data) = self.datatype(name) else {
                    return Err(format!(
                        "match reads {found}, and {found} is no declared sort"
                    ));
                };
                let parameters =
                    |held: &str| self.datatypes.sort(held).map(|data| data.params.as_slice());
                let written: Vec<SortName> = arguments
                    .iter()
                    .enumerate()
                    .map(|(position, argument)| {
                        sort_name_of(argument, &parameters).unwrap_or_else(|| {
                            data.params
                                .get(position)
                                .cloned()
                                .map(SortName::Opaque)
                                .unwrap_or_else(|| SortName::Opaque(format!("_{position}")))
                        })
                    })
                    .collect();
                Ok(Clauses::declared(&crate::datatype::at(data, &written)))
            }
            _ => Err(format!(
                "match reads {found}, and {found} is no declared sort"
            )),
        }
    }

    /// The declaration a constructor term belongs to, and the clause that writes it.
    pub fn constructor(&self, name: &str) -> Option<(&Data, usize)> {
        self.datatypes.constructor(name)
    }

    /// Whether a name is a sort parameter of a declared sort: one a `data` line binds, or one a
    /// `carrier` line binds to the built-in sequence declaration's parameter.
    pub fn datatype_parameter(&self, name: &str) -> bool {
        self.datatypes.parameter(name) || self.bound.contains(name)
    }

    /// Record a definition by structural recursion: its signature, and the equations its arms state.
    /// The name is the one every other declaration is refused, since a name is one declaration.
    pub fn declare_function(&mut self, function: &Function) -> Result<(), String> {
        self.declare_function_with(function, &BTreeMap::new())
    }

    /// Record one definition beside the other definitions of its mutual block, so a call to one of
    /// them is checked as a recursive call that descends a field of the matched clause.
    pub fn declare_function_with(
        &mut self,
        function: &Function,
        peers: &BTreeMap<Name, Function>,
    ) -> Result<(), String> {
        let name = &function.name;
        if self.taken(name) {
            return Err(format!(
                "{name} is already a name, so it cannot be defined again"
            ));
        }
        let mut parameters = BTreeSet::new();
        for param in &function.params {
            if let Param::Value {
                sort: Some(sort), ..
            } = param
            {
                collect_parameters(
                    sort,
                    &self.datatypes,
                    &self.bound,
                    &self.carriers,
                    &mut parameters,
                );
            }
        }
        if let Some(result) = &function.result {
            collect_parameters(
                result,
                &self.datatypes,
                &self.bound,
                &self.carriers,
                &mut parameters,
            );
        }
        let parameters: Vec<Name> = parameters.into_iter().collect();
        self.functions
            .declare_with(function, &self.datatypes, &parameters, peers)
    }

    /// Record an inductively defined relation: its clauses and one introduction fact per clause.
    pub fn declare_relation(
        &mut self,
        relation: &Relation,
        sorts: &mut Sorts,
    ) -> Result<(), String> {
        let name = relation.name.clone();
        if self.taken(&name) {
            return Err(format!(
                "{name} is already a name, so it cannot be defined again"
            ));
        }
        // A clause names the fact a proof cites, so a name it already has is one name too many.
        for clause in &relation.clauses {
            let fact = format!("{name}_{}", clause.name);
            if self.taken(&fact) {
                return Err(format!(
                    "{fact} is already a name, and it is the name of {name}'s clause {}",
                    clause.name
                ));
            }
        }
        self.open_parameters(&relation.params);
        let declared = crate::relation::declare(relation, self, sorts);
        self.close_parameters();
        let declared = declared?;
        self.relations.accept(&name, declared);
        Ok(())
    }

    /// Record a mutual block of relations: every name and clause fact fresh, the shared relation
    /// parameters open while the clauses are read, and each relation in the block read together.
    pub fn declare_relation_group(
        &mut self,
        relations: &[Relation],
        sorts: &mut Sorts,
    ) -> Result<(), String> {
        if relations.is_empty() {
            return Ok(());
        }
        if relations.len() == 1 {
            return self.declare_relation(&relations[0], sorts);
        }
        let mut names = BTreeSet::new();
        let mut facts = BTreeSet::new();
        for relation in relations {
            let name = relation.name.clone();
            if !names.insert(name.clone()) || self.taken(&name) {
                return Err(format!(
                    "{name} is already a name, so it cannot be defined again"
                ));
            }
            for clause in &relation.clauses {
                let fact = format!("{name}_{}", clause.name);
                if !facts.insert(fact.clone()) || self.taken(&fact) {
                    return Err(format!(
                        "{fact} is already a name, and it is the name of {name}'s clause {}",
                        clause.name
                    ));
                }
            }
        }
        let mut parameters = Vec::new();
        for relation in relations {
            parameters.extend(
                relation
                    .params
                    .iter()
                    .filter(|param| matches!(param, Param::Predicate { .. }))
                    .cloned(),
            );
        }
        self.open_parameters(&parameters);
        let declared = crate::relation::declare_block(relations, self, sorts);
        self.close_parameters();
        let declared = declared?;
        let block: Vec<Name> = relations.iter().map(|held| held.name.clone()).collect();
        self.relations.accept_block(&block, declared);
        Ok(())
    }

    /// The relation parameters and columns a declared relation is read against.
    pub fn relation(&self, name: &str) -> Option<crate::relation::Shape<'_>> {
        self.relations.signature(name)
    }

    /// The relations a replay accepted, so a rule reads a clause of one without a copy of it.
    pub fn relations(&self) -> &crate::relation::Relations {
        &self.relations
    }

    /// The clauses a declared relation writes, and `None` for a name that declares none.
    pub fn relation_clauses(&self, name: &str) -> Option<usize> {
        self.relations.clauses(name)
    }

    /// Drop a definition an arm's sort then refused, so no later declaration reads a name nothing
    /// accepted.
    pub fn forget_function(&mut self, name: &str) {
        self.functions.forget(name);
    }

    /// The name a definition's arms are being unfolded under, or `None` when no definition is: a call
    /// to it is left for its equations and is no name this pass has to resolve.
    pub fn defining(&mut self, name: Option<&str>) {
        self.set_defining(name.map(str::to_owned), BTreeSet::new());
    }

    /// Leave the names of a mutual definition block for their equations while the block is read.
    pub fn defining_many(&mut self, names: impl IntoIterator<Item = Name>) {
        self.set_defining(None, names.into_iter().collect());
    }

    fn set_defining(&mut self, name: Option<Name>, group: BTreeSet<Name>) {
        self.defining = name;
        self.defining_group = group;
    }

    /// The statements in force: a lemma's premises and, at each step, the facts the proof holds
    /// there. A clause whose guard is a formula is decided by them.
    pub fn presume(&mut self, premises: &[Formula]) {
        self.premises = premises.to_vec();
    }

    /// The statements in force, so a caller that reads a term at the stable form can put them back.
    pub fn premises(&self) -> Vec<Formula> {
        self.premises.clone()
    }

    /// Forget the statements in force, so a declaration read next holds none of them.
    pub fn unpresume(&mut self) {
        self.premises.clear();
    }

    /// Whether an application of this name is one of the definition whose arms are being unfolded.
    fn is_defining(&self, name: &str) -> bool {
        self.defining.as_deref() == Some(name) || self.defining_group.contains(name)
    }

    /// The signature a definition by structural recursion was declared with, and `None` for a name
    /// that is not one.
    pub fn function(&self, name: &str) -> Option<&crate::function::Signature> {
        self.functions.signature(name)
    }

    /// The shape a name has when a recursion may descend on its value — a definition of one parameter
    /// at a declared sort into the integers whose arms are nonnegative sums of its own calls — `None`
    /// for a name that is no such definition, and the refusal for one whose arms are no size.
    pub fn size_shape(&self, name: &str) -> Option<Result<crate::function::SizeShape, String>> {
        self.functions.size_shape(name)
    }

    /// The definitions that state a `decreasing` measure, which Lean's equation theorems are the
    /// equations of.
    pub fn measured(&self) -> Vec<Name> {
        self.functions.measured()
    }

    /// The definitions that state a measure on the integer, whose equations are the integer's two
    /// clauses and so one theorem per clause.
    pub fn measured_on_integer(&self) -> Vec<Name> {
        self.functions.measured_on_integer()
    }

    /// Leave every measure's equations unwritten in the statements read from here on: the emitted
    /// text is the tree's written form, and Lean reads a reduced form through the theorems.
    pub fn stable(&mut self) {
        self.functions.stable();
    }

    /// Whether measure equations are left unwritten, so the keyword macros that name a definition
    /// keep their written form.
    pub fn is_stable(&self) -> bool {
        self.functions.is_stable()
    }

    /// Whether a keyword form in scope elaborates to a definition: the sequence operations and the
    /// five comprehension-defined set formers.
    pub fn notated(&self) -> bool {
        self.function("Length").is_some()
            || self.function("Nth").is_some()
            || self.function("Append").is_some()
            || self.function("Repeat").is_some()
            || SET_FORMERS.iter().any(|name| self.defines(name))
    }

    /// The set constant a declaration's own name applied to its parameters is: `Tree(A)` names the
    /// set `Tree`, since a parameter is the set its elements belong to and not a type of its own. A
    /// declaration takes its own parameters, in the order it writes them.
    fn applied_set(&self, data: &Data, args: &[Term]) -> Result<Name, String> {
        if args.len() != data.params.len() {
            return Err(format!(
                "{} is applied to {} argument(s), and it takes {}",
                data.name,
                args.len(),
                data.params.len()
            ));
        }
        for (argument, param) in args.iter().zip(&data.params) {
            let unfolded = self.unfold_term(argument)?;
            if !self.applied_sort_argument(&unfolded) {
                return Err(format!(
                    "{} is applied to `{argument}`, and its sort parameter {param} takes a sort",
                    data.name
                ));
            }
        }
        Ok(data.name.clone())
    }

    /// Whether a term is a sort argument of a set constant: a built-in sort constant, a declared
    /// carrier or sort parameter, a sort former, or a declared sort at its arguments.
    fn applied_sort_argument(&self, term: &Term) -> bool {
        match term {
            Term::Ints | Term::Rats | Term::Reals | Term::Complexes | Term::Any => true,
            Term::Var(name) | Term::Opaque(name) => {
                ast::sort::named(name).is_some()
                    || self.datatypes.parameter(name)
                    || self.carriers.contains(name)
                    || self.datatypes.declares(name)
            }
            Term::Seq(_) => true,
            Term::Power(inner) | Term::Universe(inner) => self.applied_sort_argument(inner),
            Term::Call(name, args) => {
                self.datatype(name)
                    .is_some_and(|data| args.len() == data.params.len() + data.term_arity())
                    || self.quotient(name).is_some_and(|info| {
                        args.len() == info.params.len() + info.value_params.len()
                    })
            }
            _ => false,
        }
    }

    /// The signature a predicate was declared with, and `None` for a name that is not one.
    pub fn predicate(&self, name: &str) -> Option<&[Sort]> {
        self.predicates.get(name).map(Vec::as_slice)
    }

    /// The sort parameters a predicate's signature mentions, in the order it names them.
    pub fn predicate_parameters(&self, name: &str) -> Option<&[Name]> {
        self.predicate_parameters.get(name).map(Vec::as_slice)
    }

    /// The sort parameters a set of written sorts mentions: the carriers a declaration binds that
    /// they name. One reading, so a lemma, a symbol, a predicate and a relation instantiate the same.
    pub fn sort_parameters<'a>(&self, sorts: impl IntoIterator<Item = &'a SortName>) -> Vec<Name> {
        let mut parameters = BTreeSet::new();
        for sort in sorts {
            collect_parameters(
                sort,
                &self.datatypes,
                &self.bound,
                &self.carriers,
                &mut parameters,
            );
        }
        parameters.into_iter().collect()
    }

    /// A lemma's predicate parameters become names an application may use, for as long as that
    /// lemma's statements and proof are checked.
    pub fn open_parameters(&mut self, params: &[Param]) {
        let table = params
            .iter()
            .filter_map(|param| match param {
                Param::Predicate { name, arity } => Some((name.clone(), *arity)),
                Param::Value { .. } => None,
            })
            .collect();
        self.parameters.push(table);
    }

    pub fn close_parameters(&mut self) {
        self.parameters.pop();
    }

    /// The arity a lemma's predicate parameter takes, and `None` for a name that is not one.
    pub fn parameter(&self, name: &str) -> Option<usize> {
        self.parameters
            .iter()
            .rev()
            .find_map(|table| table.get(name).copied())
    }

    /// The signature a symbol was declared with, and `None` for a name that is not one.
    pub fn symbol(&self, name: &str) -> Option<&SymbolSignature> {
        self.symbols.get(name)
    }

    pub fn is_symbol(&self, name: &str) -> bool {
        self.symbols.contains_key(name)
    }

    /// Whether an application of this name is a term: a `symbol`'s is its own, and a `def`'s is the
    /// kind its body has. A name is one declaration, so no name is a term and a statement at once.
    pub fn applies_to_a_term(&self, name: &str) -> bool {
        self.is_symbol(name)
            || self.functions.contains(name)
            || self.quotient_of_map(name).is_some()
            || self.quotient_of_rep(name).is_some()
            || self.constructor(name).is_some()
            || matches!(self.def(name), Some(def) if matches!(def.body, Body::Term(_)))
    }

    /// The term a value is, when a name settles the reading: a bare name is one, and an application's
    /// is its declaration's, so `t = Node(l, x, r)` and the `Node(l, x, r)` of a term position are
    /// one term. `None` is the statement the parser read, which a value parameter refuses.
    pub fn value_as_term(&self, value: &Value) -> Option<Term> {
        match value {
            Value::Term(term) => Some(term.clone()),
            Value::Formula(Formula::Atom(Atom::Call(name, args))) if args.is_empty() => {
                Some(Term::Var(name.clone()))
            }
            Value::Formula(Formula::Atom(Atom::Call(name, args))) => self
                .applies_to_a_term(name)
                .then(|| Term::Call(name.clone(), args.clone())),
            Value::Formula(_) => None,
        }
    }

    /// The body the name's application spells, read as the declaration it names: the parser reads a
    /// body formula-first, so an application of a name that denotes a term is re-read as that term.
    pub fn read_as_declared(&self, body: &Body) -> Body {
        let Body::Formula(Formula::Atom(Atom::Call(name, args))) = body else {
            return body.clone();
        };
        if !self.applies_to_a_term(name) {
            return body.clone();
        }
        Body::Term(Term::Call(name.clone(), args.clone()))
    }

    /// A definition's body, kept as written so a use unfolds it at the arguments it is applied to:
    /// normalizing a body at its formal parameters would commit a macro over them to one expansion
    /// that the arguments may not take.
    fn resolve_body(&self, def: &Def) -> Result<Body, String> {
        Ok(match self.read_as_declared(&def.body) {
            Body::Formula(body) => {
                if crate::subst::mentions(&body, &def.name) {
                    return Err(format!("def {} mentions itself", def.name));
                }
                Body::Formula(body)
            }
            Body::Term(body) => {
                if crate::subst::term_names(&body).contains(&def.name) {
                    return Err(format!("def {} mentions itself", def.name));
                }
                Body::Term(body)
            }
        })
    }

    pub fn open_scope(&mut self) {
        self.scoped.push(BTreeMap::new());
    }

    pub fn close_scope(&mut self) {
        self.scoped.pop();
    }

    /// Every lemma becomes citable before any proof is checked, so a use site may come first.
    pub fn register_lemma(&mut self, lemma: &Lemma) -> Result<(), String> {
        if self.lemmas.contains_key(&lemma.name) {
            return Err(format!("{} is declared twice", lemma.name));
        }
        if self.taken(&lemma.name) {
            return Err(format!(
                "{} is already a name, so it cannot be declared as a lemma",
                lemma.name
            ));
        }
        let parameters =
            self.sort_parameters(lemma.params.iter().filter_map(|param| match param {
                Param::Value { sort, .. } => sort.as_ref(),
                Param::Predicate { .. } => None,
            }));
        self.lemmas.insert(
            lemma.name.clone(),
            Signature {
                params: lemma.params.clone(),
                given: lemma
                    .given
                    .iter()
                    .map(|given| given.formula.clone())
                    .collect(),
                prove: lemma.prove.clone(),
                parameters,
            },
        );
        Ok(())
    }

    pub fn defines(&self, name: &str) -> bool {
        self.defs.contains_key(name)
            || self
                .scoped
                .iter()
                .rev()
                .any(|scope| scope.contains_key(name))
    }

    /// Whether the tree already declares `name`: a definition, a declared sort — a carrier, or a
    /// declaration's own name and parameter — or one of a declared sort's constructors. A schema
    /// argument reads such a name as a term it names, never as a hole.
    pub fn declares(&self, name: &str) -> bool {
        self.defines(name)
            || self.carriers.contains(name)
            || self.quotient_of_map(name).is_some()
            || self.quotient_of_rep(name).is_some()
            || self.functions.contains(name)
            || self.relations.contains(name)
            || self.datatypes.declares(name)
            || self.datatypes.parameter(name)
    }

    fn def(&self, name: &str) -> Option<&Def> {
        self.scoped
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .or_else(|| self.defs.get(name))
    }

    pub fn lemma(&self, name: &str) -> Option<&Signature> {
        self.lemmas.get(name).or_else(|| self.relations.fact(name))
    }

    /// A definition's body with its parameters replaced by the arguments given.
    fn unfold(&self, name: &str, args: &[Term], body: &Body) -> Result<Body, String> {
        let Some(def) = self.def(name) else {
            return Err(format!("{name} is not defined"));
        };
        if def.params.len() != args.len() {
            return Err(format!(
                "def {name} takes {} arguments, not {}",
                def.params.len(),
                args.len()
            ));
        }
        let mut formals: Vec<(&str, &Term)> = Vec::new();
        let mut relations: Vec<(&str, Name)> = Vec::new();
        for (param, arg) in def.params.iter().zip(args) {
            match param {
                Param::Value { name: variable, .. } => {
                    formals.push((variable.as_str(), arg));
                }
                Param::Predicate { name: variable, .. } => {
                    let Term::Var(relation) = arg else {
                        return Err(format!(
                            "def {name} takes a relation for {variable}, and `{arg}` is no relation's name"
                        ));
                    };
                    relations.push((variable.as_str(), relation.clone()));
                }
            }
        }
        let mut fresh = Fresh::default();
        match body {
            Body::Formula(formula) => {
                let params: Vec<(&str, Instantiation)> = formals
                    .iter()
                    .map(|(variable, arg)| (*variable, Instantiation::Value((*arg).clone())))
                    .collect();
                let mut held = instantiate(formula, &params, &mut fresh)?;
                for (formal, relation) in &relations {
                    held = crate::subst::substitute_relation_formula(&held, formal, relation);
                }
                Ok(Body::Formula(held))
            }
            Body::Term(term) => {
                let mut held = instantiate_term(term, &formals, &mut fresh)?;
                for (formal, relation) in &relations {
                    held = crate::subst::substitute_relation_term(&held, formal, relation);
                }
                Ok(Body::Term(held))
            }
        }
    }

    /// Unfold every definition and reduce every sequence operation, so a statement never compares
    /// a macro against its body and a sequence law is the identity it reduces to.
    pub fn normalize(&self, formula: &Formula) -> Result<Formula, String> {
        self.normalize_with(formula, true, &self.premises)
    }

    /// Unfold every definition but leave the sequence operations unreduced. The sort gate reads
    /// this, so the `Seq Rat` argument of `product(cons(1/3, nil))` is still visible and refused:
    /// the reduction to `1/3 * 1` sorts as a `Rat`, and the refusal would be lost.
    pub fn normalize_shallow(&self, formula: &Formula) -> Result<Formula, String> {
        self.normalize_with(formula, false, &self.premises)
    }

    fn normalize_with(
        &self,
        formula: &Formula,
        reduce: bool,
        premises: &[Formula],
    ) -> Result<Formula, String> {
        let normalized = self.normalize_unreduced(formula, reduce, premises)?;
        self.functions.rewrite_formula(&normalized, premises)
    }

    fn normalize_unreduced(
        &self,
        formula: &Formula,
        reduce: bool,
        premises: &[Formula],
    ) -> Result<Formula, String> {
        match formula {
            Formula::Atom(Atom::Call(name, args)) => {
                let Some(def) = self.def(name) else {
                    return Ok(Formula::Atom(Atom::Call(
                        name.clone(),
                        args.iter()
                            .map(|arg| self.normalize_term_at(arg, reduce, premises))
                            .collect::<Result<_, _>>()?,
                    )));
                };
                let Body::Formula(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a set, not a statement"));
                };
                self.normalize_with(&body, reduce, premises)
            }
            Formula::Atom(atom) => Ok(Formula::Atom(self.normalize_atom(atom, reduce, premises)?)),
            Formula::Not(inner) => Ok(Formula::Not(
                self.normalize_unreduced(inner, reduce, premises)?.boxed(),
            )),
            Formula::And(a, b) => Ok(Formula::And(
                self.normalize_unreduced(a, reduce, premises)?.boxed(),
                self.normalize_unreduced(b, reduce, premises)?.boxed(),
            )),
            Formula::Or(a, b) => Ok(Formula::Or(
                self.normalize_unreduced(a, reduce, premises)?.boxed(),
                self.normalize_unreduced(b, reduce, premises)?.boxed(),
            )),
            Formula::Imply(a, b) => Ok(Formula::Imply(
                self.normalize_unreduced(a, reduce, premises)?.boxed(),
                self.normalize_unreduced(b, reduce, premises)?.boxed(),
            )),
            Formula::All(bind) => Ok(Formula::All(self.normalize_bind(bind, reduce, premises)?)),
            Formula::Some(bind) => Ok(Formula::Some(self.normalize_bind(bind, reduce, premises)?)),
            Formula::Let(bind) => {
                if reduce {
                    let value = self.normalize_term_at(&bind.value, reduce, premises)?;
                    let expanded = crate::subst::expand_formula_let(
                        &bind.pattern,
                        &value,
                        &bind.body,
                        &mut Fresh::default(),
                    );
                    self.normalize_unreduced(&expanded, reduce, premises)
                } else {
                    let mut narrowed = premises.to_vec();
                    for binder in bind.pattern.binders() {
                        narrowed = crate::function::scoped(&narrowed, &binder).to_vec();
                    }
                    Ok(Formula::Let(Box::new(FormulaLet {
                        pattern: bind.pattern.clone(),
                        value: self
                            .normalize_term_at(&bind.value, reduce, premises)?
                            .boxed(),
                        body: self
                            .normalize_unreduced(&bind.body, reduce, &narrowed)?
                            .boxed(),
                    })))
                }
            }
        }
    }

    fn normalize_bind(
        &self,
        bind: &Bind,
        reduce: bool,
        premises: &[Formula],
    ) -> Result<Bind, String> {
        // A premise that names the bound variable is about another one, so the body reads without it.
        Ok(Bind {
            var: bind.var.clone(),
            set: self.normalize_term_at(&bind.set, reduce, premises)?,
            body: self
                .normalize_unreduced(
                    &bind.body,
                    reduce,
                    &crate::function::scoped(premises, &bind.var),
                )?
                .boxed(),
        })
    }

    fn normalize_atom(
        &self,
        atom: &Atom,
        reduce: bool,
        premises: &[Formula],
    ) -> Result<Atom, String> {
        Ok(match atom {
            Atom::Eq(a, b) => Atom::Eq(
                self.normalize_term_at(a, reduce, premises)?,
                self.normalize_term_at(b, reduce, premises)?,
            ),
            Atom::Lt(a, b) => Atom::Lt(
                self.normalize_term_at(a, reduce, premises)?,
                self.normalize_term_at(b, reduce, premises)?,
            ),
            Atom::In(a, b) => Atom::In(
                self.normalize_term_at(a, reduce, premises)?,
                self.normalize_term_at(b, reduce, premises)?,
            ),
            Atom::Call(name, args) => Atom::Call(
                name.clone(),
                args.iter()
                    .map(|arg| self.normalize_term_at(arg, reduce, premises))
                    .collect::<Result<_, _>>()?,
            ),
            Atom::Falsum => Atom::Falsum,
        })
    }

    /// An index term with the definitions it calls reduced: an index arithmetic function such as
    /// `Add` is a definition, so `Add(Nat_succ(k), n)` and `Nat_succ(Add(k, n))` are one index.
    pub fn normalize_index_term(&self, term: &Term) -> Term {
        if mentions_definition(self, term) {
            self.normalize_term(term).unwrap_or_else(|_| term.clone())
        } else {
            term.clone()
        }
    }

    /// The sort with every indexed-family index term refined by the open arm and then normalized by
    /// `normalize_index_term`.
    pub fn normalize_sort_indices(&self, sorts: &Sorts, sort: &Sort) -> Sort {
        match sort {
            Sort::Applied(name, arguments) => Sort::Applied(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| self.normalize_sort_indices(sorts, argument))
                    .collect(),
            ),
            Sort::Indexed(name, arguments, terms) => Sort::Indexed(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| self.normalize_sort_indices(sorts, argument))
                    .collect(),
                terms
                    .iter()
                    .map(|term| self.normalize_index_term(&sorts.refine_index(term)))
                    .collect(),
            ),
            Sort::Set(inner) => Sort::Set(Box::new(self.normalize_sort_indices(sorts, inner))),
            Sort::Seq(inner) => Sort::Seq(Box::new(self.normalize_sort_indices(sorts, inner))),
            Sort::Product(left, right) => Sort::Product(
                Box::new(self.normalize_sort_indices(sorts, left)),
                Box::new(self.normalize_sort_indices(sorts, right)),
            ),
            other => other.clone(),
        }
    }

    /// Unfold every definition and reduce every sequence operation.
    pub fn normalize_term(&self, term: &Term) -> Result<Term, String> {
        self.normalize_term_with(term, true)
    }

    /// Unfold every definition but leave the sequence operations unreduced.
    pub fn normalize_term_shallow(&self, term: &Term) -> Result<Term, String> {
        self.normalize_term_with(term, false)
    }

    fn normalize_term_with(&self, term: &Term, reduce: bool) -> Result<Term, String> {
        self.normalize_term_at(term, reduce, &self.premises)
    }

    fn normalize_term_at(
        &self,
        term: &Term,
        reduce: bool,
        premises: &[Formula],
    ) -> Result<Term, String> {
        let shorthand = if reduce {
            crate::notations::shorthand_term(term, self)
        } else {
            term.clone()
        };
        let unfolded = self.unfold_term(&shorthand)?;
        let mut rewritten = self.functions.rewrite(&unfolded, premises)?;
        if reduce {
            let again = crate::notations::shorthand_term(&rewritten, self);
            let unfolded = self.unfold_term(&again)?;
            rewritten = self.functions.rewrite(&unfolded, premises)?;
        }
        let reduced = if reduce {
            let step = |scrutinee: &Term, arms: &[MatchArm]| self.match_step(scrutinee, arms);
            let reduced = crate::reduce::term_with(&rewritten, &step);
            let guarded = crate::reduce::repeat_guarded(&reduced, premises);
            crate::reduce::term_with(&guarded, &step)
        } else {
            rewritten
        };
        // A reduction the sequence operators make may expose a constructor at a definition's matched
        // parameter, so the equations are read once more on what the pass left.
        let left = self.functions.rewrite(&reduced, premises)?;
        if reduce {
            let again = crate::notations::shorthand_term(&left, self);
            let unfolded = self.unfold_term(&again)?;
            self.functions.rewrite(&unfolded, premises)
        } else {
            Ok(left)
        }
    }

    /// Whether a term is a sort's own set constant, so `Set(sort)` and the bare sort are one form: a
    /// row, carrier, sequence, or indexed family at its declaration's parameters and index; a set
    /// former over another set (`power_set`, `pair_set`, `s_union`) keeps its universe spelling.
    pub(crate) fn is_set_constant_term(&self, term: &Term) -> bool {
        match term {
            Term::Ints
            | Term::Rats
            | Term::Reals
            | Term::Complexes
            | Term::Any
            | Term::Opaque(_)
            | Term::Seq(_) => true,
            Term::Call(name, args) => {
                self.datatype(name)
                    .is_some_and(|data| args.len() == data.params.len() + data.term_arity())
                    || self.quotient(name).is_some_and(|info| {
                        args.len() == info.params.len() + info.value_params.len()
                    })
            }
            _ => false,
        }
    }

    /// Unfold every definition in a term, leaving the sequence operations to `reduce`.
    fn unfold_term(&self, term: &Term) -> Result<Term, String> {
        Ok(match term {
            Term::Var(name) => match self.def(name) {
                Some(def) => {
                    let Body::Term(body) = self.unfold(name, &[], &def.body.clone())? else {
                        return Err(format!("{name} is a statement, not a set"));
                    };
                    self.unfold_term(&body)?
                }
                None if self.is_symbol(name) => Term::Apply(name.clone(), Vec::new()),
                None if self.is_carrier(name) => Term::Opaque(name.clone()),
                None => Term::Var(name.clone()),
            },
            Term::Call(name, args) => {
                if let Some(data) = self.datatype(name) {
                    if data.parameterised() {
                        let expected = data.params.len() + data.term_arity();
                        if args.len() != expected {
                            return Err(format!(
                                "{name} is applied to {} argument(s), and it takes {expected}",
                                args.len()
                            ));
                        }
                        self.applied_set(data, &args[..data.params.len()])?;
                        return Ok(Term::Call(
                            name.clone(),
                            args.iter()
                                .map(|arg| self.unfold_term(arg))
                                .collect::<Result<_, _>>()?,
                        ));
                    }
                    if args.len() != data.params.len() {
                        return Err(format!(
                            "{name} is applied to {} argument(s), and it takes {}",
                            args.len(),
                            data.params.len()
                        ));
                    }
                    let unfolded: Vec<Term> = args
                        .iter()
                        .map(|arg| self.unfold_term(arg))
                        .collect::<Result<_, _>>()?;
                    let own = unfolded
                        .iter()
                        .zip(&data.params)
                        .all(|(argument, param)| argument == &Term::Opaque(param.clone()));
                    if own {
                        return Ok(Term::Opaque(name.clone()));
                    }
                    return Ok(Term::Call(name.clone(), unfolded));
                }
                if self.quotient_of_map(name).is_some() || self.quotient_of_rep(name).is_some() {
                    return Ok(Term::Call(
                        name.clone(),
                        args.iter()
                            .map(|arg| self.unfold_term(arg))
                            .collect::<Result<_, _>>()?,
                    ));
                }
                if let Some(quotient) = self.quotient(name) {
                    let total = quotient.params.len() + quotient.value_params.len();
                    if args.len() != total {
                        return Err(format!(
                            "{name} is applied to {} argument(s), and it takes {}",
                            args.len(),
                            total
                        ));
                    }
                    return Ok(Term::Call(
                        name.clone(),
                        args.iter()
                            .map(|arg| self.unfold_term(arg))
                            .collect::<Result<_, _>>()?,
                    ));
                }
                if self.functions.contains(name) || self.is_defining(name) {
                    return Ok(Term::Call(
                        name.clone(),
                        args.iter()
                            .map(|arg| self.unfold_term(arg))
                            .collect::<Result<_, _>>()?,
                    ));
                }
                let Some(def) = self.def(name) else {
                    if self.constructor(name).is_some() {
                        return Ok(Term::Call(
                            name.clone(),
                            args.iter()
                                .map(|arg| self.unfold_term(arg))
                                .collect::<Result<_, _>>()?,
                        ));
                    }
                    if self.is_symbol(name) {
                        return Ok(Term::Apply(
                            name.clone(),
                            args.iter()
                                .map(|arg| self.unfold_term(arg))
                                .collect::<Result<_, _>>()?,
                        ));
                    }
                    return Err(format!("{name} is not a set"));
                };
                let Body::Term(body) = self.unfold(name, args, &def.body.clone())? else {
                    return Err(format!("{name} is a statement, not a set"));
                };
                self.unfold_term(&body)?
            }
            Term::Apply(name, args) => Term::Apply(
                name.clone(),
                args.iter()
                    .map(|arg| self.unfold_term(arg))
                    .collect::<Result<_, _>>()?,
            ),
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
            Term::Add(a, b) => {
                Term::Add(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Sub(a, b) => {
                Term::Sub(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Mul(a, b) => {
                Term::Mul(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Union(a, b) => {
                Term::Union(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Inter(a, b) => {
                Term::Inter(self.unfold_term(a)?.boxed(), self.unfold_term(b)?.boxed())
            }
            Term::Power(inner) => Term::Power(self.unfold_term(inner)?.boxed()),
            Term::Universe(inner) => {
                let written = canonical_witness(inner);
                let unfolded = self.unfold_term(&written)?;
                if self.is_set_constant_term(&unfolded) {
                    unfolded
                } else {
                    Term::Universe(canonical_witness(&unfolded).boxed())
                }
            }
            Term::SUnion(inner) => Term::SUnion(self.unfold_term(inner)?.boxed()),
            Term::PairSet(left, right) => Term::PairSet(
                self.unfold_term(left)?.boxed(),
                self.unfold_term(right)?.boxed(),
            ),
            Term::Pair(left, right) => Term::Pair(
                self.unfold_term(left)?.boxed(),
                self.unfold_term(right)?.boxed(),
            ),
            Term::Comprehend(bind) => Term::Comprehend(Box::new(self.unfold_bind(bind)?)),
            Term::Seq(sort) => Term::Seq(sort.clone()),
            Term::Nil => Term::Nil,
            Term::Cons(head, tail) => Term::Cons(
                self.unfold_term(head)?.boxed(),
                self.unfold_term(tail)?.boxed(),
            ),
            Term::Product(inner) => Term::Product(self.unfold_term(inner)?.boxed()),
            Term::Length(inner) => Term::Length(self.unfold_term(inner)?.boxed()),
            Term::Nth(list, index, fallback) => Term::Nth(
                self.unfold_term(list)?.boxed(),
                self.unfold_term(index)?.boxed(),
                self.unfold_term(fallback)?.boxed(),
            ),
            Term::Append(left, right) => Term::Append(
                self.unfold_term(left)?.boxed(),
                self.unfold_term(right)?.boxed(),
            ),
            Term::Repeat(head, count) => Term::Repeat(
                self.unfold_term(head)?.boxed(),
                self.unfold_term(count)?.boxed(),
            ),
            Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
                self.unfold_term(carrier)?.boxed(),
                self.unfold_term(op)?.boxed(),
                self.unfold_term(identity)?.boxed(),
                self.unfold_term(sequence)?.boxed(),
            ),
            Term::Powers(carrier, op, identity, head, count) => Term::Powers(
                self.unfold_term(carrier)?.boxed(),
                self.unfold_term(op)?.boxed(),
                self.unfold_term(identity)?.boxed(),
                self.unfold_term(head)?.boxed(),
                self.unfold_term(count)?.boxed(),
            ),
            Term::OfFn(count, index) => Term::OfFn(
                self.unfold_term(count)?.boxed(),
                Box::new(TBind {
                    var: index.var.clone(),
                    body: self.unfold_term(&index.body)?.boxed(),
                }),
            ),
            Term::Filter(sequence, entry) => Term::Filter(
                self.unfold_term(sequence)?.boxed(),
                Box::new(FBind {
                    var: entry.var.clone(),
                    body: self
                        .normalize_with(
                            &entry.body,
                            false,
                            &crate::function::scoped(&self.premises, &entry.var),
                        )?
                        .boxed(),
                }),
            ),
            Term::The(described, fallback) => Term::The(
                Box::new(FBind {
                    var: described.var.clone(),
                    body: self
                        .normalize_with(
                            &described.body,
                            false,
                            &crate::function::scoped(&self.premises, &described.var),
                        )?
                        .boxed(),
                }),
                self.unfold_term(fallback)?.boxed(),
            ),
            Term::Cond(condition, first, second) => Term::Cond(
                Box::new(self.normalize_with(condition, false, &self.premises)?),
                self.unfold_term(first)?.boxed(),
                self.unfold_term(second)?.boxed(),
            ),
            Term::Fold(sequence, identity, bind) => {
                let premises = crate::function::scoped(
                    &crate::function::scoped(&self.premises, &bind.entry),
                    &bind.acc,
                );
                Term::Fold(
                    self.unfold_term(sequence)?.boxed(),
                    self.unfold_term(identity)?.boxed(),
                    Box::new(FoldBind {
                        entry: bind.entry.clone(),
                        acc: bind.acc.clone(),
                        body: self
                            .normalize_term_at(&bind.body, false, &premises)?
                            .boxed(),
                    }),
                )
            }
            Term::Match(scrutinee, arms) => {
                let mut rebuilt = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut premises: Vec<Formula> = self.premises.clone();
                    for binder in &arm.binders {
                        premises = crate::function::scoped(&premises, binder).to_vec();
                    }
                    rebuilt.push(MatchArm {
                        constructor: arm.constructor.clone(),
                        patterns: arm.patterns.clone(),
                        binders: arm.binders.clone(),
                        term: self.normalize_term_at(&arm.term, false, &premises)?.boxed(),
                    });
                }
                Term::Match(self.unfold_term(scrutinee)?.boxed(), rebuilt)
            }
            Term::Let(bind) => {
                let mut narrowed = self.premises.clone();
                for binder in bind.pattern.binders() {
                    narrowed = crate::function::scoped(&narrowed, &binder).to_vec();
                }
                Term::Let(Box::new(TermLet {
                    pattern: bind.pattern.clone(),
                    value: self.unfold_term(&bind.value)?.boxed(),
                    body: self
                        .normalize_term_at(&bind.body, false, &narrowed)?
                        .boxed(),
                }))
            }
            Term::Absurd => Term::Absurd,
        })
    }

    /// One `match` term's equation: a constructor at the scrutinee picks its arm and substitutes the
    /// fields for the arm's binders. No other scrutinee reduces.
    fn match_step(&self, scrutinee: &Term, arms: &[MatchArm]) -> Option<Term> {
        let (clauses, clause, fields) = match scrutinee {
            Term::Nil => (
                Clauses::sequence(SortName::Any),
                "nil".to_owned(),
                Vec::new(),
            ),
            Term::Cons(head, tail) => (
                Clauses::sequence(SortName::Any),
                "cons".to_owned(),
                vec![(**head).clone(), (**tail).clone()],
            ),
            Term::Pair(left, right) => (
                Clauses::product(SortName::Any, SortName::Any),
                "pair".to_owned(),
                vec![(**left).clone(), (**right).clone()],
            ),
            Term::Var(name) | Term::Call(name, _) if self.constructor(name).is_some() => {
                let (data, index) = self.constructor(name)?;
                (
                    Clauses::declared(data),
                    data.constructors[index].name.clone(),
                    match scrutinee {
                        Term::Call(_, args) => args.clone(),
                        _ => Vec::new(),
                    },
                )
            }
            _ => return None,
        };
        for arm in arms.iter().filter(|arm| arm.constructor == clause) {
            let (matched, leaf_values) = crate::env::pattern::match_arm_values(
                self.datatypes(),
                &clauses,
                &arm.constructor,
                &arm.patterns,
                &fields,
            );
            match matched {
                crate::env::pattern::Matched::No => continue,
                crate::env::pattern::Matched::Unknown => return None,
                crate::env::pattern::Matched::Yes => {
                    let bindings: Vec<(&str, &Term)> = arm
                        .binders
                        .iter()
                        .map(String::as_str)
                        .zip(leaf_values.iter())
                        .collect();
                    return instantiate_term(&arm.term, &bindings, &mut Fresh::default()).ok();
                }
            }
        }
        None
    }

    /// Unfold every definition in a binder, leaving the sequence operations to `reduce`.
    fn unfold_bind(&self, bind: &Bind) -> Result<Bind, String> {
        Ok(Bind {
            var: bind.var.clone(),
            set: self.unfold_term(&bind.set)?,
            body: self
                .normalize_with(
                    &bind.body,
                    false,
                    &crate::function::scoped(&self.premises, &bind.var),
                )?
                .boxed(),
        })
    }
}

/// What an elaboration unified, as it walked: the sort of each term, and the sort a relation's
/// operand fills, with the names that sort is the sort of. A reader takes these rather than asking
/// again, because a second walk would mint a sort the first never met.
pub trait Recording {
    fn term(&mut self, term: &Term, sort: &Sort);
    fn relation(&mut self, atom: &Atom, sort: &Sort, reads: &BTreeSet<Name>);
    /// A `nil` at this sequence sort, with the names in scope where it stands, and whether a `cons`
    /// head writes the `[]` it is.
    fn nil(&mut self, _: &Sort, _: &Scope, _: Written) {}
}

/// An elaboration that records nothing: what the replay passes, since it never translates.
pub struct Quiet;

impl Recording for Quiet {
    fn term(&mut self, _: &Term, _: &Sort) {}
    fn relation(&mut self, _: &Atom, _: &Sort, _: &BTreeSet<Name>) {}
}

/// The sorts one declaration's elaboration gave, by the identity of the node it gave them to; a node
/// with no entry is a refusal, never a guessed sort.
#[derive(Default, Clone)]
pub struct Recorded {
    terms: BTreeMap<usize, Sort>,
    relations: BTreeMap<usize, Sort>,
    nils: Vec<(Sort, Scope, Written)>,
}

impl Recording for Recorded {
    fn term(&mut self, term: &Term, sort: &Sort) {
        self.terms.insert(address(term), sort.clone());
    }

    fn relation(&mut self, atom: &Atom, sort: &Sort, _: &BTreeSet<Name>) {
        self.relations.insert(address(atom), sort.clone());
    }

    fn nil(&mut self, sort: &Sort, scope: &Scope, written: Written) {
        self.nils.push((sort.clone(), scope.clone(), written));
    }
}

impl Recorded {
    /// The element sort each `nil` this elaboration read sits at, into the one instantiation the
    /// declaration's `nil`s are: a `nil` a later pass reduces away still fixes it.
    pub fn unite_nils(&self, sorts: &mut Sorts, nils: &mut Nils) {
        for (sequence, _, _) in &self.nils {
            if let Sort::Seq(element) = sorts.find(sequence) {
                nils.note(sorts, &element);
            }
        }
    }

    /// The same, and each `nil` with the names in scope at it, so the declaration asks for a type only
    /// for the `nil`s its last statement still writes.
    pub fn record_nils(&self, sorts: &mut Sorts, nils: &mut Nils) {
        for (sequence, scope, written) in &self.nils {
            nils.record(sorts, sequence, scope, *written);
        }
    }

    /// The sort the elaboration gave this term, resolved through the file's `Sorts`.
    pub fn term(&self, term: &Term, sorts: &mut Sorts) -> Option<Sort> {
        self.terms
            .get(&address(term))
            .map(|sort| sorts.settle(sort))
    }

    /// The sort the elaboration gave this relation's literal operand.
    pub fn relation(&self, atom: &Atom, sorts: &mut Sorts) -> Option<Sort> {
        self.relations
            .get(&address(atom))
            .map(|sort| sorts.settle(sort))
    }
}

fn address<T>(node: &T) -> usize {
    node as *const T as usize
}

/// The comparison whose operands a statement's sort is read from: whether it stands alone, under
/// `!`, or on either side of `||`. One reader of the shape, for the sort the emitter writes a
/// statement's goal at; the kernel reads every relation's sort instead, which is another question.
pub fn comparison(formula: &Formula) -> Option<&Atom> {
    match formula {
        Formula::Atom(atom @ (Atom::Eq(..) | Atom::Lt(..))) => Some(atom),
        Formula::Not(inner) => comparison(inner),
        Formula::Or(left, right) => comparison(left).or_else(|| comparison(right)),
        _ => None,
    }
}

/// The sort of a term: `+`, `-`, `*`, `=` and `<` embed a number into the wider number, and every
/// other shape unifies what it forces.
pub fn sort_of(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<Sort, String> {
    sort_of_shadowed(term, scope, env, sorts, recorded, &UNSHADOWED)
}

/// The set constant a term's own sort names, read from a copy of the sorts so the comparison mints
/// no sort the enclosing elaboration keeps.
pub fn sorted_constant(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &Sorts,
) -> Result<Option<Term>, String> {
    let mut sorts = sorts.clone();
    let mut recorded = Quiet;
    let sort = sort_of(term, scope, env, &mut sorts, &mut recorded)?;
    let sort = sorts.settle(&sort);
    let parameters = |name: &str| {
        env.datatypes()
            .sort(name)
            .map(|data| data.params.as_slice())
    };
    Ok(sort_name_of(&sort, &parameters).map(|name| ast::sort::constant(&name)))
}

/// A name no binder of the formula being elaborated holds.
const UNSHADOWED: BTreeSet<Name> = BTreeSet::new();

/// The names `shadow` plus the one a binder holds, since a binder's own name is not the enclosing
/// formula's to read under it.
fn beneath(shadow: &BTreeSet<Name>, var: &Name) -> BTreeSet<Name> {
    let mut deeper = shadow.clone();
    deeper.insert(var.clone());
    deeper
}

/// The scope a `let` pattern's binders give the body: each at its field's sort, after the name
/// checks a binder takes.
fn bind_let_scope(
    env: &Env,
    pattern: &Pattern,
    value_term: &Term,
    value_sort: &Sort,
    scope: &Scope,
    sorts: &mut Sorts,
    shadow: &BTreeSet<Name>,
) -> Result<(Scope, BTreeSet<Name>), String> {
    let bindings = env.let_pattern_bindings(value_sort, pattern, sorts)?;
    let mut inner = scope.clone();
    let mut deeper = shadow.clone();
    for (name, sort) in bindings {
        if let Some(reason) = crate::block::claimed(env, &name) {
            return Err(reason);
        }
        if scope.sort(&name).is_some() {
            return Err(format!("{name} is in scope, and cannot also be bound"));
        }
        let value = pattern
            .binder_term(value_term, &name)
            .unwrap_or_else(|| Term::Var(name.clone()));
        inner.bind_value(name.clone(), sort, value);
        deeper = beneath(&deeper, &name);
    }
    Ok((inner, deeper))
}

/// A scrutinee with every `let` abbreviation expanded and every variable bound to a `let` value
/// replaced by it, so a `match` reads the constructor head through the abbreviations.
fn resolve_scrutinee(term: &Term, scope: &Scope) -> Term {
    resolve_scrutinee_with(term, scope, &mut BTreeSet::new())
}

fn resolve_scrutinee_with(term: &Term, scope: &Scope, visiting: &mut BTreeSet<Name>) -> Term {
    let nested = |inner: &Term, visiting: &mut BTreeSet<Name>| {
        resolve_scrutinee_with(inner, scope, visiting)
    };
    match term {
        Term::Var(name) => {
            let Some(value) = scope.value(name) else {
                return term.clone();
            };
            if !visiting.insert(name.clone()) {
                return term.clone();
            }
            let resolved = resolve_scrutinee_with(value, scope, visiting);
            visiting.remove(name);
            resolved
        }
        Term::Add(a, b) => Term::Add(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Sub(a, b) => Term::Sub(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Mul(a, b) => Term::Mul(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Union(a, b) => Term::Union(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Inter(a, b) => Term::Inter(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Power(inner) => Term::Power(nested(inner, visiting).boxed()),
        Term::Universe(inner) => Term::Universe(nested(inner, visiting).boxed()),
        Term::SUnion(inner) => Term::SUnion(nested(inner, visiting).boxed()),
        Term::PairSet(a, b) => {
            Term::PairSet(nested(a, visiting).boxed(), nested(b, visiting).boxed())
        }
        Term::Pair(a, b) => Term::Pair(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Cons(a, b) => Term::Cons(nested(a, visiting).boxed(), nested(b, visiting).boxed()),
        Term::Nth(a, b, fallback) => Term::Nth(
            nested(a, visiting).boxed(),
            nested(b, visiting).boxed(),
            nested(fallback, visiting).boxed(),
        ),
        Term::Append(a, b) => {
            Term::Append(nested(a, visiting).boxed(), nested(b, visiting).boxed())
        }
        Term::Repeat(a, b) => {
            Term::Repeat(nested(a, visiting).boxed(), nested(b, visiting).boxed())
        }
        Term::Product(inner) => Term::Product(nested(inner, visiting).boxed()),
        Term::Length(inner) => Term::Length(nested(inner, visiting).boxed()),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter().map(|arg| nested(arg, visiting)).collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter().map(|arg| nested(arg, visiting)).collect(),
        ),
        Term::Gfold(a, b, c, d) => Term::Gfold(
            nested(a, visiting).boxed(),
            nested(b, visiting).boxed(),
            nested(c, visiting).boxed(),
            nested(d, visiting).boxed(),
        ),
        Term::Powers(a, b, c, d, e) => Term::Powers(
            nested(a, visiting).boxed(),
            nested(b, visiting).boxed(),
            nested(c, visiting).boxed(),
            nested(d, visiting).boxed(),
            nested(e, visiting).boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            nested(count, visiting).boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: nested(&index.body, visiting).boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            nested(sequence, visiting).boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: entry.body.clone(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: described.body.clone(),
            }),
            nested(fallback, visiting).boxed(),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            condition.clone(),
            nested(first, visiting).boxed(),
            nested(second, visiting).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            nested(sequence, visiting).boxed(),
            nested(identity, visiting).boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: nested(&bind.body, visiting).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            nested(scrutinee, visiting).boxed(),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: nested(&arm.term, visiting).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => {
            let value = nested(&bind.value, visiting);
            let body = nested(&bind.body, visiting);
            let expanded =
                crate::subst::expand_term_let(&bind.pattern, &value, &body, &mut Fresh::default());
            resolve_scrutinee_with(&expanded, scope, visiting)
        }
        Term::Seq(_) | Term::Nil | Term::Comprehend(_) => term.clone(),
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
        | Term::Absurd => term.clone(),
    }
}

impl Env {
    /// Each binder a `let` pattern introduces with its sort, refusing a wrong constructor or
    /// arity and a refutable pattern whose sort has another constructor.
    pub(crate) fn let_pattern_bindings(
        &self,
        value_sort: &Sort,
        pattern: &Pattern,
        sorts: &mut Sorts,
    ) -> Result<Vec<(Name, Sort)>, String> {
        let mut bindings = Vec::new();
        let mut seen = BTreeSet::new();
        match pattern {
            Pattern::Wild => {}
            Pattern::Name(name) => {
                seen.insert(name.clone());
                bindings.push((name.clone(), value_sort.clone()));
            }
            Pattern::Ctor(name, _) => {
                let clauses = self.match_clauses(value_sort, sorts).map_err(|_| {
                    format!(
                        "{name} is no constructor of {value_sort}, and a constructor pattern at \
                         {value_sort} is written for one"
                    )
                })?;
                let root = pattern.text();
                self.let_pattern_ctor(pattern, &clauses, &root, &mut bindings, &mut seen)?;
            }
        }
        Ok(bindings)
    }

    fn let_pattern_ctor(
        &self,
        pattern: &Pattern,
        clauses: &Clauses,
        root: &str,
        bindings: &mut Vec<(Name, Sort)>,
        seen: &mut BTreeSet<Name>,
    ) -> Result<(), String> {
        let Pattern::Ctor(name, fields) = pattern else {
            return Ok(());
        };
        let Some(index) = clauses.position(name) else {
            return Err(format!(
                "{name} is no constructor of {}, and a constructor pattern at {} is written for \
                 one",
                clauses.name(),
                clauses.name()
            ));
        };
        let clause = clauses.clause(index);
        if clause.fields.len() != fields.len() {
            return Err(format!(
                "{name} carries {} field(s), and this pattern writes {}",
                clause.fields.len(),
                fields.len()
            ));
        }
        if clauses.count() != 1 {
            let other = other_constructor(clauses, name);
            return Err(format!(
                "let pattern {root} on {} is refutable: another value takes {other}",
                clauses.name()
            ));
        }
        for (field, written) in clause.fields.iter().zip(fields) {
            self.let_field_pattern(written, &field.sort, root, bindings, seen)?;
        }
        Ok(())
    }

    fn let_field_pattern(
        &self,
        pattern: &Pattern,
        sort: &SortName,
        root: &str,
        bindings: &mut Vec<(Name, Sort)>,
        seen: &mut BTreeSet<Name>,
    ) -> Result<(), String> {
        match pattern {
            Pattern::Wild => Ok(()),
            Pattern::Name(name) => {
                if !seen.insert(name.clone()) {
                    return Err(format!(
                        "{name} is bound twice in the let pattern, and a binder is one name"
                    ));
                }
                bindings.push((name.clone(), self.sort_of_name(sort)));
                Ok(())
            }
            Pattern::Ctor(name, fields) => {
                let Some(clauses) = crate::env::pattern::clauses_of(self.datatypes(), sort) else {
                    return Err(format!(
                        "{name} is no constructor of {sort}, and a constructor pattern at {sort} \
                         is written for one"
                    ));
                };
                let Some(index) = clauses.position(name) else {
                    return Err(format!(
                        "{name} is no constructor of {sort}, and a constructor pattern at {sort} \
                         is written for one"
                    ));
                };
                let clause = clauses.clause(index);
                if clause.fields.len() != fields.len() {
                    return Err(format!(
                        "{name} carries {} field(s), and this pattern writes {}",
                        clause.fields.len(),
                        fields.len()
                    ));
                }
                if clauses.count() != 1 {
                    let other = other_constructor(&clauses, name);
                    return Err(format!(
                        "let pattern {root} on {sort} is refutable: another value takes {other}"
                    ));
                }
                for (field, written) in clause.fields.iter().zip(fields) {
                    self.let_field_pattern(written, &field.sort, root, bindings, seen)?;
                }
                Ok(())
            }
        }
    }
}

fn other_constructor(clauses: &Clauses, name: &str) -> String {
    (0..clauses.count())
        .find_map(|index| {
            let clause = clauses.clause(index);
            (clause.name != name).then_some(clause.name)
        })
        .unwrap_or_else(|| name.to_owned())
}

/// `sort_of` under the names the formula being elaborated binds, so the names an atom's sort is the
/// sort of leave out the ones a binder shadows.
fn sort_of_shadowed(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
    shadow: &BTreeSet<Name>,
) -> Result<Sort, String> {
    let sort = sort_of_unrecorded(term, scope, env, sorts, recorded, shadow)?;
    let sort = if sort_has_indexed(&sort) {
        let resolved = sorts.find(&sort);
        env.normalize_sort_indices(sorts, &resolved)
    } else {
        sort
    };
    recorded.term(term, &sort);
    Ok(sort)
}

/// Whether a sort names an indexed family anywhere inside it.
fn sort_has_indexed(sort: &Sort) -> bool {
    match sort {
        Sort::Indexed(..) => true,
        Sort::Applied(_, arguments) => arguments.iter().any(sort_has_indexed),
        Sort::Set(inner) | Sort::Seq(inner) => sort_has_indexed(inner),
        Sort::Product(left, right) => sort_has_indexed(left) || sort_has_indexed(right),
        _ => false,
    }
}

/// Replace each occurrence of an arm's pattern term in a sort by the scrutinee variable it refines:
/// the result-sort family an arm determines when the match is read as a dependent elimination.
fn generalize_sort(sort: &Sort, scrutinee: &Name, pattern: &Term) -> Sort {
    match sort {
        Sort::Applied(name, arguments) => Sort::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| generalize_sort(argument, scrutinee, pattern))
                .collect(),
        ),
        Sort::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| generalize_sort(argument, scrutinee, pattern))
                .collect(),
            terms
                .iter()
                .map(|term| generalize_term(term, scrutinee, pattern))
                .collect(),
        ),
        Sort::Set(inner) => Sort::Set(Box::new(generalize_sort(inner, scrutinee, pattern))),
        Sort::Seq(inner) => Sort::Seq(Box::new(generalize_sort(inner, scrutinee, pattern))),
        Sort::Product(left, right) => Sort::Product(
            Box::new(generalize_sort(left, scrutinee, pattern)),
            Box::new(generalize_sort(right, scrutinee, pattern)),
        ),
        other => other.clone(),
    }
}

fn generalize_term(term: &Term, scrutinee: &Name, pattern: &Term) -> Term {
    if crate::sort::index_equal(term, pattern) {
        return Term::Var(scrutinee.clone());
    }
    match term {
        Term::Add(a, b) => Term::Add(
            generalize_term(a, scrutinee, pattern).boxed(),
            generalize_term(b, scrutinee, pattern).boxed(),
        ),
        Term::Sub(a, b) => Term::Sub(
            generalize_term(a, scrutinee, pattern).boxed(),
            generalize_term(b, scrutinee, pattern).boxed(),
        ),
        Term::Mul(a, b) => Term::Mul(
            generalize_term(a, scrutinee, pattern).boxed(),
            generalize_term(b, scrutinee, pattern).boxed(),
        ),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| generalize_term(arg, scrutinee, pattern))
                .collect(),
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| generalize_term(arg, scrutinee, pattern))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// One arm binder's term substituted in a sort's indices, so an arm's result sort reads in the
/// enclosing scope after the arm's own binders are generalized away.
fn substitute_sort_var(sort: &Sort, hole: &str, to: &Term) -> Sort {
    match sort {
        Sort::Applied(name, arguments) => Sort::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort_var(argument, hole, to))
                .collect(),
        ),
        Sort::Indexed(name, arguments, terms) => Sort::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort_var(argument, hole, to))
                .collect(),
            terms
                .iter()
                .map(|term| {
                    crate::sort::normalize_index(&crate::sort::replace_index_var(term, hole, to))
                })
                .collect(),
        ),
        Sort::Set(inner) => Sort::Set(Box::new(substitute_sort_var(inner, hole, to))),
        Sort::Seq(inner) => Sort::Seq(Box::new(substitute_sort_var(inner, hole, to))),
        Sort::Product(left, right) => Sort::Product(
            Box::new(substitute_sort_var(left, hole, to)),
            Box::new(substitute_sort_var(right, hole, to)),
        ),
        other => other.clone(),
    }
}

fn sort_mentions(sort: &Sort, name: &str) -> bool {
    match sort {
        Sort::Applied(_, arguments) => arguments.iter().any(|a| sort_mentions(a, name)),
        Sort::Indexed(_, arguments, terms) => {
            arguments.iter().any(|a| sort_mentions(a, name))
                || terms.iter().any(|term| term_mentions(term, name))
        }
        Sort::Set(inner) | Sort::Seq(inner) => sort_mentions(inner, name),
        Sort::Product(left, right) => sort_mentions(left, name) || sort_mentions(right, name),
        _ => false,
    }
}

fn term_mentions(term: &Term, name: &str) -> bool {
    match term {
        Term::Var(held) => held == name,
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::PairSet(a, b)
        | Term::Pair(a, b) => term_mentions(a, name) || term_mentions(b, name),
        Term::Call(_, args) | Term::Apply(_, args) => {
            args.iter().any(|arg| term_mentions(arg, name))
        }
        _ => false,
    }
}

/// Bind the index variables a function's formal sort writes to the index terms the argument
/// supplies at them, so the result's index refers to the argument's index, not the formal's name.
fn bind_formal_index_terms(
    formal: &Sort,
    found: &Sort,
    env: &Env,
    sorts: &mut Sorts,
    bound: &mut BTreeMap<Name, Term>,
) -> Result<(), String> {
    match (formal, found) {
        (Sort::Set(left), Sort::Set(right)) | (Sort::Seq(left), Sort::Seq(right)) => {
            bind_formal_index_terms(left, right, env, sorts, bound)
        }
        (Sort::Product(left_a, left_b), Sort::Product(right_a, right_b)) => {
            bind_formal_index_terms(left_a, right_a, env, sorts, bound)?;
            bind_formal_index_terms(left_b, right_b, env, sorts, bound)
        }
        (Sort::Indexed(left_name, _, formal_terms), Sort::Indexed(right_name, _, actual_terms))
            if left_name == right_name && formal_terms.len() == actual_terms.len() =>
        {
            for (formal_term, actual_term) in formal_terms.iter().zip(actual_terms) {
                bind_index_term(formal_term, actual_term, env, sorts, bound)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn bind_index_term(
    formal: &Term,
    actual: &Term,
    env: &Env,
    sorts: &mut Sorts,
    bound: &mut BTreeMap<Name, Term>,
) -> Result<(), String> {
    match formal {
        Term::Var(name) if !sorts.is_meta(name) && env.constructor(name).is_none() => {
            let actual = sorts.resolve_term(actual);
            match bound.get(name) {
                Some(held) => sorts.unify_term(&sorts.resolve_term(held), &actual),
                None => {
                    bound.insert(name.clone(), actual);
                    Ok(())
                }
            }
        }
        Term::Call(left, left_args) => {
            if let Term::Call(right, right_args) = actual
                && left == right
                && left_args.len() == right_args.len()
            {
                for (a, b) in left_args.iter().zip(right_args) {
                    bind_index_term(a, b, env, sorts, bound)?;
                }
            }
            Ok(())
        }
        Term::Apply(left, left_args) => {
            if let Term::Apply(right, right_args) = actual
                && left == right
                && left_args.len() == right_args.len()
            {
                for (a, b) in left_args.iter().zip(right_args) {
                    bind_index_term(a, b, env, sorts, bound)?;
                }
            }
            Ok(())
        }
        Term::Add(..) | Term::Sub(..) | Term::Mul(..) => match (formal, actual) {
            (Term::Add(x, y), Term::Add(z, w))
            | (Term::Sub(x, y), Term::Sub(z, w))
            | (Term::Mul(x, y), Term::Mul(z, w)) => {
                bind_index_term(x, z, env, sorts, bound)?;
                bind_index_term(y, w, env, sorts, bound)
            }
            _ => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Whether an index term names a definition the kernel can unfold.
fn mentions_definition(env: &Env, term: &Term) -> bool {
    match term {
        Term::Var(name) => env.def(name).is_some(),
        Term::Call(name, args) | Term::Apply(name, args) => {
            env.def(name).is_some()
                || env.function(name).is_some()
                || args
                    .iter()
                    .any(|argument| mentions_definition(env, argument))
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            mentions_definition(env, a) || mentions_definition(env, b)
        }
        Term::Int(_) => false,
        _ => true,
    }
}

/// An application of a symbol or a definition, read against the signature it was declared with: every
/// argument at the sort the signature gives it, and the result the whole application has.
#[allow(clippy::too_many_arguments)]
fn applied(
    what: &str,
    name: &str,
    signature: &SymbolSignature,
    args: &[Term],
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
    shadow: &BTreeSet<Name>,
) -> Result<Sort, String> {
    if signature.arguments.len() != args.len() {
        return Err(format!(
            "{what} {name} takes {} arguments, not {}",
            signature.arguments.len(),
            args.len()
        ));
    }
    let mut bound = BTreeMap::new();
    for (index, (argument, wanted)) in args.iter().zip(&signature.arguments).enumerate() {
        let found = sort_of_shadowed(argument, scope, env, sorts, recorded, shadow)?;
        let found = sorts.find(&found);
        let refuse = || {
            format!(
                "{what} {name} argument {position} has sort {found}, and its signature says {wanted}",
                position = index + 1,
            )
        };
        if signature.parameters.is_empty() {
            sorts.unify(&found, wanted).map_err(|_| refuse())?;
        } else {
            crate::function::match_formal(wanted, &found, &signature.parameters, &mut bound, sorts)
                .map_err(|_| refuse())?;
        }
    }
    for parameter in &signature.parameters {
        if !bound
            .get(parameter)
            .is_some_and(|sort| !matches!(sorts.find(sort), Sort::Var(_)))
        {
            return Err(format!(
                "{what} {name} is declared over `{parameter}`, and no argument of this application \
                 fixes it"
            ));
        }
    }
    Ok(crate::function::substitute_sort(
        &signature.result,
        &bound,
        &signature.parameters,
    ))
}

fn match_quotient_base(
    info: &QuotientInfo,
    found: &Sort,
    sort_bound: &mut BTreeMap<Name, Sort>,
    term_bound: &mut BTreeMap<Name, Term>,
    sorts: &mut Sorts,
    datatypes: &Datatypes,
) -> Result<(), String> {
    let formal = &info.base;
    let sort_params = &info.params;
    let value_params = &info.value_params;
    if value_params.is_empty() {
        return crate::function::match_formal(
            &sort_of_name_with(formal, Some(datatypes)),
            found,
            sort_params,
            sort_bound,
            sorts,
        );
    }
    let found = sorts.find(found);
    let (SortName::Indexed(name, fargs, fterms), Sort::Indexed(fname, aargs, aterms)) =
        (formal, found)
    else {
        return Err("the quotient base sort has another form".to_owned());
    };
    if name != &fname || fargs.len() != aargs.len() || fterms.len() != aterms.len() {
        return Err("the quotient base sort has another form".to_owned());
    }
    for (formal, actual) in fargs.iter().zip(aargs) {
        crate::function::match_formal(
            &sort_of_name_with(formal, Some(datatypes)),
            &actual,
            sort_params,
            sort_bound,
            sorts,
        )?;
    }
    for (formal, actual) in fterms.iter().zip(aterms) {
        if let Term::Var(variable) = formal
            && value_params
                .iter()
                .any(|parameter| &parameter.name == variable)
        {
            if let Some(earlier) = term_bound.get(variable) {
                if !crate::sort::index_equal(earlier, &actual) {
                    return Err("a quotient base value is applied at two values".to_owned());
                }
            } else {
                term_bound.insert(variable.clone(), actual);
            }
        } else {
            let formal = crate::datatype::substitute_index(formal, term_bound)?;
            sorts.unify_term(&formal, &actual)?;
        }
    }
    Ok(())
}

fn quotient_sort_value_at(
    info: &QuotientInfo,
    sort_bound: &BTreeMap<Name, Sort>,
    term_bound: &BTreeMap<Name, Term>,
    sorts: &mut Sorts,
) -> Sort {
    if info.value_params.is_empty() {
        return quotient_sort_at(info, sort_bound, sorts);
    }
    let sort_args = info
        .params
        .iter()
        .map(|parameter| {
            sort_bound
                .get(parameter)
                .map(|sort| sorts.find(sort))
                .unwrap_or_else(|| Sort::Opaque(parameter.clone()))
        })
        .collect();
    let terms = info
        .value_params
        .iter()
        .map(|parameter| {
            term_bound
                .get(&parameter.name)
                .cloned()
                .unwrap_or_else(|| Term::Var(parameter.name.clone()))
        })
        .collect();
    Sort::Indexed(info.name.clone(), sort_args, terms)
}

fn quotient_sort_at(info: &QuotientInfo, bound: &BTreeMap<Name, Sort>, sorts: &mut Sorts) -> Sort {
    if info.params.is_empty() {
        return Sort::Opaque(info.name.clone());
    }
    let arguments = info
        .params
        .iter()
        .map(|parameter| {
            bound
                .get(parameter)
                .map(|sort| sorts.find(sort))
                .unwrap_or_else(|| Sort::Opaque(parameter.clone()))
        })
        .collect();
    Sort::Applied(info.name.clone(), arguments)
}

fn ambiguous_container(env: &Env, name: &str) -> bool {
    fn collect(node: &ast::decl::Nest, name: &str, into: &mut Vec<SortName>) {
        use ast::decl::Nest;
        match node {
            Nest::Leaf { .. } => {}
            Nest::Seq { inner, .. } => collect(inner, name, into),
            Nest::Container { sort, positions } => {
                if matches!(sort, SortName::Applied(held, _) if held == name)
                    && !into.contains(sort)
                {
                    into.push(sort.clone());
                }
                for (_, child) in positions {
                    collect(child, name, into);
                }
            }
        }
    }
    let all = env.datatypes().all();
    let mut seen = Vec::new();
    for data in all.values() {
        for constructor in &data.constructors {
            for field in &constructor.fields {
                if let Ok(Some(nesting)) = field.recursion_result(data, all) {
                    collect(&nesting.root, name, &mut seen);
                    if seen.len() > 1 {
                        return true;
                    }
                }
            }
        }
    }
    seen.len() > 1
}

fn sort_of_unrecorded(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
    shadow: &BTreeSet<Name>,
) -> Result<Sort, String> {
    Ok(match term {
        Term::Int(_) => Sort::Int,
        Term::Rat(_) => Sort::Rat,
        Term::Imag(_) => Sort::Complex,
        Term::Var(name) => match scope.sort(name) {
            Some(sort) => sort.clone(),
            None if env.function(name).is_some() => {
                let takes = env
                    .function(name)
                    .map_or(0, |signature| signature.arguments.len());
                return Err(format!(
                    "{name} is a definition of {takes} argument(s), so it is applied and never a term \
                     on its own"
                ));
            }
            None if env.constructor(name).is_some() => {
                let (data, index) = env.constructor(name).expect("the constructor is declared");
                let mut sort_args: Vec<Sort> = Vec::with_capacity(data.params.len());
                for _ in &data.params {
                    sort_args.push(sorts.fresh());
                }
                if data.parameterised() {
                    let mut terms: Vec<Term> = Vec::new();
                    for _ in &data.value_params {
                        terms.push(sorts.fresh_term());
                    }
                    if data.indexed() {
                        let constructor = &data.constructors[index];
                        let mut bindings = BTreeMap::new();
                        for (variable, _) in ast::constructor_fresh_vars(
                            data,
                            constructor,
                            env.datatypes().all(),
                            env.declared_carriers(),
                        ) {
                            bindings.insert(variable, sorts.fresh_term());
                        }
                        let result =
                            crate::datatype::constructor_result_index(data, index, &bindings)?
                                .expect("an indexed constructor has a result index");
                        terms.extend(result.into_iter().map(|term| sorts.resolve_term(&term)));
                    }
                    Sort::Indexed(data.name.clone(), sort_args, terms)
                } else {
                    Sort::Opaque(data.name.clone())
                }
            }
            None if env.datatype(name).is_some() => {
                let data = env.datatype(name).expect("the declared sort is in scope");
                if data.indexed() || data.params.is_empty() || !ambiguous_container(env, name) {
                    Sort::Set(Box::new(env.sort_of_name(&SortName::Opaque(name.clone()))))
                } else {
                    let arguments = data.params.iter().map(|_| sorts.fresh()).collect();
                    Sort::Set(Box::new(Sort::Applied(name.clone(), arguments)))
                }
            }
            None => return Err(format!("{name} is not in scope")),
        },
        Term::Call(name, args) => {
            if let Some(signature) = env.function(name) {
                let signature = signature.clone();
                let Some(result) = signature.result.clone() else {
                    return Err(format!(
                        "{name} is a defined predicate, so its application is a statement, not a set"
                    ));
                };
                if signature.arguments.len() != args.len() {
                    return Err(format!(
                        "definition {name} takes {} arguments, not {}",
                        signature.arguments.len(),
                        args.len()
                    ));
                }
                let mut bound = BTreeMap::new();
                let mut index_bound: BTreeMap<Name, Term> = BTreeMap::new();
                for (index, (argument, formal)) in args.iter().zip(&signature.arguments).enumerate()
                {
                    let crate::function::Formal::Value(wanted) = formal else {
                        let Term::Var(named) = argument else {
                            return Err(format!(
                                "{name} takes a predicate at argument {position}, and `{argument}` \
                                 is no predicate's name",
                                position = index + 1,
                            ));
                        };
                        if env.parameter(named).is_none() && env.relation(named).is_none() {
                            return Err(format!(
                                "{name} takes a predicate at argument {position}, and `{argument}` \
                                 names no predicate",
                                position = index + 1,
                            ));
                        }
                        continue;
                    };
                    let found = sort_of_shadowed(argument, scope, env, sorts, recorded, shadow)?;
                    let found = sorts.find(&found);
                    crate::function::match_formal(
                        wanted,
                        &found,
                        &signature.parameters,
                        &mut bound,
                        sorts,
                    )
                    .map_err(|_| {
                        format!(
                            "definition {name} argument {position} has sort {found}, and its \
                             signature says {wanted}",
                            position = index + 1,
                        )
                    })?;
                    bind_formal_index_terms(wanted, &found, env, sorts, &mut index_bound)?;
                    if let Some(name) = &signature.names[index] {
                        index_bound.insert(name.clone(), argument.clone());
                    }
                }
                let sort = crate::function::substitute_sort(&result, &bound, &signature.parameters);
                let sort = crate::function::substitute_sort_terms(&sort, &index_bound);
                return Ok(env.normalize_sort_indices(sorts, &sort));
            }
            if let Some(quotient) = env.quotient_of_map(name) {
                if args.len() != 1 {
                    return Err(format!(
                        "{name} is a quotient class map, and it takes 1 argument, not {}",
                        args.len()
                    ));
                }
                let found = sort_of_shadowed(&args[0], scope, env, sorts, recorded, shadow)?;
                let mut bound = BTreeMap::new();
                let mut terms = BTreeMap::new();
                match_quotient_base(
                    quotient,
                    &found,
                    &mut bound,
                    &mut terms,
                    sorts,
                    env.datatypes(),
                )
                .map_err(|_| {
                    format!(
                        "quotient class map {name} takes an element of {}, and the argument is {found}",
                        quotient.base
                    )
                })?;
                for parameter in &quotient.params {
                    if !bound
                        .get(parameter)
                        .is_some_and(|sort| !matches!(sorts.find(sort), Sort::Var(_)))
                    {
                        return Err(format!(
                            "quotient class map {name} is declared over `{parameter}`, and no argument fixes it"
                        ));
                    }
                }
                return Ok(quotient_sort_value_at(quotient, &bound, &terms, sorts));
            }
            if let Some(quotient) = env.quotient_of_rep(name) {
                if args.len() != 1 {
                    return Err(format!(
                        "{name} is a quotient representative, and it takes 1 argument, not {}",
                        args.len()
                    ));
                }
                let found = sort_of_shadowed(&args[0], scope, env, sorts, recorded, shadow)?;
                let found = sorts.find(&found);
                let mut bound = BTreeMap::new();
                let mut terms = BTreeMap::new();
                if quotient.value_params.is_empty() {
                    crate::function::match_formal(
                        &env.sort_of_name(&quotient.sort()),
                        &found,
                        &quotient.params,
                        &mut bound,
                        sorts,
                    )
                    .map_err(|_| {
                        format!(
                            "quotient representative {name} takes a class of {}, and the argument is {found}",
                            quotient.name
                        )
                    })?;
                } else {
                    let Sort::Indexed(family, arguments, value_terms) = found.clone() else {
                        return Err(format!(
                            "quotient representative {name} takes a class of {}, and the argument is {found}",
                            quotient.name
                        ));
                    };
                    if family != quotient.name
                        || arguments.len() != quotient.params.len()
                        || value_terms.len() != quotient.value_params.len()
                    {
                        return Err(format!(
                            "quotient representative {name} takes a class of {}, and the argument is {found}",
                            quotient.name
                        ));
                    }
                    for (parameter, actual) in quotient.params.iter().zip(&arguments) {
                        crate::function::match_formal(
                            &Sort::Opaque(parameter.clone()),
                            actual,
                            &quotient.params,
                            &mut bound,
                            sorts,
                        )
                        .map_err(|_| {
                            format!(
                                "quotient representative {name} takes a class of {}, and the argument is {found}",
                                quotient.name
                            )
                        })?;
                    }
                    for (parameter, term) in quotient.value_params.iter().zip(&value_terms) {
                        terms.insert(parameter.name.clone(), term.clone());
                    }
                }
                for parameter in &quotient.params {
                    if !bound
                        .get(parameter)
                        .is_some_and(|sort| !matches!(sorts.find(sort), Sort::Var(_)))
                    {
                        return Err(format!(
                            "quotient representative {name} is declared over `{parameter}`, and no argument fixes it"
                        ));
                    }
                }
                let base = env.sort_of_name(&quotient.base);
                let base = crate::function::substitute_sort(&base, &bound, &quotient.params);
                return Ok(crate::function::substitute_sort_terms(&base, &terms));
            }
            if let Some(quotient) = env.quotient(name) {
                let total = quotient.params.len() + quotient.value_params.len();
                if args.len() != total {
                    return Err(format!(
                        "{name} is applied to {} argument(s), and it takes {}",
                        args.len(),
                        total
                    ));
                }
                let leading = quotient.params.len();
                let mut sort_arguments = Vec::with_capacity(leading);
                for (position, argument) in args[..leading].iter().enumerate() {
                    let Some(found) = sort_of_term_argument(argument, env) else {
                        return Err(format!(
                            "{name}'s sort argument {position} `{argument}` is no sort"
                        ));
                    };
                    sort_arguments.push(found);
                }
                let mut term_arguments = Vec::with_capacity(quotient.value_params.len());
                for (position, parameter) in quotient.value_params.iter().enumerate() {
                    let term = args[leading + position].clone();
                    let found = sort_of_shadowed(&term, scope, env, sorts, recorded, shadow)?;
                    let wanted = env.sort_of_name(&parameter.sort);
                    sorts.unify(&found, &wanted).map_err(|_| {
                        format!(
                            "{name}'s value parameter {position} `{term}` is {found}, and a value parameter is {wanted}"
                        )
                    })?;
                    term_arguments.push(term);
                }
                let element = if quotient.value_params.is_empty() {
                    if quotient.params.is_empty() {
                        Sort::Opaque(name.clone())
                    } else {
                        Sort::Applied(name.clone(), sort_arguments)
                    }
                } else {
                    Sort::Indexed(name.clone(), sort_arguments, term_arguments)
                };
                return Ok(Sort::Set(Box::new(element)));
            }
            if let Some(data) = env.datatype(name) {
                if args.len() != data.params.len() + data.term_arity() {
                    return Err(format!(
                        "{name} is applied to {} argument(s), and it takes {}",
                        args.len(),
                        data.params.len() + data.term_arity()
                    ));
                }
                let mut sort_arguments = Vec::with_capacity(data.params.len());
                for (position, argument) in args[..data.params.len()].iter().enumerate() {
                    let Some(found) = sort_of_term_argument(argument, env) else {
                        return Err(format!(
                            "{name}'s sort argument {position} `{argument}` is no sort"
                        ));
                    };
                    sort_arguments.push(found);
                }
                if data.parameterised() {
                    let mut term_arguments = Vec::new();
                    for (position, parameter) in data.value_params.iter().enumerate() {
                        let term = args[data.params.len() + position].clone();
                        let found = sort_of_shadowed(&term, scope, env, sorts, recorded, shadow)?;
                        let wanted = env.sort_of_name(&parameter.sort);
                        sorts.unify(&found, &wanted).map_err(|_| {
                            format!(
                                "{name}'s value parameter {position} `{term}` is {found}, \
                                 and a value parameter is {wanted}"
                            )
                        })?;
                        term_arguments.push(term);
                    }
                    let offset = data.params.len() + data.value_params.len();
                    for (position, index) in data.indices.iter().enumerate() {
                        let index_term = args[offset + position].clone();
                        let found =
                            sort_of_shadowed(&index_term, scope, env, sorts, recorded, shadow)?;
                        let wanted = env.sort_of_name(&index.sort);
                        sorts.unify(&found, &wanted).map_err(|_| {
                            format!(
                                "{name}'s index component {position} `{index_term}` is {found}, \
                                 and an indexed family's index is {wanted}"
                            )
                        })?;
                        term_arguments.push(index_term);
                    }
                    return Ok(Sort::Set(Box::new(Sort::Indexed(
                        data.name.clone(),
                        sort_arguments,
                        term_arguments,
                    ))));
                }
                let element = if data.params.is_empty() {
                    Sort::Opaque(name.clone())
                } else {
                    Sort::Applied(data.name.clone(), sort_arguments)
                };
                return Ok(Sort::Set(Box::new(element)));
            }
            let Some((data, index)) = env.constructor(name) else {
                return Err(format!("{name} is not unfolded"));
            };
            let declared = &data.constructors[index];
            if declared.fields.len() != args.len() {
                return Err(format!(
                    "{name} carries {} field(s), and this application supplies {}",
                    declared.fields.len(),
                    args.len()
                ));
            }
            let mut sort_parameters: BTreeMap<Name, Sort> = BTreeMap::new();
            let mut indices: BTreeMap<Name, Term> = BTreeMap::new();
            let mut value_terms: BTreeMap<Name, Term> = BTreeMap::new();
            for value in &data.value_params {
                let fresh = sorts.fresh_term();
                value_terms.insert(value.name.clone(), fresh);
            }
            let mut dependent = Vec::new();
            for (argument, field) in args.iter().zip(&declared.fields) {
                let found = sort_of_shadowed(argument, scope, env, sorts, recorded, shadow)?;
                let found = sorts.find(&found);
                let refused = || {
                    format!(
                        "{name}'s field is written {} and the application supplies `{argument}` at \
                         {found}",
                        field.text(),
                    )
                };
                let written = field.sort_name();
                infer_sort_arguments(&written, &found, data, &mut sort_parameters, sorts);
                let instantiated = sorts.find(&sort_of_named_with(
                    &written,
                    &sort_parameters,
                    env.datatypes(),
                ));
                if let Some(field_name) = &field.name {
                    indices.insert(field_name.clone(), argument.clone());
                }
                if let SortName::Indexed(family, _, _) = &written
                    && family != &data.name
                    && env.datatype(family).is_some()
                {
                    dependent.push((argument, field, found.clone()));
                    continue;
                }
                if let SortName::Indexed(family, _, terms) = &written
                    && family == &data.name
                {
                    let Sort::Indexed(other, actual_args, actual) = &found else {
                        return Err(format!(
                            "{name}'s recursive field writes {} and the application supplies \
                             `{argument}` at {found}",
                            field.text()
                        ));
                    };
                    if other != &data.name {
                        return Err(format!(
                            "{name}'s recursive field writes {} and the application supplies \
                             `{argument}` at {found}",
                            field.text()
                        ));
                    }
                    if let Sort::Indexed(_, written_args, _) = &instantiated {
                        if written_args.len() != actual_args.len() {
                            return Err(refused());
                        }
                        for (written_arg, actual_arg) in written_args.iter().zip(actual_args) {
                            sorts
                                .unify(written_arg, actual_arg)
                                .map_err(|_| refused())?;
                        }
                    }
                    if actual.len() != data.term_arity() {
                        return Err(format!(
                            "{name}'s recursive field writes {} and the application supplies \
                             `{argument}` at {found}",
                            field.text()
                        ));
                    }
                    let leading = data.value_params.len();
                    for (pattern, actual_term) in terms[..leading].iter().zip(&actual[..leading]) {
                        let resolved = crate::datatype::substitute_index(pattern, &value_terms)?;
                        let resolved = sorts.resolve_term(&resolved);
                        sorts.unify_term(&resolved, actual_term).map_err(|reason| {
                            format!("{name}'s {} field: {reason}", field.text())
                        })?;
                    }
                    crate::datatype::bind_index_tuple(
                        &terms[leading..],
                        &actual[leading..],
                        &mut indices,
                    )
                    .map_err(|reason| format!("{name}'s {} field: {reason}", field.text()))?;
                    continue;
                }
                if let Some(nesting) = data
                    .indexed()
                    .then(|| field.recursion_with(data, env.datatypes().all()))
                    .flatten()
                    .filter(|nesting| nesting.has_container())
                {
                    bind_container_field(
                        &nesting,
                        &found,
                        data,
                        env.datatypes(),
                        &value_terms,
                        &mut indices,
                        sorts,
                    )
                    .map_err(|reason| {
                        format!(
                            "{name}'s field writes {} and the application supplies \
                             `{argument}` at {found}: {reason}",
                            field.text()
                        )
                    })?;
                    continue;
                }
                if let Some((target, nesting)) =
                    field.container_occurrence(data, env.datatypes().all())
                    && target != data.name
                    && let Some(peer) = env.datatype(&target)
                {
                    bind_container_field(
                        &nesting,
                        &found,
                        peer,
                        env.datatypes(),
                        &value_terms,
                        &mut indices,
                        sorts,
                    )
                    .map_err(|reason| {
                        format!(
                            "{name}'s field writes {} and the application supplies \
                             `{argument}` at {found}: {reason}",
                            field.text()
                        )
                    })?;
                    continue;
                }
                if let Some(variable) = &field.index_var {
                    sorts.unify(&found, &instantiated).map_err(|_| refused())?;
                    indices.insert(variable.clone(), argument.clone());
                    continue;
                }
                sorts.unify(&found, &instantiated).map_err(|_| refused())?;
            }
            for (argument, field, found) in dependent {
                let refused = || {
                    format!(
                        "{name}'s field is written {} and the application supplies `{argument}` at \
                         {found}",
                        field.text(),
                    )
                };
                let SortName::Indexed(family, _, terms) = &field.sort_name() else {
                    continue;
                };
                let Some(target) = env.datatype(family) else {
                    continue;
                };
                let mut resolved = Vec::with_capacity(terms.len());
                for term in terms {
                    let term = crate::datatype::substitute_index(term, &value_terms)?;
                    let term = crate::datatype::substitute_index(&term, &indices)?;
                    resolved.push(sorts.resolve_term(&term));
                }
                let Sort::Indexed(other, _, actual) = &found else {
                    return Err(refused());
                };
                if other != family
                    || actual.len() != resolved.len()
                    || resolved.len() != target.value_params.len() + target.indices.len()
                {
                    return Err(refused());
                }
                for (pattern, actual_term) in resolved.iter().zip(actual) {
                    if let Term::Var(variable) = pattern
                        && !sorts.is_meta(variable)
                        && env.constructor(variable).is_none()
                    {
                        match indices.get(variable) {
                            Some(held) => {
                                if !crate::sort::index_equal(held, actual_term) {
                                    return Err(format!(
                                        "{name}'s {} field: index variable {variable} is bound \
                                         to two different indices",
                                        field.text()
                                    ));
                                }
                            }
                            None => {
                                indices.insert(variable.clone(), actual_term.clone());
                            }
                        }
                        continue;
                    }
                    sorts
                        .unify_term(pattern, &sorts.resolve_term(actual_term))
                        .map_err(|reason| format!("{name}'s {} field: {reason}", field.text()))?;
                }
            }
            let all_bound = data
                .params
                .iter()
                .all(|parameter| sort_parameters.contains_key(parameter));
            let mut sort_args = Vec::with_capacity(data.params.len());
            for parameter in &data.params {
                let held = sort_parameters
                    .get(parameter)
                    .cloned()
                    .unwrap_or_else(|| sorts.fresh());
                sort_args.push(sorts.find(&held));
            }
            if data.parameterised() {
                let mut terms = Vec::new();
                for value in &data.value_params {
                    let raw = value_terms
                        .get(&value.name)
                        .cloned()
                        .unwrap_or_else(|| Term::Var(value.name.clone()));
                    terms.push(sorts.resolve_term(&raw));
                }
                if data.indexed() {
                    let constructor = &data.constructors[index];
                    let mut bindings = indices.clone();
                    for (variable, _) in ast::constructor_fresh_vars(
                        data,
                        constructor,
                        env.datatypes().all(),
                        env.declared_carriers(),
                    ) {
                        bindings.insert(variable, sorts.fresh_term());
                    }
                    let result = crate::datatype::constructor_result_index(data, index, &bindings)?
                        .expect("an indexed constructor has a result index");
                    terms.extend(result.into_iter().map(|term| sorts.resolve_term(&term)));
                }
                Sort::Indexed(data.name.clone(), sort_args, terms)
            } else if all_bound {
                Sort::Applied(data.name.clone(), sort_args)
            } else {
                Sort::Opaque(data.name.clone())
            }
        }
        Term::Apply(name, args) => {
            let Some(signature) = env.symbol(name) else {
                return Err(format!("{name} is not a symbol"));
            };
            let signature = signature.clone();
            applied(
                "symbol", name, &signature, args, scope, env, sorts, recorded, shadow,
            )?
        }
        Term::Opaque(name) if env.datatype(name).is_some() => {
            let data = env.datatype(name).expect("the declared sort is in scope");
            if data.indexed() || data.params.is_empty() || !ambiguous_container(env, name) {
                Sort::Set(Box::new(env.sort_of_name(&SortName::Opaque(name.clone()))))
            } else {
                let arguments = data.params.iter().map(|_| sorts.fresh()).collect();
                Sort::Set(Box::new(Sort::Applied(name.clone(), arguments)))
            }
        }
        Term::Ints | Term::Rats | Term::Reals | Term::Complexes | Term::Any | Term::Opaque(_) => {
            set_constant_of(term)
        }
        Term::Seq(sort) => Sort::Set(Box::new(env.sort_of_name(&SortName::Seq(sort.clone())))),
        Term::Empty => Sort::Set(Box::new(sorts.fresh())),
        Term::Add(a, b) | Term::Mul(a, b) => {
            let a = sort_of_shadowed(a, scope, env, sorts, recorded, shadow)?;
            let b = sort_of_shadowed(b, scope, env, sorts, recorded, shadow)?;
            let found = sorts.embed(&a, &b)?;
            sorts.numeric(&found, false)?;
            found
        }
        Term::Sub(a, b) => {
            let a = sort_of_shadowed(a, scope, env, sorts, recorded, shadow)?;
            let b = sort_of_shadowed(b, scope, env, sorts, recorded, shadow)?;
            sorts.embed(&a, &b)?
        }
        Term::Union(a, b) | Term::Inter(a, b) => {
            let a = sort_of_shadowed(a, scope, env, sorts, recorded, shadow)?;
            let b = sort_of_shadowed(b, scope, env, sorts, recorded, shadow)?;
            sorts.unify(&a, &b)?;
            sorts.find(&a)
        }
        Term::Power(inner) => Sort::Set(Box::new(sort_of_shadowed(
            inner, scope, env, sorts, recorded, shadow,
        )?)),
        Term::Universe(inner) => {
            let found = sort_of_shadowed(inner, scope, env, sorts, recorded, shadow)?;
            match sorts.find(&found) {
                Sort::Set(_) | Sort::Var(_) => {}
                _ => {
                    return Err(format!(
                        "Set({inner}) reads a set, and `{inner}` is {found}"
                    ));
                }
            }
            found
        }
        Term::Pair(left, right) => {
            let left = sort_of_shadowed(left, scope, env, sorts, recorded, shadow)?;
            let right = sort_of_shadowed(right, scope, env, sorts, recorded, shadow)?;
            Sort::Product(Box::new(sorts.find(&left)), Box::new(sorts.find(&right)))
        }
        Term::PairSet(left, right) => {
            let held = sort_of_shadowed(left, scope, env, sorts, recorded, shadow)?;
            let first = sorts.as_set(&held).map_err(|_| {
                format!("pair_set takes a set of first components, and `{left}` is {held}")
            })?;
            let held = sort_of_shadowed(right, scope, env, sorts, recorded, shadow)?;
            let second = sorts.as_set(&held).map_err(|_| {
                format!("pair_set takes a set of second components, and `{right}` is {held}")
            })?;
            Sort::Set(Box::new(Sort::Product(Box::new(first), Box::new(second))))
        }
        Term::SUnion(inner) => {
            let family = sort_of_shadowed(inner, scope, env, sorts, recorded, shadow)?;
            let family = sorts.find(&family);
            let members = sorts.as_set(&family).map_err(|_| {
                format!("s_union unions a family of sets, and `{inner}` is {family}")
            })?;
            sorts.as_set(&members).map_err(|_| {
                format!("s_union unions members that are sets, and `{inner}` holds {members}")
            })?;
            members
        }
        Term::Nil => {
            let sort = Sort::Seq(Box::new(sorts.fresh()));
            recorded.nil(&sort, scope, Written::No);
            sort
        }
        Term::Cons(head, tail) => {
            let element = sort_of_shadowed(head, scope, env, sorts, recorded, shadow)?;
            let element = sorts.find(&element);
            // A `nil` tail is the `[]` this head writes: Lean reads that element type off the `cons`.
            let rest = match tail.as_ref() {
                Term::Nil => {
                    let rest = Sort::Seq(Box::new(element.clone()));
                    recorded.nil(&rest, scope, Written::Yes);
                    rest
                }
                _ => {
                    let held = sort_of_shadowed(tail, scope, env, sorts, recorded, shadow)?;
                    sorts.find(&held)
                }
            };
            sorts
                .unify(&rest, &Sort::Seq(Box::new(element.clone())))
                .map_err(|_| {
                    format!("cons takes a tail of sequence {element}, and its tail is {rest}")
                })?;
            Sort::Seq(Box::new(element))
        }
        Term::Product(inner) => {
            let element = sequence_element_shadowed(inner, scope, env, sorts, recorded, shadow)?;
            sorts.unify(&element, &Sort::Int).map_err(|_| {
                format!("product takes a sequence of Int, and `{inner}` is a sequence of {element}")
            })?;
            Sort::Int
        }
        Term::Length(inner) => {
            sequence_element_shadowed(inner, scope, env, sorts, recorded, shadow)?;
            Sort::Int
        }
        Term::Nth(list, index, fallback) => {
            let element = sequence_element_shadowed(list, scope, env, sorts, recorded, shadow)?;
            let at = sort_of_shadowed(index, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Int)
                .map_err(|_| format!("nth takes an Int index, and `{index}` is {at}"))?;
            let element = sorts.find(&element);
            let fallback_sort = sort_of_shadowed(fallback, scope, env, sorts, recorded, shadow)?;
            let fallback_sort = sorts.find(&fallback_sort);
            let common = sorts.embed(&fallback_sort, &element).map_err(|_| {
                format!("nth takes a fallback of {element}, and `{fallback}` is {fallback_sort}")
            })?;
            if !crate::env::embeds_into(sorts, &common, &element) {
                return Err(format!(
                    "nth takes a fallback of {element}, and `{fallback}` is {fallback_sort}"
                ));
            }
            sorts.settle(&element)
        }
        Term::Append(left, right) => {
            let element = sequence_element_shadowed(left, scope, env, sorts, recorded, shadow)?;
            let other = sort_of_shadowed(right, scope, env, sorts, recorded, shadow)?;
            let other = sorts.find(&other);
            sorts
                .unify(&other, &Sort::Seq(Box::new(element.clone())))
                .map_err(|_| {
                    format!("append takes two sequences of one sort, and `{right}` is {other}")
                })?;
            Sort::Seq(Box::new(element))
        }
        Term::Repeat(head, count) => {
            let element = sort_of_shadowed(head, scope, env, sorts, recorded, shadow)?;
            let at = sort_of_shadowed(count, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Int)
                .map_err(|_| format!("repeat takes an Int count, and `{count}` is {at}"))?;
            Sort::Seq(Box::new(element))
        }
        Term::Gfold(carrier, op, identity, sequence) => {
            let element = sequence_element_shadowed(sequence, scope, env, sorts, recorded, shadow)?;
            let at = sort_of_shadowed(carrier, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Set(Box::new(element.clone())))
                .map_err(|_| format!("gfold folds inside a carrier, and `{carrier}` is {at}"))?;
            let at = sort_of_shadowed(op, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(
                    &at,
                    &Sort::Set(Box::new(Sort::Seq(Box::new(element.clone())))),
                )
                .map_err(|_| {
                    format!("gfold folds an operation on sequences, and `{op}` is {at}")
                })?;
            let at = sort_of_shadowed(identity, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts.unify(&at, &element).map_err(|_| {
                format!("gfold takes an identity of the folded sort, and `{identity}` is {at}")
            })?;
            element
        }
        Term::Powers(carrier, op, identity, head, count) => {
            let at = sort_of_shadowed(carrier, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Set(Box::new(Sort::Set(Box::new(Sort::Int)))))
                .map_err(|_| format!("powers folds inside a carrier, and `{carrier}` is {at}"))?;
            let element = Sort::Set(Box::new(Sort::Int));
            let at = sort_of_shadowed(op, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(
                    &at,
                    &Sort::Set(Box::new(Sort::Seq(Box::new(element.clone())))),
                )
                .map_err(|_| {
                    format!("powers folds an operation on sequences, and `{op}` is {at}")
                })?;
            for (name, held) in [("an identity", identity), ("an entry", head)] {
                let at = sort_of_shadowed(held, scope, env, sorts, recorded, shadow)?;
                let at = sorts.find(&at);
                sorts.unify(&at, &element).map_err(|_| {
                    format!("powers takes {name} of the folded sort, and `{held}` is {at}")
                })?;
            }
            let at = sort_of_shadowed(count, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Int)
                .map_err(|_| format!("powers takes an Int count, and `{count}` is {at}"))?;
            Sort::Seq(Box::new(element))
        }
        Term::OfFn(count, index) => {
            let at = sort_of_shadowed(count, scope, env, sorts, recorded, shadow)?;
            let at = sorts.find(&at);
            sorts
                .unify(&at, &Sort::Int)
                .map_err(|_| format!("of_fn takes an Int count, and `{count}` is {at}"))?;
            let mut inner = scope.clone();
            inner.bind(index.var.clone(), Sort::Int);
            let deeper = beneath(shadow, &index.var);
            let element = sort_of_shadowed(&index.body, &inner, env, sorts, recorded, &deeper)?;
            Sort::Seq(Box::new(sorts.find(&element)))
        }
        Term::Comprehend(bind) => {
            let set = sort_of_shadowed(&bind.set, scope, env, sorts, recorded, shadow)?;
            let element = sorts.as_set(&set)?;
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element.clone());
            let deeper = beneath(shadow, &bind.var);
            well_sorted_shadowed(&bind.body, &inner, env, sorts, recorded, &deeper)?;
            Sort::Set(Box::new(element))
        }
        Term::Filter(sequence, entry) => {
            let element = sequence_element_shadowed(sequence, scope, env, sorts, recorded, shadow)?;
            let mut inner = scope.clone();
            inner.bind(entry.var.clone(), element.clone());
            let deeper = beneath(shadow, &entry.var);
            well_sorted_shadowed(&entry.body, &inner, env, sorts, recorded, &deeper)?;
            Sort::Seq(Box::new(element))
        }
        Term::The(described, fallback) => {
            let sort = sorts.fresh();
            let mut inner = scope.clone();
            inner.bind(described.var.clone(), sort.clone());
            let deeper = beneath(shadow, &described.var);
            well_sorted_shadowed(&described.body, &inner, env, sorts, recorded, &deeper)?;
            let fallback_sort = sort_of_shadowed(fallback, scope, env, sorts, recorded, shadow)?;
            let fallback_sort = sorts.find(&fallback_sort);
            let common = sorts.embed(&fallback_sort, &sort).map_err(|_| {
                format!(
                    "the description takes a fallback of {sort}, and `{fallback}` is {fallback_sort}"
                )
            })?;
            if !crate::env::embeds_into(sorts, &common, &sort) {
                return Err(format!(
                    "the description takes a fallback of {sort}, and `{fallback}` is {fallback_sort}"
                ));
            }
            sorts.settle(&sort)
        }
        Term::Cond(condition, first, second) => {
            well_sorted_shadowed(condition, scope, env, sorts, recorded, shadow)?;
            let first = sort_of_shadowed(first, scope, env, sorts, recorded, shadow)?;
            let second = sort_of_shadowed(second, scope, env, sorts, recorded, shadow)?;
            sorts.embed(&first, &second).map_err(|_| {
                format!("cond takes two arms at one sort, and they are {first} and {second}")
            })?
        }
        Term::Fold(sequence, identity, bind) => {
            let container = sort_of_shadowed(sequence, scope, env, sorts, recorded, shadow)?;
            let container = sorts.find(&container);
            let element = fold_element(&container, env, sorts)?;
            let result = sort_of_shadowed(identity, scope, env, sorts, recorded, shadow)?;
            let result = sorts.find(&result);
            let mut inner = scope.clone();
            inner.bind(bind.entry.clone(), element);
            inner.bind(bind.acc.clone(), result.clone());
            let deeper = beneath(&beneath(shadow, &bind.entry), &bind.acc);
            let step = sort_of_shadowed(&bind.body, &inner, env, sorts, recorded, &deeper)?;
            let step = sorts.find(&step);
            sorts.unify(&result, &step).map_err(|_| {
                format!(
                    "fold takes an identity at {result} and a step at {step}, and a fold's two arms \
                     have one sort"
                )
            })?;
            sorts.find(&result)
        }
        Term::Let(bind) => {
            let value = sort_of_shadowed(&bind.value, scope, env, sorts, recorded, shadow)?;
            let value = sorts.find(&value);
            let (inner, deeper) = bind_let_scope(
                env,
                &bind.pattern,
                &bind.value,
                &value,
                scope,
                sorts,
                shadow,
            )?;
            let body = sort_of_shadowed(&bind.body, &inner, env, sorts, recorded, &deeper)?;
            sorts.find(&body)
        }
        Term::Absurd => {
            return Err(
                "absurd is the body of an unreachable match arm, and it stands nowhere else"
                    .to_owned(),
            );
        }
        Term::Match(scrutinee, arms) => {
            let found = sort_of_shadowed(scrutinee, scope, env, sorts, recorded, shadow)?;
            let found = sorts.find(&found);
            let indexed = match &found {
                Sort::Indexed(name, arguments, index) => {
                    Some((name.clone(), arguments.clone(), index.clone()))
                }
                _ => None,
            };
            let clauses = env.match_clauses(&found, sorts)?;
            let head_scrutinee = resolve_scrutinee(scrutinee, scope);
            let scrutinee_head = if clauses.integer() {
                None
            } else {
                clauses.of_term(&head_scrutinee)
            };
            let scrutinee_var = match &head_scrutinee {
                Term::Var(name) if scrutinee_head.is_none() => Some(name.clone()),
                _ => None,
            };
            let shapes: Vec<crate::env::pattern::ArmShape> = arms
                .iter()
                .map(|arm| crate::env::pattern::ArmShape {
                    constructor: &arm.constructor,
                    fields: &arm.patterns,
                })
                .collect();
            crate::env::pattern::check_arms(env.datatypes(), &clauses, &shapes).map_err(|error| {
                match error {
                    crate::env::pattern::ArmError::Refused(reason) => reason,
                    crate::env::pattern::ArmError::Missing {
                        witness,
                        flat,
                        arms: count,
                    } => {
                        if flat {
                            format!(
                                "match on {} writes {} arm(s), and the declaration has {} clause(s)",
                                clauses.name(),
                                count,
                                clauses.count()
                            )
                        } else {
                            format!(
                                "match on {} leaves a case uncovered: {witness}",
                                clauses.name()
                            )
                        }
                    }
                }
            })?;
            let mut fixed: Option<Sort> = None;
            let mut fibre: Option<(Name, Vec<Sort>, Vec<Term>)> = None;
            let mut dependent = false;
            let mut templates: Vec<(Name, Sort)> = Vec::new();
            let mut unreachable_bodies: Vec<(Name, Sort)> = Vec::new();
            for arm in arms {
                let constructor = clauses
                    .position(&arm.constructor)
                    .expect("the arm set was validated");
                let clause = clauses.clause(constructor);
                let mut head_unreachable = false;
                let mut head_refinements: Vec<(Name, Term)> = Vec::new();
                let mut head_back: Vec<(Name, Term)> = Vec::new();
                if let Some((head_index, head_fields)) = &scrutinee_head {
                    if constructor != *head_index {
                        head_unreachable = true;
                    } else {
                        let (matched, values) = crate::env::pattern::match_arm_values(
                            env.datatypes(),
                            &clauses,
                            &arm.constructor,
                            &arm.patterns,
                            head_fields,
                        );
                        match matched {
                            crate::env::pattern::Matched::No => head_unreachable = true,
                            crate::env::pattern::Matched::Yes
                                if values.len() == arm.binders.len() =>
                            {
                                for (binder, value) in arm.binders.iter().zip(values) {
                                    head_back.push((binder.clone(), value.clone()));
                                    let outer_var = match &value {
                                        Term::Var(name)
                                            if name != binder
                                                && scope.sort(name).is_some()
                                                && env.constructor(name).is_none() =>
                                        {
                                            Some(name.clone())
                                        }
                                        _ => None,
                                    };
                                    if let Some(name) = outer_var {
                                        head_refinements.push((name, Term::Var(binder.clone())));
                                    } else if !matches!(&value, Term::Var(name) if name == binder) {
                                        head_refinements.push((binder.clone(), value));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                let field_terms: Vec<Term> = arm
                    .patterns
                    .iter()
                    .zip(&clause.fields)
                    .map(|(pattern, field)| {
                        crate::env::pattern::term_with_sort(env.datatypes(), &field.sort, pattern)
                    })
                    .collect::<Result<_, _>>()?;
                let saved = sorts.refinements().to_vec();
                let mut constraint = None;
                let mut apartness = None;
                let mut refined = indexed.as_ref().map(|(_, _, index)| {
                    index
                        .iter()
                        .map(|term| sorts.refine_index(term))
                        .collect::<Vec<_>>()
                });
                if let Some((family, _, index)) = &indexed
                    && let Some(data) = env.datatype(family)
                {
                    let mut bindings = BTreeMap::new();
                    for (term, field) in field_terms.iter().zip(&clause.fields) {
                        if let Some(variable) = &field.index_var {
                            bindings.insert(variable.clone(), term.clone());
                        }
                        if let Some(name) = &field.name {
                            bindings.insert(name.clone(), term.clone());
                        }
                    }
                    let value: Vec<Term> = data.constructors[constructor]
                        .constraints
                        .iter()
                        .map(|constraint| {
                            let term = crate::sort::normalize_index(&constraint.value);
                            crate::datatype::substitute_index(&term, &bindings)
                                .map(|term| crate::sort::normalize_index(&term))
                        })
                        .collect::<Result<_, _>>()?;
                    let (arm_apartness, expected) = crate::datatype::refine_index_arm(
                        env.datatypes(),
                        family,
                        sorts,
                        index,
                        &value,
                    );
                    apartness = arm_apartness;
                    refined = Some(expected);
                    constraint = Some(value);
                }
                let mut inner = scope.clone();
                let mut deeper = shadow.clone();
                let mut bound = BTreeSet::new();
                for (binder, sort_name) in crate::env::pattern::bindings_of_arm(
                    env.datatypes(),
                    &clauses,
                    &arm.constructor,
                    &arm.patterns,
                )? {
                    if !bound.insert(binder.clone()) {
                        return Err(format!(
                            "{binder} is bound twice in the {} arm, and a binder is one name",
                            arm.constructor
                        ));
                    }
                    inner.bind(binder.clone(), env.sort_of_name(&sort_name));
                    deeper.insert(binder);
                }
                let pattern = clauses.applied(constructor, field_terms);
                if let Some(var) = &scrutinee_var
                    && !arm.binders.contains(var)
                {
                    sorts.refine(var.clone(), pattern.clone());
                }
                for (name, value) in &head_refinements {
                    sorts.refine(name.clone(), value.clone());
                }
                if matches!(&*arm.term, Term::Absurd) {
                    if !head_unreachable && apartness.is_none() {
                        return Err(if let Some((family, _, index)) = &indexed {
                            let constraint = constraint
                                .as_ref()
                                .map(|values| {
                                    values
                                        .iter()
                                        .map(ToString::to_string)
                                        .collect::<Vec<_>>()
                                        .join(", ")
                                })
                                .unwrap_or_else(|| "0".to_owned());
                            crate::datatype::non_absurd_arm(
                                &arm.constructor,
                                family,
                                &constraint,
                                &refined
                                    .clone()
                                    .unwrap_or_else(|| {
                                        index.iter().map(|term| sorts.refine_index(term)).collect()
                                    })
                                    .iter()
                                    .map(ToString::to_string)
                                    .collect::<Vec<_>>()
                                    .join(", "),
                            )
                        } else {
                            crate::datatype::unindexed_absurd_arm(&arm.constructor, clauses.name())
                        });
                    }
                    sorts.restore_refinements(saved);
                    continue;
                }
                let arm_sort = sort_of_shadowed(&arm.term, &inner, env, sorts, recorded, &deeper)?;
                let mut arm_sort = sorts.find(&arm_sort);
                if scrutinee_head.is_some() {
                    for (binder, value) in &head_back {
                        arm_sort = substitute_sort_var(&arm_sort, binder, value);
                    }
                    arm_sort = sorts.find(&arm_sort);
                }
                if let Some(var) = &scrutinee_var {
                    let template = generalize_sort(&arm_sort, var, &pattern);
                    if template != arm_sort {
                        dependent = true;
                    }
                    if let Some(leaked) = arm
                        .binders
                        .iter()
                        .find(|binder| sort_mentions(&template, binder))
                    {
                        return Err(format!(
                            "the {} arm of match on {} has sort {arm_sort}, and its pattern \
                             {pattern} does not determine the result sort: {leaked} stands outside \
                             the pattern",
                            arm.constructor,
                            clauses.name()
                        ));
                    }
                    templates.push((arm.constructor.clone(), template));
                } else if let Some(leaked) = arm
                    .binders
                    .iter()
                    .find(|binder| sort_mentions(&arm_sort, binder))
                {
                    return Err(format!(
                        "the {} arm of match on {} has sort {arm_sort}, and its pattern {pattern} \
                         does not determine the result sort: {leaked} stands outside the pattern",
                        arm.constructor,
                        clauses.name()
                    ));
                }
                if head_unreachable {
                    unreachable_bodies.push((arm.constructor.clone(), arm_sort));
                    sorts.restore_refinements(saved);
                    continue;
                }
                let is_fibre = if let Some((family, _, index)) = &indexed {
                    let expected = refined.clone().unwrap_or_else(|| {
                        index.iter().map(|term| sorts.refine_index(term)).collect()
                    });
                    matches!(&arm_sort, Sort::Indexed(name, _, actual)
                    if name == family
                        && actual.len() == expected.len()
                        && actual.iter().zip(&expected).all(|(actual, expected)| {
                            crate::sort::index_equal(&sorts.refine_index(actual), expected)
                        }))
                } else {
                    false
                };
                if is_fibre {
                    let (family, sort_args, index) = indexed.clone().expect("an indexed scrutinee");
                    if let Some(held) = &fixed {
                        return Err(format!(
                            "match arms have one sort, and the arms are {held} and {arm_sort}"
                        ));
                    }
                    if fibre.is_none() {
                        fibre = Some((family, sort_args, index));
                    }
                } else {
                    if let Some((family, _, _)) = &fibre {
                        let constraint = constraint
                            .map(|values| {
                                values
                                    .iter()
                                    .map(ToString::to_string)
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            })
                            .unwrap_or_else(|| "0".to_owned());
                        return Err(format!(
                            "the {} arm of match on {family} has sort {arm_sort}, and the \
                             constructor's index constraint is {constraint}, so the arm does not \
                             refine the fibre index",
                            arm.constructor
                        ));
                    }
                    if !(scrutinee_var.is_some() && dependent) {
                        match &fixed {
                            Some(held) => {
                                let held = sorts.find(held);
                                sorts.unify(&held, &arm_sort).map_err(|_| {
                                    if scrutinee_var.is_none() && scrutinee_head.is_none() {
                                        format!(
                                            "match on {scrutinee} refines the result sort, and \
                                             the scrutinee is no variable"
                                        )
                                    } else {
                                        format!(
                                            "match arms have one sort, and the arms are {held} \
                                             and {arm_sort}"
                                        )
                                    }
                                })?;
                            }
                            None => fixed = Some(arm_sort),
                        }
                    }
                }
                sorts.restore_refinements(saved);
            }
            let result = if let Some((family, sort_args, index)) = fibre {
                Sort::Indexed(family, sort_args, index)
            } else if scrutinee_var.is_some() && dependent {
                let mut held = templates.into_iter();
                let (_, mut common) = held
                    .next()
                    .expect("a match arm set was checked to be complete");
                for (constructor, template) in held {
                    if sorts.unify(&common, &template).is_err() {
                        return Err(format!(
                            "the {constructor} arm of match on {} has sort {template}, and its \
                             pattern does not determine the result sort",
                            clauses.name()
                        ));
                    }
                    common = sorts.find(&common);
                }
                sorts.find(&common)
            } else {
                fixed.ok_or_else(|| {
                    format!(
                        "match on {} writes no arm, and a match needs one per constructor",
                        clauses.name()
                    )
                })?
            };
            for (constructor, arm_sort) in unreachable_bodies {
                sorts.unify(&result, &arm_sort).map_err(|_| {
                    crate::datatype::unreachable_arm_body(&constructor, clauses.name())
                })?;
            }
            result
        }
    })
}

/// The entry sort a `fold` reads over its container: a sequence's own element, a fresh sort for a
/// declared container, and a refusal for any term that is no declared container.
fn fold_element(container: &Sort, env: &Env, sorts: &mut Sorts) -> Result<Sort, String> {
    match sorts.find(container) {
        Sort::Seq(element) => {
            if env
                .datatypes()
                .sort(ast::SEQUENCE)
                .and_then(Data::fold_shape)
                .is_none()
            {
                return Err(
                    "fold reads the sequence family, whose declaration is no fold container"
                        .to_owned(),
                );
            }
            Ok(sorts.find(&element))
        }
        Sort::Opaque(name) | Sort::Applied(name, _) => {
            match env.datatype(&name).and_then(Data::fold_shape) {
                Some(_) => Ok(sorts.fresh()),
                None => Err(format!(
                    "fold reads {container}, and {container} is no declared container: a fold folds a \
                     sequence or a declared sort with one base constructor and one payload constructor"
                )),
            }
        }
        Sort::Indexed(name, _, _) => match env.datatype(&name).and_then(Data::fold_shape) {
            Some(shape) => Ok(Sort::Opaque(shape.parameter)),
            None => Err(format!(
                "fold reads {container}, and {container} is no declared container: a fold folds a \
                 sequence or a declared sort with one base constructor and one payload constructor"
            )),
        },
        found => Err(format!(
            "fold reads {found}, and {found} is no declared container: a fold folds a sequence or a \
             declared sort with one base constructor and one payload constructor"
        )),
    }
}

/// The element sort of a sequence term, or a refusal naming what the term is instead.
fn sequence_element_shadowed(
    term: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
    shadow: &BTreeSet<Name>,
) -> Result<Sort, String> {
    let found = sort_of_shadowed(term, scope, env, sorts, recorded, shadow)?;
    let found = sorts.find(&found);
    let element = sorts
        .as_seq(&found)
        .map_err(|_| format!("`{term}` is {found}, and not a sequence"))?;
    Ok(sorts.find(&element))
}

/// The formula unfolded, sort-checked, its keywords written, and reduced, with its `nil`s taken
/// at the one element sort the declaration writes.
pub fn elaborate(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    nils: &mut Nils,
) -> Result<Formula, String> {
    let (once, first) = pass(formula, scope, env, sorts, nils)?;
    let (twice, second) = pass(&once, scope, env, sorts, nils)?;
    // A `nil` the second pass reduces away may be the one that pinned the element sort.
    first.unite_nils(sorts, nils);
    second.record_nils(sorts, nils);
    Ok(twice)
}

/// One unfolding, sort check, keyword writing and reduction, with what the walk recorded.
fn pass(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    nils: &mut Nils,
) -> Result<(Formula, Recorded), String> {
    let formula = crate::reduce::collapse_nth_nil_formula(formula);
    let shallow = env.normalize_shallow(&formula)?;
    let mut recorded = Recorded::default();
    well_sorted(&shallow, scope, env, sorts, &mut recorded)?;
    recorded.unite_nils(sorts, nils);
    let written = if env.notated() {
        crate::notations::formula(&shallow, env, sorts, &recorded)?
    } else {
        shallow
    };
    Ok((env.normalize(&written)?, recorded))
}

/// `elaborate` with every free variable the scope does not hold bound to a fresh sort. A formula a
/// rule builds by substitution carries the step's own binders free, and its `nth` fallbacks are the
/// ones the statement's elaboration wrote.
pub fn elaborate_open(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<Formula, String> {
    let mut inner = scope.clone();
    for name in crate::subst::free_vars(formula) {
        if inner.sort(&name).is_none() {
            let sort = sorts.fresh();
            inner.bind(name, sort);
        }
    }
    elaborate(formula, &inner, env, sorts, &mut Nils::default())
}

/// The element sort a `data_induction` step induces at: the `Seq T` of the constant its conclusion
/// binds over. The declaration's `nil`s are one instantiation of it, for the kernel's demand and the
/// emitter's text alike.
pub fn induction_element(
    set: &Term,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<Sort, String> {
    let mut recorded = Recorded::default();
    let found = sort_of(set, scope, env, sorts, &mut recorded)?;
    match sorts.find(&found) {
        Sort::Set(inner) => match sorts.find(&inner) {
            Sort::Seq(element) => Ok(*element),
            other => Err(not_a_sequence(&other)),
        },
        other => Err(not_a_sequence(&other)),
    }
}

fn embeds_into(sorts: &mut Sorts, common: &Sort, target: &Sort) -> bool {
    let common = sorts.settle(common);
    let target = sorts.settle(target);
    common == target
        || matches!(
            (&common, &target),
            (Sort::Opaque(a), Sort::Applied(b, _)) | (Sort::Applied(a, _), Sort::Opaque(b)) if a == b
        )
}

fn not_a_sequence(found: &Sort) -> String {
    format!(
        "data_induction concludes over the built-in sequence at `Seq T`, and this line concludes over \
     `{found}`"
    )
}

/// The witness a universe term carries is read only for its sort, so every way of spelling the
/// set formers inside it is rewritten to the one keyword form, `{}` among them: a keyword property
/// that a definition was substituted into and one written in the source are then one term.
fn canonical_witness(term: &Term) -> Term {
    match term {
        Term::Call(name, args) => match (name.as_str(), args.as_slice()) {
            ("Power_set", [inner]) => Term::Power(canonical_witness(inner).boxed()),
            ("Union", [left, right]) => Term::Union(
                canonical_witness(left).boxed(),
                canonical_witness(right).boxed(),
            ),
            ("S_union", [inner]) => Term::SUnion(canonical_witness(inner).boxed()),
            ("Empty_set", []) => Term::Empty,
            ("Pair_set", [left, right]) => Term::PairSet(
                canonical_witness(left).boxed(),
                canonical_witness(right).boxed(),
            ),
            ("Nth", [list, index, fallback]) => Term::Nth(
                canonical_witness(list).boxed(),
                canonical_witness(index).boxed(),
                canonical_witness(fallback).boxed(),
            ),
            ("Append", [left, right]) => Term::Append(
                canonical_witness(left).boxed(),
                canonical_witness(right).boxed(),
            ),
            ("Repeat", [head, count]) => Term::Repeat(
                canonical_witness(head).boxed(),
                canonical_witness(count).boxed(),
            ),
            _ => Term::Call(name.clone(), args.iter().map(canonical_witness).collect()),
        },
        Term::Apply(name, args) => {
            Term::Apply(name.clone(), args.iter().map(canonical_witness).collect())
        }
        Term::Var(name) => Term::Var(name.clone()),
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
        Term::Add(a, b) => Term::Add(canonical_witness(a).boxed(), canonical_witness(b).boxed()),
        Term::Sub(a, b) => Term::Sub(canonical_witness(a).boxed(), canonical_witness(b).boxed()),
        Term::Mul(a, b) => Term::Mul(canonical_witness(a).boxed(), canonical_witness(b).boxed()),
        Term::Union(a, b) => {
            Term::Union(canonical_witness(a).boxed(), canonical_witness(b).boxed())
        }
        Term::Inter(a, b) => {
            Term::Inter(canonical_witness(a).boxed(), canonical_witness(b).boxed())
        }
        Term::Power(inner) => Term::Power(canonical_witness(inner).boxed()),
        Term::Universe(inner) => Term::Universe(canonical_witness(inner).boxed()),
        Term::SUnion(inner) => Term::SUnion(canonical_witness(inner).boxed()),
        Term::PairSet(a, b) => {
            Term::PairSet(canonical_witness(a).boxed(), canonical_witness(b).boxed())
        }
        Term::Pair(a, b) => Term::Pair(canonical_witness(a).boxed(), canonical_witness(b).boxed()),
        Term::Comprehend(bind) => canonical_witness(&bind.set),
        Term::Filter(sequence, _) => canonical_witness(sequence),
        Term::Seq(sort) => Term::Seq(sort.clone()),
        Term::Nil => Term::Nil,
        Term::Cons(a, b) => Term::Cons(canonical_witness(a).boxed(), canonical_witness(b).boxed()),
        Term::Product(inner) => Term::Product(canonical_witness(inner).boxed()),
        Term::Length(inner) => Term::Length(canonical_witness(inner).boxed()),
        Term::Nth(a, b, fallback) => Term::Nth(
            canonical_witness(a).boxed(),
            canonical_witness(b).boxed(),
            canonical_witness(fallback).boxed(),
        ),
        Term::Append(a, b) => {
            Term::Append(canonical_witness(a).boxed(), canonical_witness(b).boxed())
        }
        Term::Repeat(a, b) => {
            Term::Repeat(canonical_witness(a).boxed(), canonical_witness(b).boxed())
        }
        Term::Gfold(a, b, c, d) => Term::Gfold(
            canonical_witness(a).boxed(),
            canonical_witness(b).boxed(),
            canonical_witness(c).boxed(),
            canonical_witness(d).boxed(),
        ),
        Term::Powers(a, b, c, d, e) => Term::Powers(
            canonical_witness(a).boxed(),
            canonical_witness(b).boxed(),
            canonical_witness(c).boxed(),
            canonical_witness(d).boxed(),
            canonical_witness(e).boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            canonical_witness(count).boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: canonical_witness(&index.body).boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: canonical_witness_formula(&described.body).boxed(),
            }),
            canonical_witness(fallback).boxed(),
        ),
        Term::Cond(condition, a, b) => Term::Cond(
            canonical_witness_formula(condition).boxed(),
            canonical_witness(a).boxed(),
            canonical_witness(b).boxed(),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            canonical_witness(sequence).boxed(),
            canonical_witness(identity).boxed(),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: canonical_witness(&bind.body).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            canonical_witness(scrutinee).boxed(),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: canonical_witness(&arm.term).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            pattern: bind.pattern.clone(),
            value: canonical_witness(&bind.value).boxed(),
            body: canonical_witness(&bind.body).boxed(),
        })),
        Term::Absurd => Term::Absurd,
    }
}

fn canonical_witness_formula(formula: &Formula) -> Formula {
    match formula {
        Formula::Atom(Atom::Eq(a, b)) => {
            Formula::Atom(Atom::Eq(canonical_witness(a), canonical_witness(b)))
        }
        Formula::Atom(Atom::Lt(a, b)) => {
            Formula::Atom(Atom::Lt(canonical_witness(a), canonical_witness(b)))
        }
        Formula::Atom(Atom::In(a, b)) => {
            Formula::Atom(Atom::In(canonical_witness(a), canonical_witness(b)))
        }
        Formula::Atom(Atom::Call(name, args)) => Formula::Atom(Atom::Call(
            name.clone(),
            args.iter().map(canonical_witness).collect(),
        )),
        Formula::Atom(Atom::Falsum) => Formula::Atom(Atom::Falsum),
        Formula::Not(inner) => Formula::Not(canonical_witness_formula(inner).boxed()),
        Formula::And(a, b) => Formula::And(
            canonical_witness_formula(a).boxed(),
            canonical_witness_formula(b).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            canonical_witness_formula(a).boxed(),
            canonical_witness_formula(b).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            canonical_witness_formula(a).boxed(),
            canonical_witness_formula(b).boxed(),
        ),
        Formula::All(bind) => Formula::All(Bind {
            var: bind.var.clone(),
            set: canonical_witness(&bind.set),
            body: canonical_witness_formula(&bind.body).boxed(),
        }),
        Formula::Some(bind) => Formula::Some(Bind {
            var: bind.var.clone(),
            set: canonical_witness(&bind.set),
            body: canonical_witness_formula(&bind.body).boxed(),
        }),
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            pattern: bind.pattern.clone(),
            value: canonical_witness(&bind.value).boxed(),
            body: canonical_witness_formula(&bind.body).boxed(),
        })),
    }
}

/// Whether a statement is well sorted. This is what makes the arithmetic oracle sound: it is only
/// ever asked about integers.
pub fn well_sorted(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
) -> Result<(), String> {
    well_sorted_shadowed(formula, scope, env, sorts, recorded, &UNSHADOWED)
}

/// `well_sorted` under the names the formula's binders hold, so each relation records the names its
/// own sort is the sort of with the binders' own names left out.
fn well_sorted_shadowed(
    formula: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
    shadow: &BTreeSet<Name>,
) -> Result<(), String> {
    match formula {
        Formula::Atom(atom) => well_sorted_atom(atom, scope, env, sorts, recorded, shadow),
        Formula::Not(inner) => well_sorted_shadowed(inner, scope, env, sorts, recorded, shadow),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            well_sorted_shadowed(a, scope, env, sorts, recorded, shadow)?;
            well_sorted_shadowed(b, scope, env, sorts, recorded, shadow)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            let set = sort_of_shadowed(&bind.set, scope, env, sorts, recorded, shadow)?;
            let element = sorts.as_set(&set)?;
            let mut inner = scope.clone();
            inner.bind(bind.var.clone(), element);
            let deeper = beneath(shadow, &bind.var);
            well_sorted_shadowed(&bind.body, &inner, env, sorts, recorded, &deeper)
        }
        Formula::Let(bind) => {
            let value = sort_of_shadowed(&bind.value, scope, env, sorts, recorded, shadow)?;
            let value = sorts.find(&value);
            let (inner, deeper) = bind_let_scope(
                env,
                &bind.pattern,
                &bind.value,
                &value,
                scope,
                sorts,
                shadow,
            )?;
            well_sorted_shadowed(&bind.body, &inner, env, sorts, recorded, &deeper)
        }
    }
}

/// The names whose sort a relation's own sort is: the operands a comparison reads at it, and a
/// membership's element, since the set it names is read at the sort of that element. A binder's name
/// in the formula is no citation's to read there.
fn reads(atom: &Atom, shadow: &BTreeSet<Name>) -> BTreeSet<Name> {
    let mut vars = match atom {
        Atom::Eq(a, b) | Atom::Lt(a, b) => {
            let mut vars = own_vars_term(a);
            vars.extend(own_vars_term(b));
            vars
        }
        Atom::In(element, _) => own_vars_term(element),
        Atom::Call(..) | Atom::Falsum => BTreeSet::new(),
    };
    vars.retain(|name| !shadow.contains(name));
    vars
}

fn well_sorted_atom(
    atom: &Atom,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
    recorded: &mut dyn Recording,
    shadow: &BTreeSet<Name>,
) -> Result<(), String> {
    match atom {
        Atom::Eq(a, b) => {
            let a = sort_of_shadowed(a, scope, env, sorts, recorded, shadow)?;
            let b = sort_of_shadowed(b, scope, env, sorts, recorded, shadow)?;
            let found = match (sorts.find(&a), sorts.find(&b)) {
                (Sort::Indexed(left, left_args, ia), Sort::Indexed(right, right_args, ib))
                    if left == right && left_args.len() == right_args.len() =>
                {
                    let leading = env
                        .datatype(&left)
                        .map(|data| data.value_params.len())
                        .unwrap_or(0);
                    let left_indices = &ia[leading.min(ia.len())..];
                    let right_indices = &ib[leading.min(ib.len())..];
                    let mut index_same = ia.len() == ib.len()
                        && left_indices
                            .iter()
                            .zip(right_indices)
                            .all(|(left, right)| crate::sort::index_equal(left, right));
                    if !index_same && ia.len() == ib.len() {
                        let mut trial = sorts.clone();
                        if trial.unify_terms(left_indices, right_indices).is_ok() {
                            *sorts = trial;
                            index_same = true;
                        }
                    }
                    for (left_arg, right_arg) in left_args.iter().zip(&right_args) {
                        sorts.unify(left_arg, right_arg)?;
                    }
                    if index_same {
                        let left_values = &ia[..leading.min(ia.len())];
                        let right_values = &ib[..leading.min(ib.len())];
                        let metas = left_values
                            .iter()
                            .chain(right_values)
                            .any(|term| sorts.term_has_meta(term));
                        if sorts.unify_terms(left_values, right_values).is_ok() {
                            sorts.find(&a)
                        } else {
                            let _ = metas;
                            return Err(format!("{} is not {}", sorts.find(&a), sorts.find(&b)));
                        }
                    } else {
                        Sort::Indexed(left, left_args, vec![Term::Int(0); ia.len()])
                    }
                }
                _ => sorts.embed(&a, &b)?,
            };
            recorded.relation(atom, &found, &reads(atom, shadow));
            Ok(())
        }
        Atom::Lt(a, b) => {
            let a = sort_of_shadowed(a, scope, env, sorts, recorded, shadow)?;
            let b = sort_of_shadowed(b, scope, env, sorts, recorded, shadow)?;
            let found = sorts.embed(&a, &b)?;
            sorts.numeric(&found, true)?;
            recorded.relation(atom, &found, &reads(atom, shadow));
            Ok(())
        }
        Atom::In(a, b) => {
            let a = sort_of_shadowed(a, scope, env, sorts, recorded, shadow)?;
            let b = sort_of_shadowed(b, scope, env, sorts, recorded, shadow)?;
            let element = sorts.as_set(&b)?;
            sorts.unify(&a, &element)?;
            recorded.relation(atom, &element, &reads(atom, shadow));
            Ok(())
        }
        Atom::Call(name, args) => {
            if let Some(arity) = env.parameter(name) {
                if arity != args.len() {
                    return Err(format!(
                        "parameter {name} takes {arity} arguments, not {}",
                        args.len()
                    ));
                }
                let mut applied = Vec::new();
                for argument in args {
                    applied.push(sort_of_shadowed(
                        argument, scope, env, sorts, recorded, shadow,
                    )?);
                }
                sorts.applied(name, applied);
                return Ok(());
            }
            if let Some(signature) = env.predicate(name) {
                if signature.len() != args.len() {
                    return Err(format!(
                        "predicate {name} takes {} arguments, not {}",
                        signature.len(),
                        args.len()
                    ));
                }
                let signature = signature.to_vec();
                let parameters = env.predicate_parameters(name).unwrap_or_default();
                let mut bound = BTreeMap::new();
                for (index, (argument, wanted)) in args.iter().zip(&signature).enumerate() {
                    let found = sort_of_shadowed(argument, scope, env, sorts, recorded, shadow)?;
                    let found = sorts.find(&found);
                    if parameters.is_empty() {
                        sorts.unify(&found, wanted).map_err(|_| {
                            format!(
                                "predicate {name} argument {position} has sort {found}, and its \
                                 signature says {wanted}",
                                position = index + 1,
                            )
                        })?;
                    } else {
                        crate::function::match_formal(
                            wanted, &found, parameters, &mut bound, sorts,
                        )
                        .map_err(|_| {
                            format!(
                                "predicate {name} argument {position} has sort {found}, and its \
                                 signature says {wanted}",
                                position = index + 1,
                            )
                        })?;
                    }
                }
                for parameter in parameters.iter() {
                    if !bound
                        .get(parameter)
                        .is_some_and(|sort| !matches!(sorts.find(sort), Sort::Var(_)))
                    {
                        return Err(format!(
                            "predicate {name} is declared over `{parameter}`, and no argument of \
                             this application fixes it"
                        ));
                    }
                }
                return Ok(());
            }
            if let Some(signature) = env.function(name) {
                let signature = signature.clone();
                if signature.result.is_some() {
                    return Err(format!(
                        "{name} is a definition, and its application is a term, not a statement"
                    ));
                }
                if signature.arguments.len() != args.len() {
                    return Err(format!(
                        "{name} takes {} arguments, not {}",
                        signature.arguments.len(),
                        args.len()
                    ));
                }
                let mut bound = BTreeMap::new();
                for (index, (argument, formal)) in args.iter().zip(&signature.arguments).enumerate()
                {
                    match formal {
                        crate::function::Formal::Value(wanted) => {
                            let found =
                                sort_of_shadowed(argument, scope, env, sorts, recorded, shadow)?;
                            let found = sorts.find(&found);
                            crate::function::match_formal(
                                wanted,
                                &found,
                                &signature.parameters,
                                &mut bound,
                                sorts,
                            )
                            .map_err(|_| {
                                format!(
                                    "{name} argument {position} has sort {found}, and its \
                                     signature says {wanted}",
                                    position = index + 1,
                                )
                            })?;
                        }
                        crate::function::Formal::Predicate(arity) => {
                            let Term::Var(relation) = argument else {
                                return Err(format!(
                                    "{name} takes a relation, and `{argument}` is no relation's \
                                     name"
                                ));
                            };
                            match env.parameter(relation) {
                                Some(found) if found == *arity => {}
                                Some(found) => {
                                    return Err(format!(
                                        "{name} takes a relation of {arity} argument(s), and \
                                         {relation} takes {found}"
                                    ));
                                }
                                None => {
                                    return Err(format!(
                                        "{name} takes a relation, and {relation} is none in scope"
                                    ));
                                }
                            }
                        }
                    }
                }
                return Ok(());
            }
            if let Some(shape) = env.relation(name) {
                let (predicates, columns) = (shape.predicates, shape.columns);
                if predicates.len() + columns.len() != args.len() {
                    return Err(format!(
                        "{name} takes {} argument(s), and this application supplies {}",
                        predicates.len() + columns.len(),
                        args.len()
                    ));
                }
                let mut position = 0;
                for (parameter, arity) in predicates {
                    let argument = &args[position];
                    let Term::Var(relation) = argument else {
                        return Err(format!(
                            "{name} takes a relation, and `{argument}` is no relation's name"
                        ));
                    };
                    let found = env
                        .parameter(relation)
                        .or_else(|| env.relation(relation).map(|shape| shape.columns.len()));
                    match found {
                        Some(found) if found == *arity => {}
                        Some(found) => {
                            return Err(format!(
                                "{name} takes a relation of {arity} argument(s), and {relation} \
                                 takes {found}"
                            ));
                        }
                        None => {
                            return Err(format!(
                                "{name}'s parameter {parameter} is a relation, and {relation} is \
                                 none in scope"
                            ));
                        }
                    }
                    position += 1;
                }
                let column_arguments: BTreeMap<Name, Term> =
                    shape.column_arguments(args).into_iter().collect();
                let mut bound = BTreeMap::new();
                for (column, wanted) in columns {
                    let argument = &args[position];
                    let found = sort_of_shadowed(argument, scope, env, sorts, recorded, shadow)?;
                    let found = sorts.find(&found);
                    let instantiated =
                        crate::function::written_sort_with(wanted, &column_arguments)?;
                    crate::function::match_written(
                        &instantiated,
                        &found,
                        env.datatypes(),
                        shape.parameters,
                        &mut bound,
                        sorts,
                    )
                    .map_err(|_| {
                        format!(
                            "{name}'s column {column} is written at {wanted}, and this \
                             application supplies {found}"
                        )
                    })?;
                    position += 1;
                }
                for parameter in shape.parameters {
                    if !bound
                        .get(parameter)
                        .is_some_and(|sort| !matches!(sorts.find(sort), Sort::Var(_)))
                    {
                        return Err(format!(
                            "{name} is declared over `{parameter}`, and this application's columns \
                             fix it nowhere: write the column whose sort is {parameter}'s"
                        ));
                    }
                }
                // A relation parameter is applied at the columns' sorts, so the emitter reads its
                // type from the same fact the statement's elaboration does.
                let mut at = Vec::with_capacity(columns.len());
                for (_, sort) in columns {
                    let instantiated = crate::function::written_sort_with(sort, &column_arguments)?;
                    let written = env.sort_of_name(&instantiated);
                    at.push(crate::function::substitute_sort(
                        &written,
                        &bound,
                        shape.parameters,
                    ));
                }
                for i in 0..predicates.len() {
                    let Some(Term::Var(relation)) = args.get(i) else {
                        continue;
                    };
                    sorts.applied(relation, at.clone());
                }
                return Ok(());
            }
            for arg in args {
                sort_of_shadowed(arg, scope, env, sorts, recorded, shadow)?;
            }
            if env.is_symbol(name) {
                return Err(format!(
                    "{name} is a symbol, and its application is a term, not a statement"
                ));
            }
            if env.defines(name) {
                return Err(format!("{name} is a macro and was not unfolded"));
            }
            if let Some(sort) = scope.sort(name) {
                let kind = match sorts.find(sort) {
                    Sort::Var(_) => format!("{name} names a value, not a statement"),
                    found => format!("{name} is a {found}, not a statement"),
                };
                return Err(kind);
            }
            Err(format!(
                "{name} is in no table: not a predicate, a symbol, a macro, or a lemma parameter, so \
                 its application is not a statement"
            ))
        }
        Atom::Falsum => Ok(()),
    }
}

/// Bind each value parameter in `scope`: at the sort it declares, or at a fresh `?n` a use pins. A
/// declared sort is the elaboration's claim to hold, so a use that wants another sort meets the
/// declared one in `Sorts::unify` instead of deciding the parameter.
pub fn bind_params(scope: &mut Scope, params: &[Param], env: &Env, sorts: &mut Sorts) {
    for param in params {
        let Param::Value { name, sort } = param else {
            continue;
        };
        let sort = match sort {
            Some(declared) => env.sort_of_name(declared),
            None => sorts.fresh(),
        };
        scope.bind(name.clone(), sort);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use ast::{Atom, Bind, Formula, Name, Term};

    use super::{Env, Recording, Scope, Sort, Sorts, well_sorted};

    /// One relation as the elaboration reported it: the sort it gave, and the names that sort is the
    /// sort of.
    #[derive(Default)]
    struct Reported(Vec<(String, Vec<Name>)>);

    impl Recording for Reported {
        fn term(&mut self, _: &Term, _: &Sort) {}

        fn relation(&mut self, _: &Atom, sort: &Sort, reads: &BTreeSet<Name>) {
            self.0
                .push((sort.to_string(), reads.iter().cloned().collect()));
        }
    }

    fn named(names: &[&str]) -> Vec<Name> {
        names.iter().map(|name| (*name).to_owned()).collect()
    }

    /// A relation reports the names its own sort is the sort of: a comprehension stands for a set,
    /// which holds none of its body's names, and a binder's name is not the body's under it.
    #[test]
    fn a_relation_reports_the_names_its_sort_is_the_sort_of() {
        let mut scope = Scope::default();
        let mut sorts = Sorts::default();
        scope.bind("c".to_owned(), Sort::Complex);
        scope.bind("n".to_owned(), Sort::Int);
        let comprehension = Term::Comprehend(Box::new(Bind {
            var: "z".to_owned(),
            set: Term::Complexes,
            body: Formula::Atom(Atom::Eq(Term::Var("n".to_owned()), Term::Int(1))).boxed(),
        }));
        let sum = |left: &str, right: &str| {
            Term::Add(
                Term::Var(left.to_owned()).boxed(),
                Term::Var(right.to_owned()).boxed(),
            )
        };
        let formula = Formula::All(Bind {
            var: "y".to_owned(),
            set: Term::Ints,
            body: Formula::And(
                Formula::Atom(Atom::Eq(sum("y", "c"), sum("c", "y"))).boxed(),
                Formula::Atom(Atom::Eq(comprehension.clone(), comprehension)).boxed(),
            )
            .boxed(),
        });
        let mut reported = Reported::default();
        well_sorted(&formula, &scope, &Env::default(), &mut sorts, &mut reported)
            .expect("the formula is well sorted");
        assert_eq!(
            reported.0,
            vec![
                ("Complex".to_owned(), named(&["c"])),
                ("Int".to_owned(), named(&["n"])),
                ("Int".to_owned(), named(&["n"])),
                ("Set<Complex>".to_owned(), named(&[])),
            ]
        );
    }
}
