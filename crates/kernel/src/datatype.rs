//! The declared inductive sorts: the `data` declarations a replay accepted, keyed by the sort's name
//! and by each constructor's term name, so the three rules that decide a sort read the declaration and
//! not a name. `docs/shape.md` §2.4 state what they mean and what they trust.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Clauses, Constructor, Data, Field, Name, SortName, Term};

/// Every declared inductive sort, and the datatype each constructor term belongs to.
#[derive(Clone, Default)]
pub struct Datatypes {
    sorts: BTreeMap<Name, Data>,
    /// Each constructor's term name, and the sort it constructs and the clause that writes it.
    constructors: BTreeMap<Name, (Name, usize)>,
    /// Every sort parameter a declaration names.
    parameters: BTreeSet<Name>,
    carriers: BTreeSet<Name>,
}

/// The built-in sequence family's declaration: `nil` and `cons`, the two terms the language writes at
/// every element sort, so `data_induction`, `data_inj` and `data_disjoint` read a declaration for the
/// sort `match` already reads the two clauses of. Lean declares the sort (`List`), so nothing emits it.
pub fn sequence() -> Data {
    let element = SortName::Opaque("A".to_owned());
    Data {
        name: ast::SEQUENCE.to_owned(),
        params: vec!["A".to_owned()],
        value_params: Vec::new(),
        indices: Vec::new(),
        constructors: vec![
            Constructor {
                name: "nil".to_owned(),
                fields: Vec::new(),
                constraints: Vec::new(),
            },
            Constructor {
                name: "cons".to_owned(),
                fields: vec![
                    Field {
                        sort: element.clone(),
                        arguments: Vec::new(),
                        name: None,
                        index_var: None,
                    },
                    Field {
                        sort: SortName::Seq(Box::new(element)),
                        arguments: Vec::new(),
                        name: None,
                        index_var: None,
                    },
                ],
                constraints: Vec::new(),
            },
        ],
        from: None,
    }
}

impl Datatypes {
    /// The registry every environment starts with: the sequence family's declaration, which no `data`
    /// line writes and no module owns.
    pub fn new() -> Datatypes {
        let mut datatypes = Datatypes::default();
        let family = sequence();
        datatypes.sorts.insert(family.name.clone(), family);
        datatypes
    }

    /// Record a declared carrier sort, so a data index may be written at it.
    pub fn record_carrier(&mut self, name: &Name) {
        self.carriers.insert(name.clone());
    }

    pub fn carriers(&self) -> &BTreeSet<Name> {
        &self.carriers
    }

    /// Record one declaration. A sort and a constructor term each name one declaration, so a name the
    /// registry already holds is refused rather than shadowed.
    pub fn declare(&mut self, data: &Data) -> Result<(), String> {
        self.declare_with(data, &BTreeMap::new())
    }

    /// The same with a mutual block's sibling declarations in scope for the index validation and
    /// materialization: a peer indexed field binds the constructor's local index variable.
    pub fn declare_with(
        &mut self,
        data: &Data,
        siblings: &BTreeMap<Name, Data>,
    ) -> Result<(), String> {
        let mut containers = self.sorts.clone();
        for (name, sibling) in siblings {
            containers
                .entry(name.clone())
                .or_insert_with(|| sibling.clone());
        }
        containers.insert(data.name.clone(), data.clone());
        let shadowed = shadowed(data);
        let materialized = ast::materialize_data(&shadowed, &containers, &self.carriers)?;
        let data = &materialized;
        if let Some(held) = self.sorts.get(&data.name) {
            return Err(if held.builtin() {
                format!(
                    "{} is the built-in sequence's declaration, and a `data` line does not declare \
                     it again",
                    data.name
                )
            } else {
                format!(
                    "{} is declared twice, and a declared sort is one declaration",
                    data.name
                )
            });
        }
        for constructor in &data.constructors {
            let name = data.term_name(constructor);
            if let Some((held, _)) = self.constructors.get(&name) {
                return Err(format!(
                    "{} is a constructor of {held} and of {}, and a term name is one constructor",
                    name, data.name
                ));
            }
        }
        for (index, constructor) in data.constructors.iter().enumerate() {
            self.constructors
                .insert(data.term_name(constructor), (data.name.clone(), index));
        }
        self.sorts.insert(data.name.clone(), data.clone());
        self.parameters.extend(data.params.iter().cloned());
        Ok(())
    }

    /// Whether the name is a sort parameter of a declared sort.
    pub fn parameter(&self, name: &str) -> bool {
        self.parameters.contains(name)
    }

    /// Whether the name is a declared sort's or one of its constructors', so no declaration takes it.
    pub fn declares(&self, name: &str) -> bool {
        self.sorts.contains_key(name) || self.constructors.contains_key(name)
    }

    /// The sort a declaration writes, when one does.
    pub fn sort(&self, name: &str) -> Option<&Data> {
        self.sorts.get(name)
    }

    /// Every declared sort in the registry, for a reader that needs a container declaration by name.
    pub fn all(&self) -> &BTreeMap<Name, Data> {
        &self.sorts
    }

    /// Each declared sort's parameter names, for a reader that writes a kernel sort back as a
    /// written sort: `Sort::Indexed(Vec, terms)` names `Vec(A, …)` at the declaration's parameter.
    pub fn declared_parameters(&self) -> BTreeMap<Name, Vec<Name>> {
        self.sorts
            .iter()
            .map(|(name, data)| (name.clone(), data.params.clone()))
            .collect()
    }

    /// The clauses a `match` on a sort reads: a declared sort's constructors, the sequence's two, the
    /// integer's two, and `None` for a sort no arm can be written for.
    pub fn clauses(&self, sort: &SortName) -> Option<Clauses> {
        match sort {
            // A declared sort is written bare or at its parameters, and both are the declaration.
            SortName::Opaque(name) => self.sorts.get(name).map(Clauses::declared),
            SortName::Applied(name, arguments) => self
                .sorts
                .get(name)
                .map(|data| Clauses::declared(&at(data, arguments))),
            SortName::Indexed(name, arguments, _) => self
                .sorts
                .get(name)
                .map(|data| Clauses::declared(&at(data, arguments))),
            SortName::Seq(element) => Some(Clauses::sequence((**element).clone())),
            SortName::Product(left, right) => {
                Some(Clauses::product((**left).clone(), (**right).clone()))
            }
            SortName::Int => Some(Clauses::Integer),
            _ => None,
        }
    }

    /// The sorts mutually recursive with `name`, itself included: the strongly connected component
    /// of the declared-sort field-reference graph that holds it. A field whose sort is another member
    /// of this group is a recursive field of a mutual declaration.
    pub fn mutual_group(&self, name: &str) -> BTreeSet<Name> {
        let reach = |from: &str| -> BTreeSet<Name> {
            let mut seen = BTreeSet::new();
            let mut stack = vec![from.to_owned()];
            while let Some(sort) = stack.pop() {
                if !seen.insert(sort.clone()) {
                    continue;
                }
                let Some(data) = self.sorts.get(&sort) else {
                    continue;
                };
                for constructor in &data.constructors {
                    for field in &constructor.fields {
                        let mut named = BTreeSet::new();
                        sort_names(&field.sort, &mut named);
                        for target in named {
                            if self.sorts.contains_key(&target) {
                                stack.push(target);
                            }
                        }
                    }
                }
            }
            seen
        };
        let from = reach(name);
        let back: BTreeSet<Name> = self
            .sorts
            .keys()
            .filter(|other| reach(other).contains(name))
            .cloned()
            .collect();
        from.intersection(&back).cloned().collect()
    }

    /// Whether a field carries a sort mutually recursive with `data`'s, so a definition matching on
    /// `data` may recurse into that field as it recurses into one of its own sort.
    pub fn mutual_field(&self, data: &Data, field: &ast::Field) -> bool {
        if let Some((name, _)) = field.container_occurrence(data, self.all())
            && name != data.name
            && self.mutual_group(&data.name).contains(&name)
        {
            return true;
        }
        let target = match &field.sort {
            SortName::Opaque(name) | SortName::Applied(name, _) | SortName::Indexed(name, _, _) => {
                name
            }
            _ => return false,
        };
        target != &data.name && self.mutual_group(&data.name).contains(target)
    }

    /// The declaration a constructor's term name belongs to, and the clause that writes it.
    pub fn constructor(&self, name: &str) -> Option<(&Data, usize)> {
        let (sort, index) = self.constructors.get(name)?;
        Some((self.sorts.get(sort)?, *index))
    }

    /// A written term as a constructor application: the declaration, the clause and the fields. A term
    /// names a constructor by its term name, `Tree_node`; the sequence's two are `nil` and `cons`, which
    /// no name spells, so the registration reads them as the family declaration's clauses.
    pub fn application(&self, term: &Term) -> Option<(&Data, usize, Vec<Term>)> {
        match term {
            Term::Nil | Term::Cons(..) => self.sequence(term),
            Term::Var(name) => {
                let (data, index) = self.constructor(name)?;
                Some((data, index, Vec::new()))
            }
            Term::Call(name, fields) => {
                let (data, index) = self.constructor(name)?;
                Some((data, index, fields.clone()))
            }
            _ => None,
        }
    }

    /// The family's two clauses: `nil` is the first and `cons` the second, and the declaration is the
    /// one the word `Seq` declares.
    fn sequence(&self, term: &Term) -> Option<(&Data, usize, Vec<Term>)> {
        let data = self.sorts.get(ast::SEQUENCE)?;
        if !data.builtin() {
            return None;
        }
        if matches!(term, Term::Nil) {
            return Some((data, 0, Vec::new()));
        }
        let Term::Cons(head, tail) = term else {
            return None;
        };
        Some((data, 1, vec![(**head).clone(), (**tail).clone()]))
    }

    /// The declaration a binder set names, and the declaration written at the arguments the set is
    /// written at: `Tree(A)` and `Tree` are the declaration at its own parameters, and `Seq Int` is the
    /// sequence family's at `Int` — the one sort a family names beyond its own parameter.
    pub fn instance(&self, set: &Term) -> Option<(Data, Vec<SortName>)> {
        match set {
            Term::Seq(element) => {
                let data = self.sorts.get(ast::SEQUENCE)?;
                if !data.builtin() || data.params.len() != 1 {
                    return None;
                }
                let data = at(data, std::slice::from_ref(element));
                Some((data, vec![(**element).clone()]))
            }
            Term::Var(name) | Term::Opaque(name) => {
                let data = self.sorts.get(name)?;
                let args = data.params.iter().cloned().map(SortName::Opaque).collect();
                Some((data.clone(), args))
            }
            Term::Call(name, args) => {
                let data = self.sorts.get(name)?;
                let count = data.params.len() + data.term_arity();
                if args.len() != count {
                    return None;
                }
                let sorts: Vec<SortName> = args[..data.params.len()]
                    .iter()
                    .map(|argument| self.sort_of_argument(argument))
                    .collect::<Option<_>>()?;
                Some((at(data, &sorts), sorts))
            }
            _ => None,
        }
    }

    /// The sort a term written as a sort argument names: a row, a carrier or parameter, or a
    /// declared sort the registry knows applied to its arguments.
    fn sort_of_argument(&self, term: &Term) -> Option<SortName> {
        match term {
            Term::Ints => Some(SortName::Int),
            Term::Rats => Some(SortName::Rat),
            Term::Reals => Some(SortName::Real),
            Term::Complexes => Some(SortName::Complex),
            Term::Any => Some(SortName::Any),
            Term::Var(name) | Term::Opaque(name) => Some(
                ast::sort::named(name)
                    .map(|row| row.sort)
                    .unwrap_or_else(|| SortName::Opaque(name.clone())),
            ),
            Term::Power(inner) => Some(SortName::Set(Box::new(self.sort_of_argument(inner)?))),
            Term::Seq(sort) => Some(SortName::Seq(sort.clone())),
            Term::Universe(inner) => Some(SortName::Set(Box::new(self.sort_of_argument(inner)?))),
            Term::Call(name, args) => {
                let data = self.sorts.get(name)?;
                let leading = data.params.len();
                let arguments: Vec<SortName> = args
                    .get(..leading)?
                    .iter()
                    .map(|argument| self.sort_of_argument(argument))
                    .collect::<Option<_>>()?;
                if data.indexed() {
                    Some(SortName::Indexed(
                        name.clone(),
                        arguments,
                        args[leading..].to_vec(),
                    ))
                } else {
                    Some(SortName::Applied(name.clone(), arguments))
                }
            }
            _ => None,
        }
    }

    /// The indexed family a binder set names and the index tuple it is written at: `Vec(A, n)` is
    /// the declaration and `[n]`, `Pair(A, n, m)` the declaration and `[n, m]`. `None` for a family
    /// with no index or a set of any other shape.
    pub fn indexed_instance(&self, set: &Term) -> Option<(&Data, Vec<Term>)> {
        let Term::Call(name, args) = set else {
            return None;
        };
        let data = self.sorts.get(name)?;
        if !data.parameterised() || args.len() != data.params.len() + data.term_arity() {
            return None;
        }
        Some((data, args[data.params.len()..].to_vec()))
    }

    /// The sort a term names, when the term is a written sort name: `Tree` is `Term::Var` because the
    /// surface writes a sort as it writes a set, and `Term::Opaque` when a declaration's own name is a
    /// carrier. Nothing else names a sort.
    pub fn named(term: &Term) -> Option<&Name> {
        match term {
            Term::Var(name) | Term::Opaque(name) => Some(name),
            _ => None,
        }
    }
}

/// Every sort name a sort mentions, a family's own included.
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

/// The declaration written at the arguments a family is applied to: a parameter's sort is the argument
/// written there and every other sort its own, so `Seq Int` writes the element field `Int` and the
/// recursive field `Seq Int`.
pub fn at(data: &Data, args: &[SortName]) -> Data {
    let substitute = |sort: &SortName| match data
        .params
        .iter()
        .position(|param| sort == &SortName::Opaque(param.clone()))
    {
        Some(position) => args.get(position).cloned().unwrap_or_else(|| sort.clone()),
        None => sort.clone(),
    };
    rewritten(data, &|field| {
        (substituted(&field.sort_name(), &substitute), Vec::new())
    })
}

/// The declaration with every field rewritten: the one place a field's sort is written, so a
/// shadowing and an application are one kind of change.
fn rewritten(data: &Data, rewrite: &impl Fn(&Field) -> (SortName, Vec<Name>)) -> Data {
    let mut declared = data.clone();
    for constructor in &mut declared.constructors {
        for field in &mut constructor.fields {
            let (sort, arguments) = rewrite(field);
            field.sort = sort;
            field.arguments = arguments;
        }
    }
    declared
}

/// A sort with its parameters replaced, down every family it is built from: `Set(Seq(A))` at `Int` is
/// `Set(Seq Int)`.
fn substituted(sort: &SortName, substitute: &impl Fn(&SortName) -> SortName) -> SortName {
    match sort {
        SortName::Seq(inner) => SortName::Seq(Box::new(substituted(inner, substitute))),
        SortName::Set(inner) => SortName::Set(Box::new(substituted(inner, substitute))),
        SortName::Product(left, right) => SortName::Product(
            Box::new(substituted(left, substitute)),
            Box::new(substituted(right, substitute)),
        ),
        SortName::Applied(name, arguments) => SortName::Applied(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substituted(argument, substitute))
                .collect(),
        ),
        SortName::Indexed(name, arguments, terms) => SortName::Indexed(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substituted(argument, substitute))
                .collect(),
            terms.clone(),
        ),
        named => substitute(named),
    }
}

/// A term as the sort it names, for an application's arguments: `Int` is the row's constant and
/// `Seq Int` the family's own term.
pub fn sort_of_term(term: &Term) -> Option<SortName> {
    ast::sort::constant_sort(term)
}

/// A constructor's term: the constructor name, and the fields' terms in the order the declaration
/// writes them. A constructor of no fields takes no argument, so it is the name alone.
pub fn constructor_term(data: &Data, index: usize, fields: Vec<Term>) -> Term {
    data.applied(index, fields)
}

/// The set a field's binder ranges over, as the surface writes it: a sort a name holds is the set that
/// name is, and every other sort its own constant. The declared sort and a parameter are both names,
/// which is why the induction principle quantifies a field over `Tree` and `A` and not over a coding.
pub fn field_set(field: &Field) -> Term {
    fn mentions_opaque(sort: &SortName) -> bool {
        match sort {
            SortName::Opaque(_) => true,
            SortName::Applied(_, arguments) | SortName::Indexed(_, arguments, _) => {
                arguments.iter().any(mentions_opaque)
            }
            SortName::Seq(inner) | SortName::Set(inner) => mentions_opaque(inner),
            SortName::Product(left, right) => mentions_opaque(left) || mentions_opaque(right),
            _ => false,
        }
    }
    match &field.sort {
        SortName::Opaque(name) => Term::Var(name.clone()),
        SortName::Applied(name, arguments) if arguments.iter().any(mentions_opaque) => {
            Term::Var(name.clone())
        }
        SortName::Applied(..)
        | SortName::Indexed(..)
        | SortName::Seq(_)
        | SortName::Set(_)
        | SortName::Product(..)
        | SortName::Int
        | SortName::Rat
        | SortName::Real
        | SortName::Complex
        | SortName::Any => ast::sort::constant(&field.sort),
    }
}

/// A declaration with its own name shadowing every other name in its clause list, so a field of
/// `data Seq(A)` that writes `Seq(A)` is the sort being declared. The kernel and the emitter both read
/// this, so a field's sort is one fact; a field already written as that name stays as it is.
pub fn shadowed(data: &Data) -> Data {
    if data.builtin() || data.indexed() {
        return data.clone();
    }
    rewritten(data, &|field| {
        if field.sort.written_name() != Some(data.name.as_str()) {
            return (field.sort.clone(), field.arguments.clone());
        }
        let arguments = match &field.sort {
            SortName::Seq(inner) | SortName::Set(inner) => vec![inner.to_string()],
            _ => field.arguments.clone(),
        };
        (SortName::Opaque(data.name.clone()), arguments)
    })
}

/// Substitute the local index variables of a constructor arm into its constraint expression.
pub fn substitute_index(term: &Term, bindings: &BTreeMap<Name, Term>) -> Result<Term, String> {
    Ok(match term {
        Term::Var(name) => bindings.get(name).cloned().unwrap_or_else(|| term.clone()),
        Term::Add(a, b) => Term::Add(
            Box::new(substitute_index(a, bindings)?),
            Box::new(substitute_index(b, bindings)?),
        ),
        Term::Sub(a, b) => Term::Sub(
            Box::new(substitute_index(a, bindings)?),
            Box::new(substitute_index(b, bindings)?),
        ),
        Term::Mul(a, b) => Term::Mul(
            Box::new(substitute_index(a, bindings)?),
            Box::new(substitute_index(b, bindings)?),
        ),
        Term::Call(name, args) => Term::Call(
            name.clone(),
            args.iter()
                .map(|arg| substitute_index(arg, bindings))
                .collect::<Result<_, _>>()?,
        ),
        Term::Apply(name, args) => Term::Apply(
            name.clone(),
            args.iter()
                .map(|arg| substitute_index(arg, bindings))
                .collect::<Result<_, _>>()?,
        ),
        other => other.clone(),
    })
}

/// Bind a field's index pattern against the actual index term its argument carries: a local index
/// variable binds to the actual term, and an expression must have the same normal form.
pub fn bind_index_pattern(
    pattern: &Term,
    actual: &Term,
    bindings: &mut BTreeMap<Name, Term>,
) -> Result<(), String> {
    match (pattern, actual) {
        (Term::Var(variable), _)
            if !matches!(actual, Term::Var(name) if name == variable)
                || !bindings.contains_key(variable) =>
        {
            match bindings.get(variable) {
                Some(held) if crate::sort::index_equal(held, actual) => Ok(()),
                Some(_) => Err(format!(
                    "index variable {variable} is bound to two different indices"
                )),
                None => {
                    bindings.insert(variable.clone(), actual.clone());
                    Ok(())
                }
            }
        }
        (Term::Call(left, left_args), Term::Call(right, right_args))
            if left == right && left_args.len() == right_args.len() =>
        {
            for (pattern, actual) in left_args.iter().zip(right_args) {
                bind_index_pattern(pattern, actual, bindings)?;
            }
            Ok(())
        }
        (Term::Apply(left, left_args), Term::Apply(right, right_args))
            if left == right && left_args.len() == right_args.len() =>
        {
            for (pattern, actual) in left_args.iter().zip(right_args) {
                bind_index_pattern(pattern, actual, bindings)?;
            }
            Ok(())
        }
        (Term::Add(left_a, left_b), Term::Add(right_a, right_b))
        | (Term::Sub(left_a, left_b), Term::Sub(right_a, right_b))
        | (Term::Mul(left_a, left_b), Term::Mul(right_a, right_b)) => {
            bind_index_pattern(left_a, right_a, bindings)?;
            bind_index_pattern(left_b, right_b, bindings)
        }
        _ => {
            let left = crate::sort::normalize_index(pattern);
            let right = crate::sort::normalize_index(actual);
            if left == right {
                Ok(())
            } else {
                Err(format!(
                    "index {actual} does not match the constructor's index {pattern}"
                ))
            }
        }
    }
}

/// Bind a field's index tuple pattern against the actual index tuple its argument carries.
pub fn bind_index_tuple(
    patterns: &[Term],
    actuals: &[Term],
    bindings: &mut BTreeMap<Name, Term>,
) -> Result<(), String> {
    if patterns.len() != actuals.len() {
        return Err(format!(
            "the field's index tuple writes {} component(s), and the argument has {}",
            patterns.len(),
            actuals.len()
        ));
    }
    for (pattern, actual) in patterns.iter().zip(actuals) {
        bind_index_pattern(pattern, actual, bindings)?;
    }
    Ok(())
}

/// A constructor's result index tuple: each constraint component substituted by the local index
/// bindings its fields supplied. `None` for a family with no index.
pub fn constructor_result_index(
    data: &Data,
    index: usize,
    bindings: &BTreeMap<Name, Term>,
) -> Result<Option<Vec<Term>>, String> {
    if !data.indexed() {
        return Ok(None);
    }
    let constructor = &data.constructors[index];
    if constructor.constraints.len() != data.indices.len() {
        return Err(format!(
            "{} writes {} index constraint(s), and {} declares {} index component(s)",
            constructor.name,
            constructor.constraints.len(),
            data.name,
            data.indices.len()
        ));
    }
    let mut result = Vec::with_capacity(constructor.constraints.len());
    for constraint in &constructor.constraints {
        let term = substitute_index(&constraint.value, bindings)?;
        result.push(crate::sort::normalize_index(&term));
    }
    Ok(Some(result))
}

/// A structural witness that two index terms at a declared index sort are apart by that sort's
/// constructors: different constructors at a position, or the same constructor with an apart field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Apartness {
    /// Two affine `Int` index terms whose linear equation has no integer solution.
    Arithmetic { left: Term, right: Term },
    Disjoint {
        left: Name,
        left_fields: Vec<Term>,
        right: Name,
        right_fields: Vec<Term>,
    },
    Injective {
        constructor: Name,
        field: usize,
        left_fields: Vec<Term>,
        right_fields: Vec<Term>,
        inner: Box<Apartness>,
    },
}

/// Whether two index terms at a declared index sort are apart by its constructors: constructors that
/// differ are disjoint, and one constructor is injective on its fields. `None` when either term is
/// not a constructor application at that sort, or when they can be equal.
pub fn apartness(
    datatypes: &Datatypes,
    sort: &Data,
    left: &Term,
    right: &Term,
) -> Option<Apartness> {
    let left = crate::sort::normalize_index(left);
    let right = crate::sort::normalize_index(right);
    if crate::sort::index_equal(&left, &right) {
        return None;
    }
    let (left_data, left_constructor, left_fields) = datatypes.application(&left)?;
    let (right_data, right_constructor, right_fields) = datatypes.application(&right)?;
    if left_data.name != sort.name || right_data.name != sort.name {
        return None;
    }
    if left_constructor != right_constructor {
        return Some(Apartness::Disjoint {
            left: sort.constructors[left_constructor].name.clone(),
            left_fields,
            right: sort.constructors[right_constructor].name.clone(),
            right_fields,
        });
    }
    for (field, (left_field, right_field)) in left_fields.iter().zip(&right_fields).enumerate() {
        if let Some(inner) = apartness(datatypes, sort, left_field, right_field) {
            return Some(Apartness::Injective {
                constructor: sort.constructors[left_constructor].name.clone(),
                field,
                left_fields,
                right_fields,
                inner: Box::new(inner),
            });
        }
    }
    None
}

/// Whether one component of an arm of a match at an indexed family is unreachable: the scrutinee's
/// component index and the constructor's constraint are apart at the component's index sort, when
/// that sort is a declared one.
pub fn index_apartness(
    datatypes: &Datatypes,
    family: &str,
    component: usize,
    index: &Term,
    constraint: &Term,
) -> Option<Apartness> {
    let data = datatypes.all().get(family)?;
    let parameter = data.indices.get(component)?;
    let SortName::Opaque(sort_name) = &parameter.sort else {
        return None;
    };
    let sort = datatypes.all().get(sort_name)?;
    apartness(datatypes, sort, index, constraint)
}

/// The index variable an index term writes, when it is a variable and not a constructor of a
/// declared sort (a nullary constructor is spelled as a variable term).
fn index_variable(datatypes: &Datatypes, term: &Term) -> Option<Name> {
    match crate::sort::normalize_index(term) {
        Term::Var(name) if datatypes.constructor(&name).is_none() => Some(name),
        _ => None,
    }
}

/// Bind the index variables a constructor constraint writes against the scrutinee's refined index:
/// equal terms need no binding, a same-constructor application recurses into its fields, and a
/// constraint variable binds to the structural subterm it meets.
fn conjoin_constraint(
    datatypes: &Datatypes,
    constraint: &Term,
    actual: &Term,
    bindings: &mut BTreeMap<Name, Term>,
) -> bool {
    let constraint = crate::sort::normalize_index(constraint);
    let actual = crate::sort::normalize_index(actual);
    if crate::sort::index_equal(&constraint, &actual) {
        return true;
    }
    match (&constraint, &actual) {
        (Term::Var(name), _) if datatypes.constructor(name).is_none() => match bindings.get(name) {
            Some(held) => crate::sort::index_equal(held, &actual),
            None => {
                bindings.insert(name.clone(), actual);
                true
            }
        },
        (Term::Call(left, left_args), Term::Call(right, right_args))
            if left == right && left_args.len() == right_args.len() =>
        {
            left_args
                .iter()
                .zip(right_args)
                .all(|(left, right)| conjoin_constraint(datatypes, left, right, bindings))
        }
        _ => false,
    }
}

/// Refine one arm at an indexed family component by component; an apart component makes the arm
/// unreachable and the rest conjoins field by field into the expected fibre tuple.
pub fn refine_index_arm(
    datatypes: &Datatypes,
    family: &str,
    sorts: &mut crate::sort::Sorts,
    index: &[Term],
    constraint: &[Term],
) -> (Option<Apartness>, Vec<Term>) {
    let mut apartness = None;
    let components = index.len().min(constraint.len());
    for component in 0..components {
        let refined = sorts.refine_index(&index[component]);
        let expected = crate::sort::normalize_index(&constraint[component]);
        let apart =
            index_apartness(datatypes, family, component, &refined, &expected).or_else(|| {
                let parameter = datatypes.all().get(family)?.indices.get(component)?;
                (matches!(parameter.sort, SortName::Int)
                    && crate::sort::affine_conflict(&refined, &expected))
                .then(|| Apartness::Arithmetic {
                    left: refined.clone(),
                    right: expected.clone(),
                })
            });
        if apartness.is_none() {
            apartness = apart.clone();
        }
        match index_variable(datatypes, &refined) {
            Some(variable) => {
                let same = matches!(&expected, Term::Var(name) if name == &variable);
                if !same {
                    sorts.refine(variable, expected);
                }
            }
            None if apart.is_none() => {
                let mut bindings = BTreeMap::new();
                if conjoin_constraint(datatypes, &expected, &refined, &mut bindings) {
                    for (name, to) in bindings {
                        sorts.refine(name, to);
                    }
                }
            }
            None => {}
        }
    }
    let expected = index.iter().map(|term| sorts.refine_index(term)).collect();
    (apartness, expected)
}

/// The refusal for an `absurd` arm whose index constraint does not contradict the scrutinee's index.
pub fn non_absurd_arm(constructor: &str, family: &str, constraint: &str, index: &str) -> String {
    format!(
        "the {constructor} arm of match on {family} writes an absurd body, and the arm's index \
         constraint {constraint} does not contradict the scrutinee's index {index} by the index \
         sort's apartness"
    )
}

/// The refusal for an `absurd` arm of a match over a sort that carries no index constraint.
pub fn unindexed_absurd_arm(constructor: &str, sort: &str) -> String {
    format!(
        "the {constructor} arm of match on {sort} writes an absurd body, and {sort} carries no \
         index constraint to contradict"
    )
}

/// The refusal for a match arm whose pattern constructor disagrees with a constructor-headed
/// scrutinee, when the arm writes a term instead of `absurd`.
pub fn unreachable_arm_body(constructor: &str, family: &str) -> String {
    format!(
        "the {constructor} arm of match on {family} is unreachable, and an unreachable arm writes \
         absurd"
    )
}
