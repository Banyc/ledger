use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Display, Formatter};

use crate::Name;
use crate::formula::{Atom, Formula};
use crate::term::Term;

/// A top-level item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decl {
    Def(Def),
    Lemma(Lemma),
    Symbol(Symbol),
    Predicate(Predicate),
    Opaque(Opaque),
    Carrier(Carrier),
    Alias(SortAlias),
    Data(Data),
    Function(Function),
    Relation(Relation),
    Quotient(Box<Quotient>),
    Module(Name),
    Use(Path),
}

impl Decl {
    /// The name a `use` line reaches: a declaration's own name, and `None` for a `mod` or a `use`,
    /// which name no declaration. The one read of which declarations are cited by name.
    pub fn name(&self) -> Option<&str> {
        match self {
            Decl::Def(def) => Some(def.name.as_str()),
            Decl::Lemma(lemma) => Some(lemma.name.as_str()),
            Decl::Symbol(symbol) => Some(symbol.name.as_str()),
            Decl::Predicate(predicate) => Some(predicate.name.as_str()),
            Decl::Opaque(opaque) => Some(opaque.name.as_str()),
            Decl::Carrier(carrier) => Some(carrier.name.as_str()),
            Decl::Alias(alias) => Some(alias.name.as_str()),
            Decl::Data(data) => Some(data.name.as_str()),
            Decl::Function(function) => Some(function.name.as_str()),
            Decl::Relation(relation) => Some(relation.name.as_str()),
            Decl::Quotient(quotient) => Some(quotient.name.as_str()),
            Decl::Module(_) | Decl::Use(_) => None,
        }
    }
}

/// A datatype declaration: a sort, its parameters, its value parameters, indices and constructors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Data {
    pub name: Name,
    pub params: Vec<Name>,
    pub value_params: Vec<IndexParam>,
    /// The value indices the declaration takes; one `Int` index makes an indexed family.
    pub indices: Vec<IndexParam>,
    pub constructors: Vec<Constructor>,
    /// The Lean `inductive` that is the type, when a `from:` clause names one.
    pub from: Option<Source>,
}

/// One index parameter of a `data` declaration: `data Vec(A, n : Int)` writes `n : Int`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexParam {
    pub name: Name,
    pub sort: SortName,
}

/// One constructor's index constraint: `at n = k + 1` names the declaration's index `n` and the
/// expression the constructor's result index is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexConstraint {
    pub name: Name,
    pub value: Term,
}

impl IndexConstraint {
    pub fn new(name: Name, value: Term) -> IndexConstraint {
        IndexConstraint { name, value }
    }

    pub fn set_value(&mut self, value: Term) {
        self.value = value;
    }
}

/// One constructor: a name and the fields it carries, in the order they are written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub name: Name,
    pub fields: Vec<Field>,
    /// One index constraint per component once resolved (`at x = y` unifies two components); empty
    /// for a family with no index.
    pub constraints: Vec<IndexConstraint>,
}

/// One field: its sort, the names it is written at, its name (`x : A`), or a synthesized index
/// field's variable (`refl`'s `x`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub sort: SortName,
    pub arguments: Vec<Name>,
    pub name: Option<Name>,
    pub index_var: Option<Name>,
}

impl Field {
    /// Whether the field carries the declared sort, `Tree(A)` in `data Tree(A)`. The sequence family's
    /// declaration is the family, so there the declared sort is `Seq` at one of its parameters, which
    /// is the one sort a clause writes of the family whose name the clause list cannot shadow.
    pub fn recurs(&self, data: &Data) -> bool {
        if data.builtin() {
            return matches!(self.sort, SortName::Seq(_));
        }
        self.sort == SortName::Opaque(data.name.clone())
            || matches!(&self.sort, SortName::Applied(name, _) if name == &data.name)
            || matches!(&self.sort, SortName::Indexed(name, _, _) if name == &data.name)
    }

    /// The field's sort as one sort name: a field parser folded its all-name arguments into
    /// `arguments`, so `List2(B)` is the applied sort `List2(B)`.
    pub fn sort_name(&self) -> SortName {
        if let SortName::Opaque(name) = &self.sort
            && !self.arguments.is_empty()
        {
            return SortName::Applied(
                name.clone(),
                self.arguments
                    .iter()
                    .cloned()
                    .map(SortName::Opaque)
                    .collect(),
            );
        }
        self.sort.clone()
    }

    /// The names the field writes the declared sort at: the field's own arguments, or — for the
    /// sequence family's declaration, whose field writes the family itself — the element it writes.
    pub fn recursion_arguments(&self, data: &Data) -> Vec<Name> {
        if !data.builtin() {
            return self.arguments.clone();
        }
        match &self.sort {
            SortName::Seq(inner) => match inner.as_ref() {
                SortName::Opaque(name) => vec![name.clone()],
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// Where the field names the declared sort under containers: the container sorts from the field's
    /// own sort inward, outermost first, and the sort the occurrence is written at — `Seq (Seq
    /// (Rose(A)))` is two steps and `Rose(A)`. The field itself being the sort is no step and is `recurs`.
    pub fn recursion(&self, data: &Data) -> Option<Recursion> {
        self.recursion_with(data, &BTreeMap::new())
    }

    /// The same walk with the declared containers in scope: a `Seq` step and a declared data sort
    /// applied to the occurrence are both a container the elimination descends into.
    pub fn recursion_with(
        &self,
        data: &Data,
        containers_in_scope: &BTreeMap<Name, Data>,
    ) -> Option<Recursion> {
        self.recursion_result(data, containers_in_scope)
            .ok()
            .flatten()
    }

    /// The recursion walk with the reason a declared container occurrence is refused kept apart
    /// from a field that names no container at all.
    pub fn recursion_result(
        &self,
        data: &Data,
        containers_in_scope: &BTreeMap<Name, Data>,
    ) -> Result<Option<Recursion>, String> {
        let Some(root) = occurrence(&self.sort, data, containers_in_scope)? else {
            return Ok(None);
        };
        let (arguments, terms) = root
            .first_leaf()
            .map(|(arguments, terms)| (arguments.to_vec(), terms.to_vec()))
            .unwrap_or_default();
        Ok(Some(Recursion {
            root,
            arguments,
            terms,
        }))
    }

    /// The index tuple a recursive field binds: the field itself when it is the declared indexed
    /// family, and the occurrence's terms when the family sits under container steps.
    pub fn recursive_index_terms(
        &self,
        data: &Data,
        containers: &BTreeMap<Name, Data>,
    ) -> Option<Vec<Term>> {
        if let SortName::Indexed(name, _, terms) = &self.sort
            && name == &data.name
        {
            return Some(terms.clone());
        }
        let nesting = self.recursion_with(data, containers)?;
        nesting.has_container().then_some(nesting.terms)
    }

    /// A field carrying the declared sort or a mutual sibling under container steps: the declaration
    /// the occurrence writes and the nesting that reaches it. A field written directly as a sort is
    /// no container occurrence and is `None`.
    pub fn container_occurrence(
        &self,
        data: &Data,
        containers: &BTreeMap<Name, Data>,
    ) -> Option<(Name, Recursion)> {
        if let Some(nesting) = self.recursion_with(data, containers)
            && nesting.has_container()
        {
            return Some((data.name.clone(), nesting));
        }
        if !data.indexed() {
            return None;
        }
        for name in data.mutual_siblings(containers) {
            let Some(peer) = containers.get(&name) else {
                continue;
            };
            if !peer.indexed() {
                continue;
            }
            if let Some(nesting) = self.recursion_with(peer, containers)
                && nesting.has_container()
            {
                return Some((name, nesting));
            }
        }
        None
    }

    /// Whether the field's sort names the declared sort anywhere inside it, under whatever formers:
    /// the refusal's reading, since a form that is no container still writes the declaration's name.
    pub fn mentions(&self, data: &Data) -> bool {
        mentions(&self.sort, &data.name)
    }

    /// The parameter whose sort the field has, when it has one's: the payload the declaration reads.
    pub fn payload(&self, data: &Data) -> Option<usize> {
        let SortName::Opaque(name) = &self.sort else {
            return None;
        };
        data.params.iter().position(|param| param == name)
    }

    /// The field as the surface writes it: the sort, and the names it is applied to.
    pub fn text(&self) -> String {
        let written = if self.arguments.is_empty() {
            self.sort.to_string()
        } else {
            format!("{}({})", self.sort, self.arguments.join(", "))
        };
        match &self.name {
            Some(name) => format!("{name} : {written}"),
            None => written,
        }
    }
}

impl Display for Data {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut written_params: Vec<String> = self.params.clone();
        for parameter in self.value_params.iter().chain(&self.indices) {
            written_params.push(format!("{} : {}", parameter.name, parameter.sort));
        }
        if written_params.is_empty() {
            write!(f, "data {}", self.name)?;
        } else {
            write!(f, "data {}({})", self.name, written_params.join(", "))?;
        }
        let written: Vec<String> = self
            .constructors
            .iter()
            .map(|constructor| self.constructor_text(constructor))
            .collect();
        write!(f, " = {}", written.join(" | "))?;
        match &self.from {
            Some(source) => write!(f, " from: {source}"),
            None => Ok(()),
        }
    }
}

/// The shape of a container a `fold` term reads: one parameter, a nullary base constructor and a
/// step constructor carrying one payload field of the parameter and one recursive field of the
/// container itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldShape {
    pub parameter: Name,
    pub base: usize,
    pub step: usize,
    pub payload: usize,
    pub recursive: usize,
}

/// The index terms of a recursive occurrence of `target` under one or more containers: a `Seq` step or a
/// declared foldable container whose parameter carries the occurrence.
pub fn wrapped_indexed_terms<'a>(
    sort: &'a SortName,
    target: &Name,
    containers: &BTreeMap<Name, Data>,
) -> Option<&'a [Term]> {
    fn walk<'a>(
        sort: &'a SortName,
        target: &Name,
        containers: &BTreeMap<Name, Data>,
        wrapped: bool,
    ) -> Option<(&'a [Term], bool)> {
        match sort {
            SortName::Indexed(name, _, terms) if name == target => {
                Some((terms.as_slice(), wrapped))
            }
            SortName::Seq(inner) => walk(inner, target, containers, true),
            SortName::Applied(name, arguments)
                if arguments.len() == 1
                    && containers.get(name).and_then(Data::fold_shape).is_some() =>
            {
                walk(&arguments[0], target, containers, true)
            }
            _ => None,
        }
    }
    walk(sort, target, containers, false).and_then(|(terms, wrapped)| wrapped.then_some(terms))
}

impl Data {
    /// The fold shape of a declared container, when the declaration has one: one parameter, one
    /// constructor with no fields, and one constructor with a payload field at that parameter and a
    /// recursive field of the container itself. `None` for any other declaration.
    pub fn fold_shape(&self) -> Option<FoldShape> {
        if self.params.len() != 1 || self.constructors.len() != 2 {
            return None;
        }
        let parameter = self.params[0].clone();
        let base = self
            .constructors
            .iter()
            .position(|constructor| constructor.fields.is_empty())?;
        let step = 1 - base;
        let fields = &self.constructors[step].fields;
        if fields.len() != 2 {
            return None;
        }
        let recursive = fields.iter().position(|field| {
            if !field.recurs(self) {
                return false;
            }
            match &field.sort {
                SortName::Indexed(name, arguments, _) if self.indexed() && name == &self.name => {
                    arguments.len() == self.params.len()
                        && arguments
                            .iter()
                            .zip(&self.params)
                            .all(|(argument, param)| argument == &SortName::Opaque(param.clone()))
                }
                _ => field.recursion_arguments(self) == self.params,
            }
        })?;
        let payload = fields
            .iter()
            .enumerate()
            .find(|(position, field)| *position != recursive && field.payload(self) == Some(0))
            .map(|(position, _)| position)?;
        Some(FoldShape {
            parameter,
            base,
            step,
            payload,
            recursive,
        })
    }

    /// The name the emitted `inductive` is written at: the identifier a `from: lean:` clause names,
    /// and the declaration's own when it names none. One spelling, read by the emission and by every
    /// term that names the sort or one of its constructors.
    pub fn emitted_name(&self) -> &str {
        match &self.from {
            Some(source) => &source.identifier,
            None => &self.name,
        }
    }

    /// The term a constructor is: `Tree_leaf` for `data Tree(A) = leaf | …`. The sequence family's
    /// declaration is the built-in one, whose clauses are the terms the language already writes, so there
    /// a constructor's term is its own name.
    pub fn term_name(&self, constructor: &Constructor) -> Name {
        if self.builtin() {
            return constructor.name.clone();
        }
        format!("{}_{}", self.name, constructor.name)
    }

    /// The sort's numeral reading: its nullary and unary recursive constructors when those are the
    /// whole list, a structural shape and never a name; a payload field, two bases or no base has
    /// none.
    pub fn numeral_reading(&self) -> Option<(usize, usize)> {
        if self.builtin()
            || self.indexed()
            || !self.value_params.is_empty()
            || self.constructors.len() != 2
        {
            return None;
        }
        let zero = self
            .constructors
            .iter()
            .position(|constructor| constructor.fields.is_empty())?;
        let successor = self.constructors.iter().position(|constructor| {
            constructor.fields.len() == 1
                && constructor.fields[0].recurs(self)
                && constructor.fields[0].recursion_arguments(self) == self.params
        })?;
        (zero != successor).then_some((zero, successor))
    }

    /// The term the clause at `index` is, applied to the fields given: a constructor of no field takes
    /// no argument, so it is the name alone. The one spelling of a constructor term's application.
    pub fn applied(&self, index: usize, fields: Vec<Term>) -> Term {
        if self.builtin() {
            return match index {
                0 => Term::Nil,
                _ => {
                    let mut fields = fields.into_iter();
                    let head = fields.next().expect("cons carries its head");
                    let tail = fields.next().expect("cons carries its tail");
                    Term::Cons(head.boxed(), tail.boxed())
                }
            };
        }
        let name = self.term_name(&self.constructors[index]);
        if fields.is_empty() {
            Term::Var(name)
        } else {
            Term::Call(name, fields)
        }
    }

    /// Whether the declaration declares the built-in sequence family: the word `Seq` names one sort
    /// everywhere the surface writes it, so the declaration written at that word is the family's, and
    /// its clauses are the terms `nil` and `cons` every other production already writes.
    pub fn builtin(&self) -> bool {
        self.name == SEQUENCE
    }

    /// One constructor as the surface writes it: each field is the sort it carries, so the line reads
    /// back to the same declaration.
    pub fn constructor_text(&self, constructor: &Constructor) -> String {
        let mut text = if constructor.fields.is_empty() {
            constructor.name.clone()
        } else {
            let fields: Vec<String> = constructor.fields.iter().map(Field::text).collect();
            format!("{}({})", constructor.name, fields.join(", "))
        };
        if !constructor.constraints.is_empty() {
            let written: Vec<String> = constructor
                .constraints
                .iter()
                .map(|constraint| format!("{} = {}", constraint.name, constraint.value))
                .collect();
            text.push_str(&format!(" at {}", written.join(", ")));
        }
        text
    }

    /// The sort the declaration declares, as the surface writes it.
    pub fn sort_text(&self) -> String {
        let mut written: Vec<String> = self.params.clone();
        for parameter in self.value_params.iter().chain(&self.indices) {
            written.push(format!("{} : {}", parameter.name, parameter.sort));
        }
        if written.is_empty() {
            return self.name.clone();
        }
        format!("{}({})", self.name, written.join(", "))
    }

    /// The one index a family declares, when it declares exactly one.
    pub fn index(&self) -> Option<&IndexParam> {
        match self.indices.as_slice() {
            [only] => Some(only),
            _ => None,
        }
    }

    /// Whether the declaration is an indexed family: one index parameter and arithmetic constraints.
    pub fn indexed(&self) -> bool {
        !self.indices.is_empty()
    }

    /// Whether the declaration carries term arguments on its sort, value parameters or indices.
    pub fn parameterised(&self) -> bool {
        !self.value_params.is_empty() || !self.indices.is_empty()
    }

    /// The term arguments a sort names: value parameters first, then indices.
    pub fn term_arity(&self) -> usize {
        self.value_params.len() + self.indices.len()
    }

    /// Split the written header items into leading value parameters (no constructor constrains them)
    /// and the indices every constructor after the first index is expected to constrain.
    pub fn classify_parameters(&mut self) {
        let mut value_params = Vec::new();
        let mut indices = Vec::new();
        let mut indexed_started = false;
        for parameter in std::mem::take(&mut self.indices) {
            let constrained = self.constructors.iter().any(|constructor| {
                constructor
                    .constraints
                    .iter()
                    .any(|constraint| constraint.name == parameter.name)
            });
            if !indexed_started && !constrained {
                value_params.push(parameter);
            } else {
                indexed_started = true;
                indices.push(parameter);
            }
        }
        self.value_params.extend(value_params);
        self.indices = indices;
    }

    /// Whether a sort is one of this declaration's own sort parameters, the opaque carrier sort a
    /// value parameter or index may be written at.
    pub fn carrier_parameter(&self, sort: &SortName) -> bool {
        matches!(sort, SortName::Opaque(name) if self.params.contains(name))
    }

    /// Whether the sort is a carrier: this declaration's own parameter or a declared carrier sort.
    pub fn carrier_sort(&self, sort: &SortName, carriers: &BTreeSet<Name>) -> bool {
        if self.carrier_parameter(sort) {
            return true;
        }
        match sort {
            SortName::Opaque(name) | SortName::Applied(name, _) | SortName::Indexed(name, _, _) => {
                carriers.contains(name)
            }
            _ => false,
        }
    }

    /// The declared data sort an index component is written at, when that is a declared data sort:
    /// a parameterless sort, or a sort applied to first-order sort arguments.
    pub fn index_data<'a>(
        &self,
        index: &IndexParam,
        containers: &'a BTreeMap<Name, Data>,
    ) -> Option<&'a Data> {
        match &index.sort {
            SortName::Opaque(name) => containers.get(name).filter(|data| {
                !data.builtin()
                    && data.params.is_empty()
                    && data.indices.is_empty()
                    && data.value_params.is_empty()
            }),
            SortName::Applied(name, arguments) => containers.get(name).filter(|data| {
                !data.builtin()
                    && data.indices.is_empty()
                    && data.value_params.is_empty()
                    && data.params.len() == arguments.len()
                    && arguments
                        .iter()
                        .all(|argument| self.first_order_sort_argument(argument, containers))
            }),
            _ => None,
        }
    }

    /// Whether a sort written as an index sort's argument is a first-order sort: one of the
    /// declaration's own sort parameters, a built-in sort, `Set`/`Seq`/product of such, or another
    /// non-indexed declared data sort applied to such.
    fn first_order_sort_argument(
        &self,
        sort: &SortName,
        containers: &BTreeMap<Name, Data>,
    ) -> bool {
        match sort {
            SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
                true
            }
            SortName::Opaque(name) => {
                self.params.contains(name)
                    || containers.get(name).is_some_and(|data| {
                        !data.builtin()
                            && data.params.is_empty()
                            && data.indices.is_empty()
                            && data.value_params.is_empty()
                    })
            }
            SortName::Applied(name, arguments) => containers.get(name).is_some_and(|data| {
                !data.builtin()
                    && data.indices.is_empty()
                    && data.value_params.is_empty()
                    && data.params.len() == arguments.len()
                    && arguments
                        .iter()
                        .all(|argument| self.first_order_sort_argument(argument, containers))
            }),
            SortName::Seq(inner) | SortName::Set(inner) => {
                self.first_order_sort_argument(inner, containers)
            }
            SortName::Product(left, right) => {
                self.first_order_sort_argument(left, containers)
                    && self.first_order_sort_argument(right, containers)
            }
            SortName::Indexed(..) => false,
        }
    }

    /// The sorts mutually recursive with this one in the file's `data` declarations, this one
    /// excluded: the strongly connected component of the field-reference graph that holds it.
    pub fn mutual_siblings(&self, containers: &BTreeMap<Name, Data>) -> BTreeSet<Name> {
        fn walk(sort: &SortName, containers: &BTreeMap<Name, Data>, into: &mut BTreeSet<Name>) {
            match sort {
                SortName::Opaque(name) => {
                    if containers.contains_key(name) {
                        into.insert(name.clone());
                    }
                }
                SortName::Applied(name, arguments) => {
                    if containers.contains_key(name) {
                        into.insert(name.clone());
                    }
                    for argument in arguments {
                        walk(argument, containers, into);
                    }
                }
                SortName::Indexed(name, _, _) => {
                    if containers.contains_key(name) {
                        into.insert(name.clone());
                    }
                }
                SortName::Seq(inner) | SortName::Set(inner) => walk(inner, containers, into),
                SortName::Product(left, right) => {
                    walk(left, containers, into);
                    walk(right, containers, into);
                }
                _ => {}
            }
        }
        fn references(data: &Data, containers: &BTreeMap<Name, Data>, into: &mut BTreeSet<Name>) {
            for constructor in &data.constructors {
                for field in &constructor.fields {
                    walk(&field.sort, containers, into);
                }
            }
        }
        let reach = |from: &str, containers: &BTreeMap<Name, Data>| -> BTreeSet<Name> {
            let mut seen = BTreeSet::new();
            let mut stack = vec![from.to_owned()];
            while let Some(sort) = stack.pop() {
                if !seen.insert(sort.clone()) {
                    continue;
                }
                let data = if sort == self.name {
                    self
                } else {
                    let Some(data) = containers.get(&sort) else {
                        continue;
                    };
                    data
                };
                let mut next = BTreeSet::new();
                references(data, containers, &mut next);
                for target in next {
                    stack.push(target);
                }
            }
            seen
        };
        let forward = reach(&self.name, containers);
        let mut siblings = BTreeSet::new();
        for name in &forward {
            if name == &self.name {
                continue;
            }
            if reach(name, containers).contains(&self.name) {
                siblings.insert(name.clone());
            }
        }
        siblings
    }

    /// A peer field of a mutual block at a local index variable: the sibling sort the field writes,
    /// when the sibling is indexed and mutually recursive with this declaration, and the field's
    /// index tuple.
    fn peer_indexed_field<'a>(
        &self,
        field: &Field,
        containers: &'a BTreeMap<Name, Data>,
    ) -> Option<(&'a Data, Vec<Term>)> {
        if let SortName::Indexed(name, _, terms) = &field.sort {
            if name != &self.name && self.mutual_siblings(containers).contains(name) {
                let peer = containers.get(name)?;
                if peer.indexed() {
                    return Some((peer, terms.clone()));
                }
            }
            return None;
        }
        let (name, nesting) = field.container_occurrence(self, containers)?;
        if name == self.name {
            return None;
        }
        let peer = containers.get(&name)?;
        Some((peer, nesting.terms))
    }

    /// The declaration's own refusal: a field cannot mean a recursion off the declared sort's parameters.
    pub fn refusal(&self) -> Result<(), String> {
        self.refusal_with(&BTreeMap::new(), &BTreeSet::new())
    }

    /// The same refusal with the declared data sorts and carrier sorts in scope, so a nested field
    /// reads as a declared container and an index may be written at any declared carrier.
    #[allow(clippy::too_many_lines)]
    pub fn refusal_with(
        &self,
        containers: &BTreeMap<Name, Data>,
        carriers: &BTreeSet<Name>,
    ) -> Result<(), String> {
        if self.indexed() {
            for index in &self.indices {
                let declared_index = self.index_data(index, containers);
                if index.sort != SortName::Int
                    && declared_index.is_none()
                    && !self.carrier_sort(&index.sort, carriers)
                {
                    if let SortName::Opaque(name) = &index.sort {
                        return Err(format!(
                            "{}'s index {} is written at {name}, and an indexed family's index is an \
                             Int, a declared data sort applied to first-order sort arguments, or the \
                             declaration's own carrier parameter: a sort index (a family indexed by \
                             types) stays out of scope",
                            self.name, index.name
                        ));
                    }
                    if let SortName::Applied(name, _) = &index.sort
                        && containers.get(name).is_some_and(|data| !data.builtin())
                    {
                        return Err(format!(
                            "{}'s index {} is written at {}, and an indexed family's index is an Int \
                             or a declared data sort applied to first-order sort arguments: a sort \
                             index (a family indexed by types) stays out of scope",
                            self.name, index.name, index.sort
                        ));
                    }
                    return Err(format!(
                        "{}'s index {} is written at {}, and an indexed family's index is an Int: a \
                         sort index (a family indexed by types) stays out of scope",
                        self.name, index.name, index.sort
                    ));
                }
            }
            if let Some(index) = self.index() {
                self.validate_dependent_fields(containers)?;
                for constructor in &self.constructors {
                    if constructor.constraints.len() > 1 {
                        return Err(format!(
                            "{} writes {} constraints, and {}'s index is the one component {}",
                            constructor.name,
                            constructor.constraints.len(),
                            self.name,
                            index.name
                        ));
                    }
                    let Some(constraint) = constructor.constraints.first() else {
                        return Err(format!(
                            "{} writes no `at {} = …` constraint, so its result index is undetermined",
                            constructor.name, index.name
                        ));
                    };
                    if constraint.name != index.name {
                        return Err(format!(
                            "{} constrains `{}`, and {}'s index is {}",
                            constructor.name, constraint.name, self.name, index.name
                        ));
                    }
                    let mut bound = Vec::new();
                    let mut named = BTreeSet::new();
                    for field in &constructor.fields {
                        if let Some(name) = &field.name {
                            named.insert(name.clone());
                        }
                        let (target, terms) = if let Some(terms) =
                            field.recursive_index_terms(self, containers)
                        {
                            (self, terms)
                        } else if let Some((peer, terms)) =
                            self.peer_indexed_field(field, containers)
                        {
                            (peer, terms)
                        } else {
                            if field.recurs(self) {
                                return Err(format!(
                                    "{}'s recursive field writes {}, and a recursive field is at a \
                                     local index variable",
                                    constructor.name,
                                    field.text()
                                ));
                            }
                            continue;
                        };
                        let arity = target.term_arity();
                        if terms.len() != arity {
                            return Err(format!(
                                "{}'s recursive field writes {}, and a recursive field is at a \
                                 local index variable",
                                constructor.name,
                                field.text()
                            ));
                        }
                        let (leading, trailing) = terms.split_at(target.value_params.len());
                        for (term, parameter) in leading.iter().zip(&target.value_params) {
                            if *term != Term::Var(parameter.name.clone()) {
                                return Err(format!(
                                    "{}'s recursive field writes {}, and its value parameter is {}",
                                    constructor.name,
                                    field.text(),
                                    parameter.name
                                ));
                            }
                        }
                        if trailing.is_empty() {
                            return Err(format!(
                                "{}'s recursive field writes {}, and a recursive field is at a \
                                 local index variable",
                                constructor.name,
                                field.text()
                            ));
                        }
                        let under_container = field
                            .recursion_with(target, containers)
                            .is_some_and(|nesting| nesting.has_container());
                        for term in trailing {
                            if let Term::Var(variable) = term {
                                if index_constructor(containers, variable).is_none()
                                    && !self.value_params.iter().any(|p| &p.name == variable)
                                {
                                    bound.push(variable.clone());
                                }
                            } else if under_container {
                                let mut variables = BTreeSet::new();
                                index_term_variables(
                                    term,
                                    containers,
                                    &self.value_params,
                                    &mut variables,
                                );
                                bound.extend(variables);
                            } else {
                                return Err(format!(
                                    "{}'s recursive field writes {}, and a recursive field is at a \
                                     local index variable",
                                    constructor.name,
                                    field.text()
                                ));
                            }
                        }
                    }
                    let mut value_vars = BTreeSet::new();
                    let declared_index = self.index_data(index, containers);
                    if let Some(sort) = declared_index {
                        let mut locals: BTreeMap<Name, SortName> = BTreeMap::new();
                        for field in &constructor.fields {
                            if let Some(name) = &field.name {
                                locals.insert(name.clone(), field.sort.clone());
                            }
                            if let Some(name) = &field.index_var {
                                locals.insert(name.clone(), field.sort.clone());
                            }
                        }
                        for variable in &bound {
                            locals
                                .entry(variable.clone())
                                .or_insert_with(|| index.sort.clone());
                        }
                        for parameter in &self.value_params {
                            locals.insert(parameter.name.clone(), parameter.sort.clone());
                        }
                        let mut fresh = BTreeMap::new();
                        check_declared_index_term(
                            self.name.as_str(),
                            sort,
                            index,
                            containers,
                            &constraint.name,
                            &constraint.value,
                            &constraint.value,
                            &index.sort,
                            &locals,
                            &mut fresh,
                            &mut value_vars,
                        )?;
                    } else if self.carrier_sort(&index.sort, carriers) {
                        let mut locals: BTreeMap<Name, SortName> = BTreeMap::new();
                        for field in &constructor.fields {
                            if let Some(name) = &field.name {
                                locals.insert(name.clone(), field.sort.clone());
                            }
                            if let Some(name) = &field.index_var {
                                locals.insert(name.clone(), field.sort.clone());
                            }
                        }
                        for variable in &bound {
                            locals
                                .entry(variable.clone())
                                .or_insert_with(|| index.sort.clone());
                        }
                        for parameter in &self.value_params {
                            locals.insert(parameter.name.clone(), parameter.sort.clone());
                        }
                        let mut fresh = BTreeMap::new();
                        check_carrier_index_term(
                            self.name.as_str(),
                            index,
                            &self.params,
                            carriers,
                            containers,
                            &constraint.name,
                            &constraint.value,
                            &constraint.value,
                            &index.sort,
                            &locals,
                            &mut fresh,
                            &mut value_vars,
                        )?;
                    } else {
                        let affine = int_index_affine(&constraint.value).map_err(|issue| match issue {
                            IntAffineIssue::NonArithmetic(term) => format!(
                                "{}'s constraint `{} = {}` writes {term}, and an Int index constraint \
                                 is integer arithmetic over Int variables and numerals",
                                constructor.name, constraint.name, constraint.value
                            ),
                            IntAffineIssue::NonAffine => format!(
                                "{}'s constraint `{} = {}` is not affine, and an Int index constraint \
                                 is affine over Int variables and numerals",
                                constructor.name, constraint.name, constraint.value
                            ),
                        })?;
                        index_vars(&constraint.value, &mut value_vars);
                        for variable in &value_vars {
                            if !bound.contains(variable) && !named.contains(variable) {
                                let coefficient =
                                    affine.coefficients.get(variable).copied().unwrap_or(0);
                                if coefficient == 0 {
                                    return Err(format!(
                                        "{}'s constraint `{} = {}` mentions {variable}, which no field's \
                                         index binds, so it does not determine the constructor's result \
                                         index",
                                        constructor.name, constraint.name, constraint.value
                                    ));
                                }
                            }
                        }
                    }
                    for variable in &bound {
                        if !value_vars.contains(variable) {
                            return Err(format!(
                                "{}'s recursive field is at index {variable}, and its constraint `{} = {}` \
                                 puts the result index outside that field's index",
                                constructor.name, constraint.name, constraint.value
                            ));
                        }
                    }
                }
                return self.check_indexed_fields(containers);
            }
            for constructor in &self.constructors {
                let resolution = resolve_multi_constraints(self, constructor, containers)?;
                let free: BTreeSet<Name> = resolution
                    .free
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect();
                let named: BTreeSet<Name> = constructor
                    .fields
                    .iter()
                    .filter_map(|field| field.name.clone())
                    .collect();
                let bound: BTreeSet<Name> = constructor_bound_vars(self, constructor)?;
                let mut bound_sorts: BTreeMap<Name, SortName> = BTreeMap::new();
                for field in &constructor.fields {
                    if let SortName::Indexed(name, _, terms) = &field.sort
                        && name == &self.name
                        && terms.len() == self.term_arity()
                    {
                        for (term, index) in
                            terms[self.value_params.len()..].iter().zip(&self.indices)
                        {
                            if let Term::Var(variable) = term {
                                bound_sorts
                                    .entry(variable.clone())
                                    .or_insert_with(|| index.sort.clone());
                            }
                        }
                    }
                }
                let mut fresh: BTreeMap<Name, SortName> = BTreeMap::new();
                for (position, index) in self.indices.iter().enumerate() {
                    let value = &resolution.values[position];
                    let declared_index = self.index_data(index, containers);
                    let mut locals: BTreeMap<Name, SortName> = BTreeMap::new();
                    for field in &constructor.fields {
                        if let Some(name) = &field.name {
                            locals.insert(name.clone(), field.sort.clone());
                        }
                        if let Some(name) = &field.index_var {
                            locals.insert(name.clone(), field.sort.clone());
                        }
                    }
                    for parameter in &self.value_params {
                        locals.insert(parameter.name.clone(), parameter.sort.clone());
                    }
                    for (variable, sort) in &bound_sorts {
                        locals
                            .entry(variable.clone())
                            .or_insert_with(|| sort.clone());
                    }
                    let mut value_vars = BTreeSet::new();
                    if let Some(sort) = declared_index {
                        check_declared_index_term(
                            self.name.as_str(),
                            sort,
                            index,
                            containers,
                            &index.name,
                            value,
                            value,
                            &index.sort,
                            &locals,
                            &mut fresh,
                            &mut value_vars,
                        )?;
                    } else if self.carrier_sort(&index.sort, carriers) {
                        check_carrier_index_term(
                            self.name.as_str(),
                            index,
                            &self.params,
                            carriers,
                            containers,
                            &index.name,
                            value,
                            value,
                            &index.sort,
                            &locals,
                            &mut fresh,
                            &mut value_vars,
                        )?;
                    } else {
                        let affine = int_index_affine(value).map_err(|issue| match issue {
                            IntAffineIssue::NonArithmetic(term) => format!(
                                "{}'s constraint `{} = {}` writes {term}, and an Int index constraint \
                                 is integer arithmetic over Int variables and numerals",
                                constructor.name, index.name, value
                            ),
                            IntAffineIssue::NonAffine => format!(
                                "{}'s constraint `{} = {}` is not affine, and an Int index constraint \
                                 is affine over Int variables and numerals",
                                constructor.name, index.name, value
                            ),
                        })?;
                        index_vars(value, &mut value_vars);
                        for variable in &value_vars {
                            if let Some(held) = fresh.get(variable)
                                && !same_index_sort(held, &index.sort)
                            {
                                return Err(format!(
                                    "{}'s constraint `{} = {}` uses {variable} at both {held} and \
                                     {}: a constructor-introduced index variable has one sort",
                                    constructor.name, index.name, value, index.sort
                                ));
                            }
                            if !bound.contains(variable)
                                && !named.contains(variable)
                                && !free.contains(variable)
                                && !locals.contains_key(variable)
                            {
                                let coefficient =
                                    affine.coefficients.get(variable).copied().unwrap_or(0);
                                if coefficient == 0 {
                                    return Err(format!(
                                        "{}'s constraint for component {} mentions {variable}, \
                                         which no field's index binds, so it does not determine \
                                         component {}",
                                        constructor.name, index.name, index.name
                                    ));
                                }
                                fresh
                                    .entry(variable.clone())
                                    .or_insert_with(|| index.sort.clone());
                            }
                        }
                    }
                    for variable in &value_vars {
                        if !bound.contains(variable)
                            && !free.contains(variable)
                            && !named.contains(variable)
                            && !locals.contains_key(variable)
                            && !fresh.contains_key(variable)
                        {
                            return Err(format!(
                                "{}'s constraint for component {} mentions {variable}, which no \
                                 field's index binds, so it does not determine component {}",
                                constructor.name, index.name, index.name
                            ));
                        }
                    }
                    let value_set: BTreeSet<Name> = value_vars.clone();
                    for variable in &bound {
                        if !value_set.contains(variable)
                            && !resolution
                                .values
                                .iter()
                                .any(|term| term_mentions(term, variable))
                        {
                            return Err(format!(
                                "{}'s recursive field is at index {variable}, and its constraints \
                                 do not mention it, so they do not determine component {}",
                                constructor.name, index.name
                            ));
                        }
                    }
                }
            }
            self.validate_dependent_fields(containers)?;
            return self.check_indexed_fields(containers);
        }
        for constructor in &self.constructors {
            for field in &constructor.fields {
                if field.recurs(self) && field.recursion_arguments(self) != self.params {
                    let written = field.recursion_arguments(self);
                    let reason = if written.len() == self.params.len() {
                        "a parameter varies between the declaration and its recursive field"
                    } else {
                        "a recursive field is the declared sort at the declaration's own parameters"
                    };
                    return Err(format!(
                        "{}'s field writes {} and the declared sort is {}, so {reason}",
                        constructor.name,
                        field.text(),
                        self.sort_text(),
                    ));
                }
                match field.recursion_result(self, containers) {
                    Err(reason) => {
                        return Err(format!(
                            "{}'s field writes {} and {reason}",
                            constructor.name,
                            field.text(),
                        ));
                    }
                    // A set or a product is no first-order container; an application is read above.
                    Ok(None) if field.mentions(self) => {
                        let former = deepest(&field.sort, &self.name);
                        let reason = match &former {
                            SortName::Applied(container, _) => format!(
                                "{former} is {container} applied to the declared sort, and \
                                 {container} is no declared container the elimination descends into: \
                                 a nested field is the declared sort under `Seq` steps or a \
                                 declared one-parameter data container"
                            ),
                            other => format!(
                                "{other} is no container the elimination descends into: a nested \
                                 field is the declared sort under `Seq` steps or a declared \
                                 one-parameter data container"
                            ),
                        };
                        return Err(format!(
                            "{}'s field writes {} and {reason}",
                            constructor.name,
                            field.text(),
                        ));
                    }
                    Ok(None) => {}
                    Ok(Some(nested)) if nested.has_container() => {
                        let written: Vec<SortName> =
                            self.params.iter().cloned().map(SortName::Opaque).collect();
                        if nested.arguments != written || !nested.arguments_consistent() {
                            return Err(format!(
                                "{}'s field writes {} and the declared sort is {}, so a nested field \
                                 is the declared sort at the declaration's own parameters",
                                constructor.name,
                                field.text(),
                                self.sort_text(),
                            ));
                        }
                    }
                    Ok(Some(_)) => {}
                }
                if field.payload(self).is_some() && !field.arguments.is_empty() {
                    return Err(format!(
                        "{}'s field writes {} and {} is a parameter, which names a sort and takes \
                         no argument of its own",
                        constructor.name,
                        field.text(),
                        field.sort,
                    ));
                }
            }
        }
        self.validate_dependent_fields(containers)?;
        Ok(())
    }

    /// Every field of another indexed family applies that family at a term at the matching component
    /// sorts: a constructor application, arithmetic over local variables, or a local variable, and an
    /// unbound variable, a wrongly sorted term or a term at another sort is refused.
    fn validate_dependent_fields(&self, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
        for constructor in &self.constructors {
            let mut local: BTreeMap<Name, SortName> = BTreeMap::new();
            for parameter in &self.value_params {
                local.insert(parameter.name.clone(), parameter.sort.clone());
            }
            for field in &constructor.fields {
                if let Some(name) = &field.name {
                    local.insert(name.clone(), field.sort.clone());
                }
            }
            let siblings = self.mutual_siblings(containers);
            for constraint in &constructor.constraints {
                let Some(index) = self
                    .indices
                    .iter()
                    .find(|index| index.name == constraint.name)
                else {
                    continue;
                };
                let mut variables = BTreeSet::new();
                index_term_variables(
                    &constraint.value,
                    containers,
                    &self.value_params,
                    &mut variables,
                );
                for variable in variables {
                    local.entry(variable).or_insert_with(|| index.sort.clone());
                }
            }
            for field in &constructor.fields {
                let mut sorts = Vec::new();
                indexed_sorts(&field.sort, &mut sorts);
                for (name, _, terms) in &sorts {
                    let target = if *name == &self.name {
                        self
                    } else if self.indexed() && siblings.contains(*name) {
                        let Some(peer) = containers.get(*name) else {
                            continue;
                        };
                        peer
                    } else {
                        continue;
                    };
                    for (position, term) in terms.iter().enumerate().skip(target.value_params.len())
                    {
                        let Some(index) = target.indices.get(position - target.value_params.len())
                        else {
                            continue;
                        };
                        if let Term::Var(variable) = term
                            && index_constructor(containers, variable).is_none()
                        {
                            local
                                .entry(variable.clone())
                                .or_insert_with(|| index.sort.clone());
                        }
                    }
                }
            }
            for field in &constructor.fields {
                let mut sorts = Vec::new();
                indexed_sorts(&field.sort, &mut sorts);
                for (family, _, terms) in sorts {
                    if family == &self.name
                        && matches!(&field.sort, SortName::Indexed(name, _, _) if name == &self.name)
                    {
                        continue;
                    }
                    let Some(target) = containers.get(family) else {
                        continue;
                    };
                    if terms.len() != target.term_arity() {
                        continue;
                    }
                    for (position, term) in terms.iter().enumerate() {
                        let component = target
                            .value_params
                            .get(position)
                            .or_else(|| {
                                target
                                    .indices
                                    .get(position.saturating_sub(target.value_params.len()))
                            })
                            .map(|parameter| parameter.sort.clone());
                        let Some(wanted) = component else {
                            continue;
                        };
                        match field_term_sort(term, &local, containers) {
                            Ok(found) if same_index_sort(&found, &wanted) => {}
                            Ok(found) => {
                                return Err(format!(
                                    "{}'s field writes {} and its term {term} has sort {found}, and \
                                     {}'s term component {} is {wanted}",
                                    constructor.name,
                                    field.text(),
                                    family,
                                    position
                                ));
                            }
                            Err(FieldTermIssue::Unbound(variable)) => {
                                return Err(format!(
                                    "{}'s field writes {} and {variable} is neither a local index variable \
                                     of the constructor nor a declaration parameter, so {}'s term component \
                                     {} is out of scope",
                                    constructor.name,
                                    field.text(),
                                    family,
                                    position
                                ));
                            }
                            Err(FieldTermIssue::WrongSort { term, found }) => {
                                return Err(format!(
                                    "{}'s field writes {} and its term {term} has sort {found}, and \
                                     {}'s term component {} is {wanted}",
                                    constructor.name,
                                    field.text(),
                                    family,
                                    position
                                ));
                            }
                            Err(FieldTermIssue::NotTerm) => {
                                return Err(format!(
                                    "{}'s field writes {} and its term `{term}` is no term at {wanted}, \
                                     {}'s term component {}",
                                    constructor.name,
                                    field.text(),
                                    family,
                                    position
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

enum FieldTermIssue {
    Unbound(Name),
    WrongSort { term: Box<Term>, found: SortName },
    NotTerm,
}

/// The sort an index expression has over a constructor's local variables and declared index sorts.
fn field_term_sort(
    term: &Term,
    local: &BTreeMap<Name, SortName>,
    containers: &BTreeMap<Name, Data>,
) -> Result<SortName, FieldTermIssue> {
    match term {
        Term::Int(_) => Ok(SortName::Int),
        Term::Var(name) => {
            if let Some(found) = local.get(name) {
                return Ok(found.clone());
            }
            if let Some((owner, declared)) = index_constructor(containers, name) {
                if declared.fields.is_empty() {
                    return Ok(SortName::Opaque(owner.name.clone()));
                }
                return Err(FieldTermIssue::NotTerm);
            }
            Err(FieldTermIssue::Unbound(name.clone()))
        }
        Term::Call(name, args) => {
            let Some((owner, declared)) = index_constructor(containers, name) else {
                return Err(FieldTermIssue::NotTerm);
            };
            if args.len() != declared.fields.len() {
                return Err(FieldTermIssue::NotTerm);
            }
            for (argument, field) in args.iter().zip(&declared.fields) {
                let found = field_term_sort(argument, local, containers)?;
                if !same_index_sort(&found, &field.sort) {
                    return Err(FieldTermIssue::WrongSort {
                        term: Box::new(argument.clone()),
                        found,
                    });
                }
            }
            Ok(SortName::Opaque(owner.name.clone()))
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            for operand in [a, b] {
                let found = field_term_sort(operand, local, containers)?;
                if found != SortName::Int {
                    return Err(FieldTermIssue::WrongSort {
                        term: operand.clone(),
                        found,
                    });
                }
            }
            Ok(SortName::Int)
        }
        _ => Err(FieldTermIssue::NotTerm),
    }
}

/// Whether two index-sort names are the same, treating a declared family applied to its arguments
/// as its own name when one side writes it bare.
pub(crate) fn same_index_sort(left: &SortName, right: &SortName) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (SortName::Opaque(a), SortName::Applied(b, _))
        | (SortName::Applied(a, _), SortName::Opaque(b)) => a == b,
        (SortName::Applied(a, arguments), SortName::Applied(b, others)) => {
            a == b
                && arguments.len() == others.len()
                && arguments
                    .iter()
                    .zip(others)
                    .all(|(left, right)| same_index_sort(left, right))
        }
        _ => false,
    }
}

/// Where a field names the declared sort: the container steps from the field inward, and at a
/// declared container every parameter position carrying a nested occurrence, with its subtree. The
/// occurrence is a leaf carrying the declaration's sort arguments and index terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Nest {
    Leaf {
        arguments: Vec<SortName>,
        terms: Vec<Term>,
    },
    Seq {
        sort: SortName,
        inner: Box<Nest>,
    },
    Container {
        sort: SortName,
        positions: Vec<(usize, Nest)>,
    },
}

impl Nest {
    fn first_leaf(&self) -> Option<(&[SortName], &[Term])> {
        match self {
            Nest::Leaf { arguments, terms } => Some((arguments, terms)),
            Nest::Seq { inner, .. } => inner.first_leaf(),
            Nest::Container { positions, .. } => {
                positions.iter().find_map(|(_, child)| child.first_leaf())
            }
        }
    }

    fn leaves<'a>(&'a self, into: &mut Vec<(&'a [SortName], &'a [Term])>) {
        match self {
            Nest::Leaf { arguments, terms } => into.push((arguments, terms)),
            Nest::Seq { inner, .. } => inner.leaves(into),
            Nest::Container { positions, .. } => {
                for (_, child) in positions {
                    child.leaves(into);
                }
            }
        }
    }
}

/// A field carrying the declared sort under containers or another declared sort.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recursion {
    pub root: Nest,
    pub arguments: Vec<SortName>,
    pub terms: Vec<Term>,
}

impl Recursion {
    /// Whether the occurrence sits under at least one container step.
    pub fn has_container(&self) -> bool {
        !matches!(self.root, Nest::Leaf { .. })
    }

    /// Whether every occurrence the field reaches writes the same declaration arguments and terms.
    pub fn arguments_consistent(&self) -> bool {
        let mut leaves = Vec::new();
        self.root.leaves(&mut leaves);
        leaves.first().is_none_or(|(arguments, terms)| {
            leaves
                .iter()
                .all(|(other, other_terms)| other == arguments && other_terms == terms)
        })
    }

    /// The outermost container sort, when the occurrence sits under one.
    pub fn first_container_sort(&self) -> Option<&SortName> {
        match &self.root {
            Nest::Seq { sort, .. } | Nest::Container { sort, .. } => Some(sort),
            Nest::Leaf { .. } => None,
        }
    }
}

/// The five sorts a built-in word names, which a container parameter beside the occurrence may
/// carry as a fixed argument.
fn builtin_sort(sort: &SortName) -> bool {
    matches!(
        sort,
        SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any
    )
}

/// A container's other parameter carries a first-order sort: a declaration parameter, a built-in
/// sort, or another declared sort applied to its arguments (including no argument for a nullary
/// sort).
fn fixed_argument(
    sort: &SortName,
    data: &Data,
    containers: &BTreeMap<Name, Data>,
) -> Result<(), String> {
    let malformed = || {
        format!(
            "{sort} is no parameter of the declaration and no built-in sort, so a container's other \
             parameter carries a declaration parameter, a built-in sort, or a declared sort applied \
             to its arguments"
        )
    };
    match sort {
        SortName::Opaque(name) if data.params.contains(name) => Ok(()),
        SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
            Ok(())
        }
        SortName::Opaque(name) => match containers.get(name) {
            Some(declaration) if !declaration.builtin() => {
                if declaration.params.is_empty() {
                    Ok(())
                } else {
                    Err(format!(
                        "{sort} is {name} applied to 0 argument(s), and {name} takes {} parameter(s)",
                        declaration.params.len()
                    ))
                }
            }
            _ => Err(malformed()),
        },
        SortName::Applied(name, arguments) | SortName::Indexed(name, arguments, _) => {
            let Some(declaration) = containers.get(name).filter(|held| !held.builtin()) else {
                return Err(malformed());
            };
            if arguments.len() != declaration.params.len() {
                return Err(format!(
                    "{sort} supplies {} argument(s) to {name}, and {name} takes {} parameter(s)",
                    arguments.len(),
                    declaration.params.len()
                ));
            }
            for argument in arguments {
                fixed_argument(argument, data, containers)?;
            }
            Ok(())
        }
        _ => Err(malformed()),
    }
}

/// Every `Indexed` sort written in a sort tree, outermost first: a field's own indexed application
/// and one under a container step are the same fact for the declaration's field validation.
fn indexed_sorts<'a>(sort: &'a SortName, into: &mut Vec<(&'a Name, &'a [SortName], &'a [Term])>) {
    match sort {
        SortName::Indexed(name, arguments, terms) => {
            into.push((name, arguments, terms));
            for argument in arguments {
                indexed_sorts(argument, into);
            }
        }
        SortName::Seq(inner) | SortName::Set(inner) => indexed_sorts(inner, into),
        SortName::Product(left, right) => {
            indexed_sorts(left, into);
            indexed_sorts(right, into);
        }
        SortName::Applied(_, arguments) => {
            for argument in arguments {
                indexed_sorts(argument, into);
            }
        }
        _ => {}
    }
}

/// The sort tree a field writes, read inward: a `Seq` step, or a declared container at any number
/// of parameters with any nonempty set of positions holding an occurrence, is a container; every
/// other former stops the walk, what `mentions` reads when no container descends into it.
fn occurrence(
    sort: &SortName,
    data: &Data,
    containers_in_scope: &BTreeMap<Name, Data>,
) -> Result<Option<Nest>, String> {
    match sort {
        SortName::Seq(inner) => {
            let Some(found) = occurrence(inner, data, containers_in_scope)? else {
                return Ok(None);
            };
            Ok(Some(Nest::Seq {
                sort: sort.clone(),
                inner: Box::new(found),
            }))
        }
        SortName::Applied(name, args) if name == &data.name => Ok(Some(Nest::Leaf {
            arguments: args.clone(),
            terms: Vec::new(),
        })),
        SortName::Indexed(name, args, terms) if name == &data.name => Ok(Some(Nest::Leaf {
            arguments: args.clone(),
            terms: terms.clone(),
        })),
        SortName::Opaque(name) if !data.builtin() && name == &data.name => Ok(Some(Nest::Leaf {
            arguments: Vec::new(),
            terms: Vec::new(),
        })),
        SortName::Applied(name, args) if name != &data.name => {
            let Some(container) = containers_in_scope.get(name) else {
                return Ok(None);
            };
            if container.builtin() || args.len() != container.params.len() {
                return Ok(None);
            }
            let mut positions = Vec::new();
            let mut carries = false;
            let mut malformed = None;
            for (position, argument) in args.iter().enumerate() {
                if matches!(argument, SortName::Opaque(param) if data.params.contains(param)) {
                    carries = true;
                    continue;
                }
                if builtin_sort(argument) {
                    continue;
                }
                if !mentions(argument, &data.name) {
                    if let Err(reason) = fixed_argument(argument, data, containers_in_scope) {
                        malformed.get_or_insert(reason);
                    }
                    continue;
                }
                match occurrence(argument, data, containers_in_scope)? {
                    Some(found) => positions.push((position, found)),
                    None => {
                        carries = true;
                        if let Err(reason) = fixed_argument(argument, data, containers_in_scope) {
                            malformed.get_or_insert(reason);
                        }
                    }
                }
            }
            if positions.is_empty() && !carries {
                return Ok(None);
            }
            if let Some(reason) = malformed {
                return Err(reason);
            }
            if positions.is_empty() {
                return Err(format!(
                    "{name} has no parameter carrying the declared sort, and a nested field is \
                     one parameter position of a declared container carrying it at the \
                     declaration's own parameters"
                ));
            }
            Ok(Some(Nest::Container {
                sort: sort.clone(),
                positions,
            }))
        }
        _ => Ok(None),
    }
}

/// Whether a sort names one name anywhere inside it, a family's argument or an application's included.
fn mentions(sort: &SortName, name: &str) -> bool {
    match sort {
        SortName::Opaque(written) => written == name,
        SortName::Applied(written, args) => {
            written == name || args.iter().any(|arg| mentions(arg, name))
        }
        SortName::Indexed(written, args, terms) => {
            written == name
                || args.iter().any(|arg| mentions(arg, name))
                || terms.iter().any(|term| term_mentions(term, name))
        }
        SortName::Seq(inner) | SortName::Set(inner) => mentions(inner, name),
        SortName::Product(first, second) => mentions(first, name) || mentions(second, name),
        _ => false,
    }
}

/// The sort a walk inward stops at on the way to the declared sort: the former the field writes
/// around it, `Set(Rose(A))` for that field, so a refusal names what it read.
fn deepest(sort: &SortName, name: &str) -> SortName {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => {
            if mentions(inner, name) {
                sort.clone()
            } else {
                deepest(inner, name)
            }
        }
        SortName::Product(first, second) => {
            if mentions(first, name) {
                sort.clone()
            } else {
                deepest(second, name)
            }
        }
        _ => sort.clone(),
    }
}

/// The measure a recursion descends on: one `Z`-valued expression, or a tuple of them compared
/// lexicographically in the order written, so `(m, n)` is below `(m', n')` when `m < m'`, or
/// `m = m'` and `n < n'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Measure {
    pub components: Vec<Term>,
}

impl Measure {
    /// One component, which is the single measure a declaration wrote before a tuple was one.
    pub fn component(&self) -> Option<&Term> {
        match self.components.as_slice() {
            [only] => Some(only),
            _ => None,
        }
    }

    /// Whether the measure is one expression, so the order it reads is `Induction`'s alone.
    pub fn single(&self) -> bool {
        self.components.len() == 1
    }
}

impl Display for Measure {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.components.as_slice() {
            [only] => write!(f, "{only}"),
            components => {
                let written: Vec<String> = components.iter().map(ToString::to_string).collect();
                write!(f, "({})", written.join(", "))
            }
        }
    }
}

/// A recursion on a stated well-founded relation: `decreasing R well-founded by W`, where `R` is a
/// declared relation of two columns at one sort and `W` is the proved lemma stating that every
/// non-empty subset of the sort has an `R`-minimal element.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationDecrease {
    pub relation: Name,
    pub well_founded: Name,
}

/// What a `decreasing` clause names: a `Z`-valued measure (or a lexicographic tuple of them), or a
/// stated relation with the lemma that proves it well-founded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decreasing {
    Measure(Measure),
    Relation(RelationDecrease),
}

impl Display for Decreasing {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Decreasing::Measure(measure) => write!(f, "{measure}"),
            Decreasing::Relation(relation) => write!(
                f,
                "{} well-founded by {}",
                relation.relation, relation.well_founded
            ),
        }
    }
}

/// A definition by recursion over a matched value, whose arms are its equations; one that
/// recurses beyond a field states a `decreasing` measure or relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: Name,
    pub params: Vec<Param>,
    pub result: Option<SortName>,
    pub matched: Name,
    /// What a recursive call descends on: a `Z` measure, or a stated well-founded relation.
    pub decreasing: Option<Decreasing>,
    pub arms: Vec<Arm>,
}

/// One arm of a `match`: the constructor it is written for, one field pattern per field of that
/// clause in the declaration's order, the flat leaf binders the patterns introduce, and the term
/// or statement the arm yields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub constructor: Name,
    pub patterns: Vec<Pattern>,
    pub binders: Vec<Name>,
    pub body: Body,
}

impl Arm {
    pub fn new(constructor: Name, patterns: Vec<Pattern>, body: Body) -> Arm {
        let binders = Pattern::field_binders(&patterns);
        Arm {
            constructor,
            patterns,
            binders,
            body,
        }
    }

    /// Replace the term or statement this arm yields, keeping the owner of the field in one module.
    pub fn set_body(&mut self, body: Body) {
        self.body = body;
    }
}

/// One equation a definition states, in the order the definition writes its arms: the clause of the
/// matched sort it rewrites, the constructor applied to the arm's binders, and the arm's term or
/// statement — the one reading the kernel's rewrite and the emitted Lean `def` agree on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub constructor: usize,
    pub left: Term,
    pub right: Body,
}

/// The clauses a definition's `match` reads: a `data` line's, the sequence's two, or the integer's two.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Clauses {
    Declared(Data),
    Sequence(SortName),
    Product(SortName, SortName),
    /// The integer's two: `nonpos` is every `k` at most zero, `succ(m)` every `k` one more than a
    /// non-negative `m`.
    Integer,
}

/// The integer's two clause names: every `k` at most zero, and `k = m + 1` at a non-negative `m`.
pub const NONPOSITIVE: &str = "nonpos";
pub const SUCCESSOR: &str = "succ";

impl Clauses {
    /// Whether the clause list is the integer's, whose clauses carry a guard the kernel decides.
    pub fn integer(&self) -> bool {
        matches!(self, Clauses::Integer)
    }

    /// The atoms the clause at `index` assumes: `!0 < k` for `nonpos`, and `0 < k`, `k = m + 1`,
    /// `!(m < 0)` for `succ`. A constructor's clause carries none.
    pub fn guard(&self, index: usize, matched: &Term, fields: &[Term]) -> Vec<Formula> {
        if !self.integer() {
            return Vec::new();
        }
        let zero = Term::Int(0);
        let positive = Formula::Atom(Atom::Lt(zero.clone(), matched.clone()));
        if index == 0 {
            return vec![Formula::Not(positive.boxed())];
        }
        let Some(predecessor) = fields.first().cloned() else {
            return Vec::new();
        };
        let step = Formula::Atom(Atom::Eq(
            matched.clone(),
            Term::Add(predecessor.clone().boxed(), Term::Int(1).boxed()),
        ));
        let nonneg = Formula::Not(Formula::Atom(Atom::Lt(predecessor, zero)).boxed());
        vec![positive, step, nonneg]
    }
}

/// One clause as a `match` reads it: the name an arm writes, and the fields it carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub name: Name,
    pub fields: Vec<Field>,
}

impl Clauses {
    /// The clauses of a declared sort.
    pub fn declared(data: &Data) -> Self {
        Clauses::Declared(data.clone())
    }

    /// The built-in sequence's two clauses, at the element sort the matched parameter names.
    pub fn sequence(element: SortName) -> Self {
        Clauses::Sequence(element)
    }

    /// The product sort's one clause, at its two component sorts.
    pub fn product(left: SortName, right: SortName) -> Self {
        Clauses::Product(left, right)
    }

    /// The name the sort is written at: a declared declaration's own, or the sequence family's word.
    pub fn name(&self) -> &str {
        match self {
            Clauses::Declared(data) => &data.name,
            Clauses::Sequence(_) => SEQUENCE,
            Clauses::Product(..) => "pair",
            Clauses::Integer => "Z",
        }
    }

    /// How many clauses the sort has, which is how many arms a definition writes.
    pub fn count(&self) -> usize {
        match self {
            Clauses::Declared(data) => data.constructors.len(),
            Clauses::Sequence(_) => 2,
            Clauses::Product(..) => 1,
            Clauses::Integer => 2,
        }
    }

    /// The clause at `index`.
    pub fn clause(&self, index: usize) -> Clause {
        match self {
            Clauses::Declared(data) => {
                let constructor = &data.constructors[index];
                Clause {
                    name: constructor.name.clone(),
                    fields: constructor.fields.clone(),
                }
            }
            Clauses::Product(left, right) => {
                let field = |sort: SortName| Field {
                    sort,
                    arguments: Vec::new(),
                    name: None,
                    index_var: None,
                };
                Clause {
                    name: "pair".to_owned(),
                    fields: vec![field(left.clone()), field(right.clone())],
                }
            }
            Clauses::Integer => {
                if index == 0 {
                    return Clause {
                        name: NONPOSITIVE.to_owned(),
                        fields: Vec::new(),
                    };
                }
                Clause {
                    name: SUCCESSOR.to_owned(),
                    fields: vec![Field {
                        sort: SortName::Int,
                        arguments: Vec::new(),
                        name: None,
                        index_var: None,
                    }],
                }
            }
            Clauses::Sequence(element) => {
                if index == 0 {
                    return Clause {
                        name: "nil".to_owned(),
                        fields: Vec::new(),
                    };
                }
                Clause {
                    name: "cons".to_owned(),
                    fields: vec![
                        Field {
                            sort: element.clone(),
                            arguments: Vec::new(),
                            name: None,
                            index_var: None,
                        },
                        Field {
                            sort: SortName::Seq(Box::new(element.clone())),
                            arguments: Vec::new(),
                            name: None,
                            index_var: None,
                        },
                    ],
                }
            }
        }
    }

    /// Every clause, in the order the sort is written: `nil` first, then `cons`.
    pub fn clauses(&self) -> Vec<Clause> {
        (0..self.count()).map(|index| self.clause(index)).collect()
    }

    /// The index of the clause an arm writes, or `None` for a name no clause of the sort has.
    pub fn position(&self, name: &str) -> Option<usize> {
        (0..self.count()).find(|index| self.clause(*index).name == name)
    }

    /// Whether the field at `position` of the clause at `index` carries the matched sort itself, so a
    /// recursive call may step into it: the sequence's tail alone. The integer's `succ` field is the
    /// predecessor, and a call on it is the measure's, which `decreasing` justifies.
    pub fn recurs(&self, index: usize, position: usize) -> bool {
        match self {
            Clauses::Declared(data) => data.constructors[index].fields[position].recurs(data),
            Clauses::Sequence(_) => position == 1,
            Clauses::Product(..) => false,
            Clauses::Integer => false,
        }
    }

    /// The clause at `index` applied to these fields: the term the clause stands for. The integer's two
    /// are the order's, `nonpos` written at the literal zero and `succ(m)` at `m + 1`, so the equations
    /// printed for it are the instances the reduction closes.
    pub fn applied(&self, index: usize, fields: Vec<Term>) -> Term {
        match self {
            Clauses::Declared(data) => data.applied(index, fields),
            Clauses::Product(..) => {
                let mut fields = fields.into_iter();
                let left = fields.next().expect("a pair carries its left component");
                let right = fields.next().expect("a pair carries its right component");
                Term::Pair(left.boxed(), right.boxed())
            }
            Clauses::Integer => {
                if index == 0 {
                    return Term::Int(0);
                }
                let mut fields = fields.into_iter();
                let predecessor = fields.next().expect("succ carries its predecessor");
                Term::Add(predecessor.boxed(), Term::Int(1).boxed())
            }
            Clauses::Sequence(_) => {
                if index == 0 {
                    return Term::Nil;
                }
                let mut fields = fields.into_iter();
                let head = fields.next().expect("cons carries its head");
                let tail = fields.next().expect("cons carries its tail");
                Term::Cons(head.boxed(), tail.boxed())
            }
        }
    }

    /// The clause a term applies, and the fields it carries, or `None` for a term no clause of this
    /// sort builds.
    pub fn of_term(&self, term: &Term) -> Option<(usize, Vec<Term>)> {
        match self {
            Clauses::Declared(data) => {
                let (called, fields) = match term {
                    Term::Call(called, fields) => (called, fields.clone()),
                    Term::Var(called) => (called, Vec::new()),
                    _ => return None,
                };
                let index = data
                    .constructors
                    .iter()
                    .position(|clause| data.term_name(clause) == *called)?;
                Some((index, fields))
            }
            Clauses::Sequence(_) => match term {
                Term::Nil => Some((0, Vec::new())),
                Term::Cons(head, tail) => Some((1, vec![(**head).clone(), (**tail).clone()])),
                _ => None,
            },
            Clauses::Product(..) => match term {
                Term::Pair(left, right) => Some((0, vec![(**left).clone(), (**right).clone()])),
                _ => None,
            },
            // A literal is its own clause; `t + n` is the successor form, whose guard `step` checks.
            Clauses::Integer => match term {
                Term::Int(value) if *value <= 0 => Some((0, Vec::new())),
                Term::Int(value) => Some((1, vec![Term::Int(*value - 1)])),
                Term::Add(addend, increment) => match increment.as_ref() {
                    Term::Int(1) => Some((1, vec![(**addend).clone()])),
                    Term::Int(value) if 1 < *value => Some((
                        1,
                        vec![Term::Add(
                            (**addend).clone().boxed(),
                            Term::Int(value - 1).boxed(),
                        )],
                    )),
                    _ => None,
                },
                _ => None,
            },
        }
    }

    /// The term name of the clause at `index`: a declared constructor's `Sort_clause`, or the built-in
    /// term's own spelling, `nil` and `cons`, and the integer's `nonpos` and `succ`.
    pub fn term_name(&self, index: usize) -> Name {
        match self {
            Clauses::Declared(data) => data.term_name(&data.constructors[index]),
            Clauses::Sequence(_) | Clauses::Product(..) | Clauses::Integer => {
                self.clause(index).name
            }
        }
    }
}

/// The clauses a field sort names from the clauses in hand: the same declared sort, the sequence,
/// the product or the integer. Another declared sort resolves in the kernel's full table.
fn field_clauses(clauses: &Clauses, sort: &SortName) -> Option<Clauses> {
    match (clauses, sort) {
        (Clauses::Declared(data), SortName::Opaque(name))
        | (Clauses::Declared(data), SortName::Applied(name, _))
        | (Clauses::Declared(data), SortName::Indexed(name, _, _))
            if name == &data.name =>
        {
            Some(Clauses::declared(data))
        }
        (_, SortName::Seq(element)) => Some(Clauses::sequence((**element).clone())),
        (_, SortName::Product(left, right)) => {
            Some(Clauses::product((**left).clone(), (**right).clone()))
        }
        (_, SortName::Int) => Some(Clauses::Integer),
        _ => None,
    }
}

fn pattern_term_in(clauses: &Clauses, pattern: &Pattern) -> Term {
    match pattern {
        Pattern::Wild => Term::Var("_".to_owned()),
        Pattern::Name(name) => Term::Var(name.clone()),
        Pattern::Ctor(name, fields) => {
            let Some(index) = clauses.position(name) else {
                return Term::Var(name.clone());
            };
            let clause = clauses.clause(index);
            let terms: Vec<Term> = fields
                .iter()
                .zip(&clause.fields)
                .map(|(field, written)| {
                    let sub =
                        field_clauses(clauses, &written.sort).unwrap_or_else(|| clauses.clone());
                    pattern_term_in(&sub, field)
                })
                .collect();
            clauses.applied(index, terms)
        }
    }
}

impl Function {
    /// The equations this definition states, read against the clauses of the sort its `match` reads:
    /// one per arm, in the order written, and none for an arm no clause of the sort writes. The
    /// kernel's rewrite and the printed form are this list.
    pub fn equations(self, clauses: &Clauses) -> Vec<Equation> {
        let mut equations = Vec::new();
        for arm in self.arms {
            let Some(constructor) = clauses.position(&arm.constructor) else {
                continue;
            };
            let fields: Vec<Term> = arm
                .patterns
                .iter()
                .map(|pattern| pattern_term_in(clauses, pattern))
                .collect();
            let left = clauses.applied(constructor, fields);
            equations.push(Equation {
                constructor,
                left,
                right: arm.body,
            });
        }
        equations
    }

    /// Whether the definition writes no result sort, so its name is a term former at no sort that
    /// stands where a statement does.
    pub fn is_predicate(&self) -> bool {
        self.result.is_none()
    }

    /// The parameter the `match` reads, and its position among the parameters: the argument a
    /// recursive call is smaller than.
    pub fn matched_position(&self) -> Option<usize> {
        self.params
            .iter()
            .position(|param| param.name() == self.matched)
    }
}

impl Display for Function {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let decreasing = match &self.decreasing {
            Some(decreasing) => format!(" decreasing {decreasing}"),
            None => String::new(),
        };
        match &self.result {
            Some(result) => writeln!(
                f,
                "def {}({}) : {result}{decreasing} =",
                self.name,
                params_text(&self.params)
            )?,
            None => writeln!(
                f,
                "def {}({}){decreasing} =",
                self.name,
                params_text(&self.params)
            )?,
        }
        writeln!(f, "  match {} with", self.matched)?;
        for arm in &self.arms {
            let head = if arm.patterns.is_empty() {
                arm.constructor.clone()
            } else {
                format!(
                    "{}({})",
                    arm.constructor,
                    Pattern::fields_text(&arm.patterns)
                )
            };
            let body = match &arm.body {
                Body::Term(term) if matches!(term, Term::Match(..)) => format!("({term})"),
                _ => arm.body.to_string(),
            };
            writeln!(f, "  | {head} => {body}")?;
        }
        Ok(())
    }
}

/// A quotient of a declared sort by a checked equivalence relation: the quotient sort, its class
/// map, and the three obligation proofs that discharge the equivalence laws, first-order, with the
/// canonical-form obligation when the declaration states one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quotient {
    pub name: Name,
    pub params: Vec<Name>,
    pub value_params: Vec<IndexParam>,
    pub base: SortName,
    pub relation: Name,
    pub map: Name,
    pub refl: QuotientObligation,
    pub symm: QuotientObligation,
    pub trans: QuotientObligation,
    pub canon: Option<QuotientCanon>,
}

/// The optional canonical-form obligation: the predicate, a definition of one variable over the
/// base sort, and its two laws, the existence `exists` and the uniqueness `unique`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientCanon {
    pub predicate: Name,
    pub exists: QuotientObligation,
    pub unique: QuotientObligation,
}

impl Quotient {
    /// The one generated law fact of the quotient declaration: `q(a) = q(b) <=> R(a, b)`.
    pub fn law_name(&self) -> Name {
        format!("{}_q_eq", self.name)
    }
}

/// One equivalence obligation: the formula it states, and the proved lemma that discharges it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientObligation {
    pub statement: Formula,
    pub lemma: Name,
}

impl Display for Quotient {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut written = self.params.clone();
        for parameter in &self.value_params {
            written.push(format!("{} : {}", parameter.name, parameter.sort));
        }
        write!(
            f,
            "quotient {}{}X = {}, R = {}, q = {})\n  refl: {} by {}\n  symm: {} by {}\n  trans: {} by {}",
            self.name,
            if written.is_empty() {
                "(".to_owned()
            } else {
                format!("({}; ", written.join(", "))
            },
            self.base,
            self.relation,
            self.map,
            self.refl.statement,
            self.refl.lemma,
            self.symm.statement,
            self.symm.lemma,
            self.trans.statement,
            self.trans.lemma,
        )?;
        if let Some(canon) = &self.canon {
            write!(
                f,
                "\n  canon: {}\n  canon_exists: {} by {}\n  canon_unique: {} by {}",
                canon.predicate,
                canon.exists.statement,
                canon.exists.lemma,
                canon.unique.statement,
                canon.unique.lemma,
            )?;
        }
        Ok(())
    }
}

/// An inductively defined relation: the least set of tuples closed under its clauses, first-order
/// because the name is a term former for statements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub name: Name,
    /// The relation parameters (`R/2`) and the columns (`a : List`), in order.
    pub params: Vec<Param>,
    pub clauses: Vec<RelationClause>,
}

/// One clause: its name, the variables it binds, its premises, and its tuple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationClause {
    pub name: Name,
    /// The variables no column gives a sort.
    pub binders: Vec<(Name, SortName)>,
    pub premises: Vec<Formula>,
    /// The conclusion's arguments, in the declaration's order.
    pub args: Vec<Term>,
}

impl Relation {
    /// The parameters that are relations, in the order written: a clause reads one as a statement.
    pub fn predicates(&self) -> impl Iterator<Item = (&Name, usize)> {
        self.params.iter().filter_map(|param| match param {
            Param::Predicate { name, arity } => Some((name, *arity)),
            Param::Value { .. } => None,
        })
    }

    /// The columns: the value parameters, each at the sort it declares. A relation's tuple is one
    /// value per column, so this is its arity and the sorts its applications are read at.
    pub fn columns(&self) -> Vec<(&Name, Option<&SortName>)> {
        self.params
            .iter()
            .filter_map(|param| match param {
                Param::Value { name, sort } => Some((name, sort.as_ref())),
                Param::Predicate { .. } => None,
            })
            .collect()
    }

    /// How many values a tuple of the relation holds.
    pub fn arity(&self) -> usize {
        self.params
            .iter()
            .filter(|param| matches!(param, Param::Value { .. }))
            .count()
    }

    /// The statement the relation is applied to these arguments: `Reachable(R, a, b)`.
    pub fn applied(&self, args: Vec<Term>) -> Formula {
        Formula::Atom(Atom::Call(self.name.clone(), args))
    }
}

impl Display for Relation {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(f, "relation {}({}) =", self.name, params_text(&self.params))?;
        for clause in &self.clauses {
            write!(f, "  | {}", clause.name)?;
            if !clause.binders.is_empty() {
                let written: Vec<String> = clause
                    .binders
                    .iter()
                    .map(|(name, sort)| format!("{name} : {sort}"))
                    .collect();
                write!(f, "({})", written.join(", "))?;
            }
            write!(f, ": ")?;
            if !clause.premises.is_empty() {
                let written: Vec<String> = clause
                    .premises
                    .iter()
                    .map(|premise| match premise {
                        Formula::Imply(..) | Formula::All(..) | Formula::Some(..) => {
                            format!("({premise})")
                        }
                        other => other.to_string(),
                    })
                    .collect();
                write!(f, "{} => ", written.join(" && "))?;
            }
            writeln!(f, "{}", self.applied(clause.args.clone()))?;
        }
        Ok(())
    }
}

/// A sort in a signature: a row, a former, a declared carrier or a declared sort at its arguments.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SortName {
    Int,
    Rat,
    Real,
    Complex,
    Any,
    Seq(Box<SortName>),
    Set(Box<SortName>),
    Product(Box<SortName>, Box<SortName>),
    Opaque(Name),
    /// A declared sort at the sorts it is written at: `Rose(A)`, and `Bag(Rose(A))` inside it.
    Applied(Name, Vec<SortName>),
    /// An indexed family at its sort parameters and value index: `Vec(A, n)`.
    Indexed(Name, Vec<SortName>, Vec<Term>),
}

/// The word the sequence family is written with: `Seq T` is one sort, and the word is its name.
pub const SEQUENCE: &str = "Seq";

/// The word the power-set family is written with: `Set T` is one sort, and the word is its name.
pub const POWER: &str = "Set";

impl SortName {
    /// The word a sort's name is written with: a row's own, a family's, or a declared sort's, which is
    /// the name a declaration takes. `Display` spells every one of them with this word, and `None` is
    /// the one form no name writes, a product.
    pub fn written_name(&self) -> Option<&str> {
        match self {
            SortName::Seq(_) => Some(SEQUENCE),
            SortName::Set(_) => Some(POWER),
            SortName::Product(..) => None,
            SortName::Opaque(name) | SortName::Applied(name, _) | SortName::Indexed(name, _, _) => {
                Some(name)
            }
            named => Some(
                crate::sort::row(named)
                    .expect("a named sort is one row")
                    .name,
            ),
        }
    }
}

impl Display for SortName {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
                let row = crate::sort::row(self).expect("a named sort is one row");
                f.pad(row.name)
            }
            SortName::Seq(inner) => write!(f, "{SEQUENCE} {}", nested(inner)),
            SortName::Set(inner) => write!(f, "{POWER} {}", nested(inner)),
            SortName::Product(left, right) => write!(f, "{} * {}", nested(left), nested(right)),
            SortName::Opaque(name) => f.pad(name),
            SortName::Applied(name, args) => {
                let written: Vec<String> = args.iter().map(ToString::to_string).collect();
                write!(f, "{name}({})", written.join(", "))
            }
            SortName::Indexed(name, args, terms) => {
                let mut written: Vec<String> = args.iter().map(ToString::to_string).collect();
                written.extend(terms.iter().map(ToString::to_string));
                write!(f, "{name}({})", written.join(", "))
            }
        }
    }
}

/// A sort written inside a larger one: a product is in parentheses wherever a constructor's argument
/// or a product's own operand holds it, so the printed form parses back to the tree it came from.
fn nested(sort: &SortName) -> String {
    match sort {
        SortName::Product(..) => format!("({sort})"),
        other => other.to_string(),
    }
}

/// A declared carrier: `opaque Group : Type from: lean:Algebra.Group`, whose name is both the sort a
/// signature takes and the set constant a quantifier reaches, as `Rat` names both.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opaque {
    pub name: Name,
    /// The Lean type that is the carrier, when a `from:` clause names one.
    pub from: Option<Source>,
}

impl Display for Opaque {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "opaque {} : Type", self.name)?;
        match &self.from {
            Some(source) => write!(f, " from: {source}"),
            None => Ok(()),
        }
    }
}

/// A carrier the parameter of a declared sort binds: `carrier A` names the parameter `A` of the
/// built-in sequence declaration, so a file can state its laws over `Seq(A)` without an `opaque`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carrier {
    pub name: Name,
}

impl Display for Carrier {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "carrier {}", self.name)
    }
}

/// A sort alias: `sort V0(A) = Vec(A, Nat_zero)` names a sort for reuse. The alias is transparent:
/// the kernel expands it at its arguments before sorting or checking, and the emission writes the
/// expansion in every position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SortAlias {
    pub name: Name,
    pub params: Vec<Name>,
    pub target: SortName,
}

impl Display for SortAlias {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.params.is_empty() {
            write!(f, "sort {} = {}", self.name, self.target)
        } else {
            write!(
                f,
                "sort {}({}) = {}",
                self.name,
                self.params.join(", "),
                self.target
            )
        }
    }
}

/// A function symbol: a name and the number sorts it takes and returns. It is trusted to denote a
/// function of exactly this signature, so it is part of the trusted base and is never unfolded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub name: Name,
    pub arguments: Vec<SortName>,
    pub result: SortName,
    /// The Lean definition that is what the symbol means, when a `from:` clause names one.
    pub from: Option<Source>,
}

impl Symbol {
    /// The sorts a use of the symbol must match, the result last.
    pub fn sorts(&self) -> Vec<SortName> {
        let mut sorts = self.arguments.clone();
        sorts.push(self.result.clone());
        sorts
    }
}

impl Display for Symbol {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let sorts: Vec<String> = self.sorts().iter().map(ToString::to_string).collect();
        write!(f, "symbol {} : {}", self.name, sorts.join(" -> "))?;
        match &self.from {
            Some(source) => write!(f, " from: {source}"),
            None => Ok(()),
        }
    }
}

/// An uninterpreted predicate: a name and the number sorts its arguments have. It is trusted to
/// denote a relation of exactly this signature, so an application is a statement and never a term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Predicate {
    pub name: Name,
    pub arguments: Vec<SortName>,
    /// The Lean definition that is what the predicate means, when a `from:` clause names one.
    pub from: Option<Source>,
}

impl Display for Predicate {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.arguments.is_empty() {
            write!(f, "predicate {}", self.name)?;
        } else {
            let sorts: Vec<String> = self.arguments.iter().map(ToString::to_string).collect();
            write!(f, "predicate {} : {}", self.name, sorts.join(" -> "))?;
        }
        match &self.from {
            Some(source) => write!(f, " from: {source}"),
            None => Ok(()),
        }
    }
}

/// Where a `use` path starts, as Rust writes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Start {
    Crate,
    This,
    Up(u32),
}

/// A path a `use` line names: the module, then the symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub start: Start,
    pub segments: Vec<Name>,
}

/// A macro. Unfolded by the checker, never proved, so a `Def` cannot introduce an assumption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Def {
    pub name: Name,
    pub params: Vec<Param>,
    pub result: Option<SortName>,
    pub body: Body,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    Formula(Formula),
    Term(Term),
}

impl Display for Body {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Body::Formula(formula) => write!(f, "{formula}"),
            Body::Term(term) => write!(f, "{term}"),
        }
    }
}

/// Where an imported claim comes from: a system, the identifier it names there, and the byte offset
/// the parser found the token at, so a verb reporting a position reads it rather than the grammar
/// again. The offset is not part of the token, and is not printed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    pub system: String,
    pub identifier: String,
    pub offset: usize,
}

impl Display for Source {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.system, self.identifier)
    }
}

/// A lemma: a statement with parameters and premises, and either a proof the checker replays or a
/// source it is imported from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma {
    pub name: Name,
    pub params: Vec<Param>,
    pub given: Vec<Given>,
    pub prove: Formula,
    pub body: LemmaBody,
}

impl Lemma {
    /// Whether the parser made this from an `example:`: the generated name carries the fresh-name
    /// separator, so no surface identifier can spell it and nothing can cite it.
    pub fn is_example(&self) -> bool {
        self.name.starts_with("example?")
    }
}

/// How a lemma comes to be known: a claim is proved here, attributed elsewhere, or taken as true.
/// This is the wire format, so `Both` records what a file wrote and the kernel is what refuses it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LemmaBody {
    Proof(Proof),
    Import(Source),
    Both {
        proof: Proof,
        source: Source,
    },
    /// An `axiom`: a statement the tree assumes, cited exactly as a proved lemma is.
    Axiom,
}

impl LemmaBody {
    /// The citation this body carries, if it carries one: `Import` and `Both` do, `Proof` does not.
    /// The one read of which bodies are attributed, so the audit and the verifier cannot disagree.
    pub fn source(&self) -> Option<&Source> {
        match self {
            LemmaBody::Import(source) | LemmaBody::Both { source, .. } => Some(source),
            LemmaBody::Proof(_) | LemmaBody::Axiom => None,
        }
    }
}

/// A parameter is a set or integer the caller supplies, or a predicate the caller supplies. A value
/// may declare its sort, as `symbol` and `predicate` do; one that does not keeps the `?n` its first
/// use pins, so the declaration is polymorphic in that parameter's sort until a body decides it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Param {
    Value { name: Name, sort: Option<SortName> },
    Predicate { name: Name, arity: usize },
}

impl Param {
    /// The name the parameter binds, whichever kind it is: the one a citation names.
    pub fn name(&self) -> &str {
        match self {
            Param::Value { name, .. } | Param::Predicate { name, .. } => name,
        }
    }
}

/// A premise of a lemma, numbered from one so a step cites it the same way it cites a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    pub number: u32,
    pub formula: Formula,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub locals: Vec<Def>,
    pub steps: Vec<Step>,
}

/// One line of a proof: a statement, and the reason it holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub number: u32,
    pub statement: Formula,
    pub justification: Justification,
}

/// A step's reason: a rule over earlier statements, an instance of a lemma, or the primitive a step
/// invokes in its own name. A rule's arguments are the schema parameters it supplies, as a
/// citation's are: `data_induction(1, 2, P = ...)` names the predicate it induces on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Justification {
    Rule {
        rule: Rule,
        refs: Vec<Ref>,
        terms: Vec<Term>,
        arguments: Vec<Argument>,
    },
    Cite {
        lemma: Name,
        refs: Vec<Ref>,
        arguments: Vec<Argument>,
    },
    Block {
        rule: Rule,
        refs: Vec<Ref>,
        blocks: Vec<Proof>,
        arguments: Vec<Argument>,
    },
    Invoked {
        primitive: PrimitiveId,
        refs: Vec<Ref>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Argument {
    pub param: Name,
    pub value: Value,
}

impl Argument {
    /// The hole this argument writes: a hole is its name written against itself, `l = l`, so a
    /// citation states the order the parameter applies its holes. No other argument is a hole.
    pub fn hole(&self) -> Option<&Name> {
        let named = match &self.value {
            Value::Term(Term::Var(name)) => name,
            Value::Formula(Formula::Atom(Atom::Call(name, args))) if args.is_empty() => name,
            _ => return None,
        };
        (named == &self.param).then_some(&self.param)
    }
}

/// One argument a citation supplies to a declared parameter, and the holes written after it when it
/// fills a predicate parameter, in the order the parameter applies them: a hole follows the argument
/// it belongs to, before the next parameter's argument.
#[derive(Clone, Debug)]
pub struct Supplied<'a> {
    pub param: &'a Param,
    pub argument: &'a Argument,
    pub holes: Vec<Name>,
}

/// A citation's arguments read against the parameters it declares: the parameter arguments in the
/// order written, each predicate one with its holes. A name that fills no parameter and writes no
/// hole, a repeat, and a hole after no predicate argument are refused.
pub fn supplied<'a>(
    lemma: &str,
    params: &'a [Param],
    arguments: &'a [Argument],
) -> Result<Vec<Supplied<'a>>, String> {
    let mut supplied: Vec<Supplied<'a>> = Vec::new();
    for argument in arguments {
        let Some(param) = params.iter().find(|param| param.name() == argument.param) else {
            let Some(hole) = argument.hole() else {
                return Err(format!("{lemma} has no parameter {}", argument.param));
            };
            let Some(holds) = supplied
                .last_mut()
                .filter(|held| matches!(held.param, Param::Predicate { .. }))
            else {
                return Err(format!("{lemma} has no parameter {}", argument.param));
            };
            holds.holes.push(hole.clone());
            continue;
        };
        if supplied
            .iter()
            .any(|held| held.argument.param == argument.param)
        {
            return Err(format!(
                "{lemma}'s parameter {} is cited twice, and one parameter is one argument",
                argument.param
            ));
        }
        supplied.push(Supplied {
            param,
            argument,
            holes: Vec::new(),
        });
    }
    Ok(supplied)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Term(Term),
    Formula(Formula),
}

/// A statement in scope: a premise of the lemma, or an earlier step of the current block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ref {
    Given(u32),
    Step(u32),
}

/// The kernel's closed rule list. A name outside this list cannot appear in a justification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Rule {
    Hypothesis,
    ModusPonens,
    ImplyIntro,
    AndIntro,
    AndElimL,
    AndElimR,
    OrIntroL,
    OrIntroR,
    OrElim,
    AllIntro,
    AllElim,
    SomeIntro,
    SomeElim,
    NotIntro,
    NotElim,
    ExFalso,
    EqRefl,
    SetExt,
    Arith,
    RatArith,
    Ring,
    WellOrdering,
    ZIn,
    Duality,
    EqSubst,
    Classical,
    ComprehendIn,
    ComprehendOut,
    TheIntro,
    Suppose,
    Intro,
    Witness,
    /// A declared sort's three: its constructors are injective and disjoint, and the sort is its
    /// initial algebra. A relation's elimination is its own recursor, one given per clause.
    DataInj,
    DataDisjoint,
    DataInduction,
    RelationInduction,
    WellFoundedInduction,
    QuotientLift,
}

/// The stable id a primitive is known by: a rule's spelling, an import's or an `axiom`'s name, and
/// the one spelling no rule carries. The field is private, and `Rule::primitive`,
/// `PrimitiveId::imported`, `PrimitiveId::axiom` and `PrimitiveId::nlinarith` are its constructors.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PrimitiveId(Id);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Id {
    Spelling(&'static str),
    Imported(Name),
    Axiom(Name),
}

impl PrimitiveId {
    /// The spelling of the one primitive a step invokes in its own name, which no rule carries.
    pub const INVOKED: &'static str = "nlinarith";

    /// The id of an import: the name it was declared under.
    pub fn imported(name: &Name) -> Self {
        PrimitiveId(Id::Imported(name.clone()))
    }

    /// The id of an `axiom` declaration: the name it was declared under, so a proof that cites one
    /// stands on an assumed statement rather than on nothing.
    pub fn axiom(name: &Name) -> Self {
        PrimitiveId(Id::Axiom(name.clone()))
    }

    /// `nlinarith`'s id, the one no rule reads: the parser, the printer and the registry read
    /// `INVOKED` as the one source of the word, so a step and its audit line spell it alike.
    pub fn nlinarith() -> Self {
        PrimitiveId(Id::Spelling(PrimitiveId::INVOKED))
    }

    /// The id a step invokes, when `name` is the spelling a step may invoke. Every other name after
    /// `by` is a rule's or a lemma's, so this is the whole of the grammar's fourth form.
    pub fn invoked(name: &str) -> Option<Self> {
        (name == PrimitiveId::INVOKED).then(PrimitiveId::nlinarith)
    }
}

impl Display for PrimitiveId {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Id::Spelling(spelling) => f.pad(spelling),
            Id::Imported(name) | Id::Axiom(name) => f.pad(name),
        }
    }
}

impl Rule {
    /// Every rule, in the order the documentation lists them.
    pub const ALL: [Rule; 38] = [
        Rule::Hypothesis,
        Rule::ModusPonens,
        Rule::ImplyIntro,
        Rule::AndIntro,
        Rule::AndElimL,
        Rule::AndElimR,
        Rule::OrIntroL,
        Rule::OrIntroR,
        Rule::OrElim,
        Rule::AllIntro,
        Rule::AllElim,
        Rule::SomeIntro,
        Rule::SomeElim,
        Rule::NotIntro,
        Rule::NotElim,
        Rule::ExFalso,
        Rule::EqRefl,
        Rule::SetExt,
        Rule::Arith,
        Rule::RatArith,
        Rule::Ring,
        Rule::WellOrdering,
        Rule::ZIn,
        Rule::Duality,
        Rule::EqSubst,
        Rule::Classical,
        Rule::ComprehendIn,
        Rule::TheIntro,
        Rule::ComprehendOut,
        Rule::Suppose,
        Rule::Intro,
        Rule::Witness,
        Rule::DataInj,
        Rule::DataDisjoint,
        Rule::DataInduction,
        Rule::RelationInduction,
        Rule::WellFoundedInduction,
        Rule::QuotientLift,
    ];

    /// The one spelling of a rule, shared by the parser and the printer.
    pub fn spelling(self) -> &'static str {
        match self {
            Rule::Hypothesis => "hypothesis",
            Rule::ModusPonens => "modus_ponens",
            Rule::ImplyIntro => "imply_intro",
            Rule::AndIntro => "and_intro",
            Rule::AndElimL => "and_elim_l",
            Rule::AndElimR => "and_elim_r",
            Rule::OrIntroL => "or_intro_l",
            Rule::OrIntroR => "or_intro_r",
            Rule::OrElim => "or_elim",
            Rule::AllIntro => "all_intro",
            Rule::AllElim => "all_elim",
            Rule::SomeIntro => "some_intro",
            Rule::SomeElim => "some_elim",
            Rule::NotIntro => "not_intro",
            Rule::NotElim => "not_elim",
            Rule::ExFalso => "ex_falso",
            Rule::EqRefl => "eq_refl",
            Rule::SetExt => "set_ext",
            Rule::Arith => "arith",
            Rule::RatArith => "rat_arith",
            Rule::Ring => "ring",
            Rule::WellOrdering => "well_ordering",
            Rule::ZIn => "z_in",
            Rule::Duality => "duality",
            Rule::EqSubst => "eq_subst",
            Rule::Classical => "classical",
            Rule::ComprehendIn => "comprehend_in",
            Rule::ComprehendOut => "comprehend_out",
            Rule::TheIntro => "the_intro",
            Rule::Suppose => "suppose",
            Rule::Intro => "intro",
            Rule::Witness => "witness",
            Rule::DataInj => "data_inj",
            Rule::DataDisjoint => "data_disjoint",
            Rule::DataInduction => "data_induction",
            Rule::RelationInduction => "relation_induction",
            Rule::WellFoundedInduction => "well_founded_induction",
            Rule::QuotientLift => "quotient_lift",
        }
    }

    pub fn of_spelling(name: &str) -> Option<Rule> {
        Rule::ALL.into_iter().find(|rule| rule.spelling() == name)
    }

    /// Whether the owning step names the fact its block eliminates.
    pub fn cites(self) -> bool {
        matches!(self, Rule::SomeElim | Rule::OrElim)
    }

    /// Whether the rule reads a schema argument: `data_induction`'s one `P`, and
    /// `well_founded_induction`'s two names.
    pub fn takes_arguments(self) -> bool {
        matches!(self, Rule::DataInduction | Rule::WellFoundedInduction)
    }

    /// Whether the rule's arguments name declarations instead of supplying statements: a
    /// well-foundedness lemma is no term of the language, so the rule reads the name it is written
    /// as and the kernel looks the declaration up.
    pub fn takes_names(self) -> bool {
        matches!(self, Rule::WellFoundedInduction)
    }

    /// The primitive the rule reads, and `None` when the rule is an inference. Total: a new rule
    /// does not compile until it is classified here.
    pub fn primitive(self) -> Option<PrimitiveId> {
        match self {
            Rule::Arith | Rule::RatArith | Rule::Ring | Rule::WellOrdering => {
                Some(PrimitiveId(Id::Spelling(self.spelling())))
            }
            Rule::Hypothesis
            | Rule::ModusPonens
            | Rule::ImplyIntro
            | Rule::AndIntro
            | Rule::AndElimL
            | Rule::AndElimR
            | Rule::OrIntroL
            | Rule::OrIntroR
            | Rule::OrElim
            | Rule::AllIntro
            | Rule::AllElim
            | Rule::SomeIntro
            | Rule::SomeElim
            | Rule::NotIntro
            | Rule::NotElim
            | Rule::ExFalso
            | Rule::EqRefl
            | Rule::SetExt
            | Rule::ZIn
            | Rule::Duality
            | Rule::EqSubst
            | Rule::Classical
            | Rule::ComprehendIn
            | Rule::ComprehendOut
            | Rule::TheIntro
            | Rule::Suppose
            | Rule::Intro
            | Rule::Witness
            | Rule::DataInj
            | Rule::DataDisjoint
            | Rule::DataInduction
            | Rule::RelationInduction
            | Rule::WellFoundedInduction
            | Rule::QuotientLift => None,
        }
    }

    /// How many nested proofs the rule reads.
    pub fn blocks(self) -> usize {
        match self {
            Rule::OrElim => 2,
            Rule::ImplyIntro | Rule::NotIntro | Rule::AllIntro | Rule::SomeElim => 1,
            Rule::Hypothesis
            | Rule::ModusPonens
            | Rule::AndIntro
            | Rule::AndElimL
            | Rule::AndElimR
            | Rule::OrIntroL
            | Rule::OrIntroR
            | Rule::AllElim
            | Rule::SomeIntro
            | Rule::NotElim
            | Rule::ExFalso
            | Rule::EqRefl
            | Rule::SetExt
            | Rule::Arith
            | Rule::RatArith
            | Rule::Ring
            | Rule::WellOrdering
            | Rule::ZIn
            | Rule::Duality
            | Rule::EqSubst
            | Rule::Classical
            | Rule::ComprehendIn
            | Rule::ComprehendOut
            | Rule::TheIntro
            | Rule::Suppose
            | Rule::Intro
            | Rule::Witness
            | Rule::DataInj
            | Rule::DataDisjoint
            | Rule::DataInduction
            | Rule::RelationInduction
            | Rule::WellFoundedInduction
            | Rule::QuotientLift => 0,
        }
    }
}

impl Display for Rule {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.spelling())
    }
}

impl Display for Ref {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Ref::Given(number) => write!(f, "given {number}"),
            Ref::Step(number) => write!(f, "{number}"),
        }
    }
}

impl Display for Decl {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Decl::Def(def) => write!(
                f,
                "def {}{} = {}",
                header(&def.name, &def.params),
                match &def.result {
                    Some(sort) => format!(" : {sort}"),
                    None => String::new(),
                },
                match &def.body {
                    Body::Formula(formula) => formula.to_string(),
                    Body::Term(term) => term.to_string(),
                }
            ),
            Decl::Module(name) => write!(f, "mod {name};"),
            Decl::Use(path) => write!(f, "use {path};"),
            Decl::Symbol(symbol) => write!(f, "{symbol}"),
            Decl::Predicate(predicate) => write!(f, "{predicate}"),
            Decl::Opaque(opaque) => write!(f, "{opaque}"),
            Decl::Carrier(carrier) => write!(f, "{carrier}"),
            Decl::Alias(alias) => write!(f, "{alias}"),
            Decl::Data(data) => write!(f, "{data}"),
            Decl::Function(function) => write!(f, "{function}"),
            Decl::Relation(relation) => write!(f, "{relation}"),
            Decl::Quotient(quotient) => write!(f, "{quotient}"),
            Decl::Lemma(lemma) => {
                let axiom = matches!(lemma.body, LemmaBody::Axiom);
                let head = if axiom {
                    format!("axiom {}", header(&lemma.name, &lemma.params))
                } else if lemma.is_example() {
                    format!("example{}", header("", &lemma.params))
                } else {
                    format!("lemma {}", header(&lemma.name, &lemma.params))
                };
                writeln!(f, "{head}:")?;
                for given in &lemma.given {
                    writeln!(f, "  given {}: {}", given.number, given.formula)?;
                }
                if axiom {
                    writeln!(f, "  {}", lemma.prove)?;
                } else {
                    writeln!(f, "  prove: {}", lemma.prove)?;
                }
                match &lemma.body {
                    LemmaBody::Axiom => Ok(()),
                    LemmaBody::Proof(proof) => write!(f, "  {proof}"),
                    LemmaBody::Import(source) => write!(f, "  source: {source}"),
                    LemmaBody::Both { proof, source } => {
                        writeln!(f, "  source: {source}")?;
                        write!(f, "  {proof}")
                    }
                }
            }
        }
    }
}

fn header(name: &str, params: &[Param]) -> String {
    if params.is_empty() {
        return name.to_owned();
    }
    format!("{name}({})", params_text(params))
}

fn params_text(params: &[Param]) -> String {
    let list: Vec<String> = params
        .iter()
        .map(|param| match param {
            Param::Value { name, sort: None } => name.clone(),
            Param::Value {
                name,
                sort: Some(sort),
            } => format!("{name} : {sort}"),
            Param::Predicate { name, arity } => format!("{name}/{arity}"),
        })
        .collect();
    list.join(", ")
}

impl Display for Proof {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(f, "proof:")?;
        for local in &self.locals {
            writeln!(f, "  let {}", local)?;
        }
        write_steps(f, &self.steps, 1)
    }
}

impl Display for Def {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} = {}",
            header(&self.name, &self.params),
            match &self.body {
                Body::Formula(formula) => formula.to_string(),
                Body::Term(term) => term.to_string(),
            }
        )
    }
}

fn write_steps(f: &mut Formatter<'_>, steps: &[Step], depth: usize) -> fmt::Result {
    let pad = "  ".repeat(depth);
    for step in steps {
        writeln!(
            f,
            "{pad}{}. {} by {}",
            step.number, step.statement, step.justification
        )?;
        if let Justification::Block { blocks, .. } = &step.justification {
            for block in blocks {
                for local in &block.locals {
                    writeln!(f, "{pad}  let {}", local)?;
                }
                write_steps(f, &block.steps, depth + 1)?;
                writeln!(f, "{pad}  end")?;
            }
        }
    }
    Ok(())
}

impl Display for Value {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Value::Term(term) => write!(f, "{term}"),
            Value::Formula(formula) => write!(f, "{formula}"),
        }
    }
}

impl Display for Justification {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Justification::Rule {
                rule,
                refs,
                terms,
                arguments,
            } => {
                write!(f, "{rule}")?;
                write_list(f, refs, arguments)?;
                for term in terms {
                    write!(f, " [{term}]")?;
                }
                Ok(())
            }
            Justification::Cite {
                lemma,
                refs,
                arguments,
            } => {
                let parts = list(refs, arguments);
                write!(f, "{lemma}({})", parts.join(", "))
            }
            Justification::Block {
                rule,
                refs,
                arguments,
                ..
            } => {
                write!(f, "{rule}")?;
                write_list(f, refs, arguments)
            }
            Justification::Invoked { primitive, refs } => {
                write!(f, "{primitive}")?;
                write_list(f, refs, &[])
            }
        }
    }
}

/// The steps a justification names and the schema arguments it supplies, as one parenthesis list.
fn list(refs: &[Ref], arguments: &[Argument]) -> Vec<String> {
    let mut parts: Vec<String> = refs.iter().map(Ref::to_string).collect();
    for argument in arguments {
        parts.push(format!("{} = {}", argument.param, argument.value));
    }
    parts
}

fn write_list(f: &mut Formatter<'_>, refs: &[Ref], arguments: &[Argument]) -> fmt::Result {
    let parts = list(refs, arguments);
    if parts.is_empty() {
        return Ok(());
    }
    write!(f, "({})", parts.join(", "))
}

impl Display for Path {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.start {
            Start::Crate => write!(f, "crate")?,
            Start::This => write!(f, "self")?,
            Start::Up(0) => write!(f, "self")?,
            Start::Up(times) => {
                write!(f, "super")?;
                for _ in 1..times {
                    write!(f, "::super")?;
                }
            }
        }
        for segment in &self.segments {
            write!(f, "::{segment}")?;
        }
        Ok(())
    }
}

fn term_mentions(term: &Term, name: &str) -> bool {
    match term {
        Term::Var(named) | Term::Opaque(named) => named == name,
        Term::Call(_, args) | Term::Apply(_, args) => {
            args.iter().any(|arg| term_mentions(arg, name))
        }
        Term::Add(a, b)
        | Term::Mul(a, b)
        | Term::Sub(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b)
        | Term::PairSet(a, b)
        | Term::Pair(a, b)
        | Term::Cons(a, b)
        | Term::Append(a, b)
        | Term::Repeat(a, b) => term_mentions(a, name) || term_mentions(b, name),
        Term::Nth(a, b, c) => {
            term_mentions(a, name) || term_mentions(b, name) || term_mentions(c, name)
        }
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => term_mentions(inner, name),
        Term::Seq(sort) => sort_mentions(sort, name),
        Term::Gfold(a, b, c, d) => [a, b, c, d].iter().any(|term| term_mentions(term, name)),
        Term::Powers(a, b, c, d, e) => [a, b, c, d, e].iter().any(|term| term_mentions(term, name)),
        Term::OfFn(count, index) => term_mentions(count, name) || term_mentions(&index.body, name),
        Term::Filter(sequence, entry) => {
            term_mentions(sequence, name) || formula_mentions(&entry.body, name)
        }
        Term::The(described, fallback) => {
            formula_mentions(&described.body, name) || term_mentions(fallback, name)
        }
        Term::Cond(condition, first, second) => {
            formula_mentions(condition, name)
                || term_mentions(first, name)
                || term_mentions(second, name)
        }
        Term::Fold(sequence, identity, bind) => {
            term_mentions(sequence, name)
                || term_mentions(identity, name)
                || term_mentions(&bind.body, name)
        }
        Term::Match(scrutinee, arms) => {
            term_mentions(scrutinee, name) || arms.iter().any(|arm| term_mentions(&arm.term, name))
        }
        Term::Let(bind) => term_mentions(&bind.value, name) || term_mentions(&bind.body, name),
        Term::Absurd => false,
        Term::Comprehend(bind) => {
            term_mentions(&bind.set, name) || formula_mentions(&bind.body, name)
        }
        _ => false,
    }
}

fn sort_mentions(sort: &SortName, name: &str) -> bool {
    match sort {
        SortName::Opaque(written) => written == name,
        SortName::Applied(written, args) => {
            written == name || args.iter().any(|arg| sort_mentions(arg, name))
        }
        SortName::Indexed(written, args, terms) => {
            written == name
                || args.iter().any(|arg| sort_mentions(arg, name))
                || terms.iter().any(|term| term_mentions(term, name))
        }
        SortName::Seq(inner) | SortName::Set(inner) => sort_mentions(inner, name),
        SortName::Product(a, b) => sort_mentions(a, name) || sort_mentions(b, name),
        _ => false,
    }
}

fn formula_mentions(formula: &Formula, name: &str) -> bool {
    match formula {
        Formula::Atom(atom) => match atom {
            Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
                term_mentions(a, name) || term_mentions(b, name)
            }
            Atom::Call(_, args) => args.iter().any(|arg| term_mentions(arg, name)),
            Atom::Falsum => false,
        },
        Formula::Not(inner) => formula_mentions(inner, name),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            formula_mentions(a, name) || formula_mentions(b, name)
        }
        Formula::All(bind) | Formula::Some(bind) => {
            term_mentions(&bind.set, name) || formula_mentions(&bind.body, name)
        }
        Formula::Let(bind) => {
            term_mentions(&bind.value, name) || formula_mentions(&bind.body, name)
        }
    }
}

/// The constructor a declared sort's term name writes, and the declaration it belongs to.
pub(crate) fn index_constructor<'a>(
    containers: &'a BTreeMap<Name, Data>,
    name: &str,
) -> Option<(&'a Data, &'a Constructor)> {
    containers.values().find_map(|data| {
        data.constructors
            .iter()
            .find(|constructor| data.term_name(constructor) == name)
            .map(|constructor| (data, constructor))
    })
}

/// The sort a constructor field of the index sort carries at an instance of that index sort:
/// the declared sort itself when the field recurses, the supplied argument for one of the index
/// sort's parameters, and the field's own sort otherwise.
pub(crate) fn index_field_sort(
    index_sort: &SortName,
    index_data: &Data,
    field: &Field,
    containers: &BTreeMap<Name, Data>,
) -> SortName {
    fn substitute(sort: &SortName, index_sort: &SortName, index_data: &Data) -> SortName {
        match sort {
            SortName::Opaque(name) => {
                if let SortName::Applied(_, arguments) = index_sort
                    && let Some(position) = index_data.params.iter().position(|param| param == name)
                {
                    return arguments
                        .get(position)
                        .cloned()
                        .unwrap_or_else(|| sort.clone());
                }
                if name == &index_data.name {
                    return index_sort.clone();
                }
                sort.clone()
            }
            SortName::Applied(name, arguments) => SortName::Applied(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| substitute(argument, index_sort, index_data))
                    .collect(),
            ),
            SortName::Seq(inner) => {
                SortName::Seq(Box::new(substitute(inner, index_sort, index_data)))
            }
            SortName::Set(inner) => {
                SortName::Set(Box::new(substitute(inner, index_sort, index_data)))
            }
            SortName::Product(left, right) => SortName::Product(
                Box::new(substitute(left, index_sort, index_data)),
                Box::new(substitute(right, index_sort, index_data)),
            ),
            SortName::Indexed(name, arguments, terms) => SortName::Indexed(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| substitute(argument, index_sort, index_data))
                    .collect(),
                terms.clone(),
            ),
            other => other.clone(),
        }
    }
    let _ = containers;
    substitute(&field.sort_name(), index_sort, index_data)
}

/// Read a carrier-sorted index constraint as a term at the carrier over the constructor's fields
/// and constructor-introduced index variables: the carrier is opaque, so a term is a variable or a
/// fresh variable, and a numeral, arithmetic or constructor application is refused.
#[allow(clippy::too_many_arguments)]
fn check_carrier_index_term(
    family: &str,
    index: &IndexParam,
    params: &[Name],
    carriers: &BTreeSet<Name>,
    containers: &BTreeMap<Name, Data>,
    constraint_name: &str,
    constraint_value: &Term,
    term: &Term,
    expected: &SortName,
    locals: &BTreeMap<Name, SortName>,
    fresh: &mut BTreeMap<Name, SortName>,
    vars: &mut BTreeSet<Name>,
) -> Result<(), String> {
    match term {
        Term::Var(name) => {
            vars.insert(name.clone());
            if let Some(held) = locals.get(name) {
                if !same_index_sort(held, expected) {
                    return Err(format!(
                        "{family}'s constraint `{constraint_name} = {constraint_value}` uses {name} \
                         at sort {expected}, and {name} is {held}: a carrier index constraint uses \
                         its fields at their sorts"
                    ));
                }
                return Ok(());
            }
            if let Some(held) = fresh.get(name) {
                if !same_index_sort(held, expected) {
                    return Err(format!(
                        "{family}'s constraint `{constraint_name} = {constraint_value}` uses {name} \
                         at both {held} and {expected}: a constructor-introduced index variable has \
                         one sort"
                    ));
                }
                return Ok(());
            }
            if index_constructor(containers, name).is_some() {
                return Err(format!(
                    "{family}'s constraint `{constraint_name} = {constraint_value}` names {name}, \
                     which is a constructor, and the carrier index {} has no constructors",
                    index.sort
                ));
            }
            if params.contains(name) || carriers.contains(name) {
                return Err(format!(
                    "{family}'s constraint `{constraint_name} = {constraint_value}` names {name}, \
                     which is a sort parameter, not an element of the carrier index {}",
                    index.sort
                ));
            }
            fresh.insert(name.clone(), expected.clone());
            Ok(())
        }
        other => Err(format!(
            "{family}'s constraint `{constraint_name} = {constraint_value}` writes {other}, and \
             the carrier index {} has no constructors, arithmetic or numeral reading",
            index.sort
        )),
    }
}

/// Read a declared-sort index constraint as a term typed at the index sort over the constructor's
/// fields and constructor-introduced index variables, collecting every variable it mentions and
/// every fresh variable with its sort.
#[allow(clippy::too_many_arguments)]
fn check_declared_index_term(
    family: &str,
    sort: &Data,
    index: &IndexParam,
    containers: &BTreeMap<Name, Data>,
    constraint_name: &str,
    constraint_value: &Term,
    term: &Term,
    expected: &SortName,
    locals: &BTreeMap<Name, SortName>,
    fresh: &mut BTreeMap<Name, SortName>,
    vars: &mut BTreeSet<Name>,
) -> Result<(), String> {
    let variable = |name: &str,
                    expected: &SortName,
                    locals: &BTreeMap<Name, SortName>,
                    fresh: &mut BTreeMap<Name, SortName>,
                    vars: &mut BTreeSet<Name>|
     -> Result<(), String> {
        vars.insert(name.to_owned());
        if let Some(held) = locals.get(name) {
            if !same_index_sort(held, expected) {
                return Err(format!(
                    "{family}'s constraint `{constraint_name} = {constraint_value}` uses {name} at \
                     sort {expected}, and {name} is {held}: a declared-sort index constraint uses \
                     its fields at their sorts"
                ));
            }
            return Ok(());
        }
        if let Some(held) = fresh.get(name) {
            if !same_index_sort(held, expected) {
                return Err(format!(
                    "{family}'s constraint `{constraint_name} = {constraint_value}` uses {name} at \
                     both {held} and {expected}: a constructor-introduced index variable has one \
                     sort"
                ));
            }
            return Ok(());
        }
        if !same_index_sort(expected, &index.sort) {
            return Err(format!(
                "{family}'s constraint `{constraint_name} = {constraint_value}` introduces {name} \
                 at sort {expected}, and the index sort is {}: a constructor-introduced index \
                 variable is typed at the index sort",
                index.sort
            ));
        }
        fresh.insert(name.to_owned(), expected.clone());
        Ok(())
    };
    match term {
        Term::Var(name) => match index_constructor(containers, name) {
            Some((owner, declared)) if owner.name == sort.name => {
                if declared.fields.is_empty() {
                    if !same_index_sort(expected, &index.sort) {
                        return Err(format!(
                            "{family}'s constraint `{constraint_name} = {constraint_value}` writes \
                             {name} at sort {}, and {expected} is expected: a declared-sort index \
                             constraint uses its fields at their sorts",
                            index.sort
                        ));
                    }
                    Ok(())
                } else {
                    Err(format!(
                        "{family}'s constraint `{constraint_name} = {constraint_value}` names {name} \
                         with no arguments, and {name} carries {} field(s)",
                        declared.fields.len()
                    ))
                }
            }
            Some((owner, _)) => Err(format!(
                "{family}'s constraint `{constraint_name} = {constraint_value}` names {name}, which \
                 constructs {}, and the index sort {} is not {}: a declared-sort index compares \
                 constructors of its own sort",
                owner.name, sort.name, owner.name
            )),
            None => variable(name, expected, locals, fresh, vars),
        },
        Term::Call(name, args) => match index_constructor(containers, name) {
            Some((owner, declared)) if owner.name == sort.name => {
                if args.len() != declared.fields.len() {
                    return Err(format!(
                        "{family}'s constraint `{constraint_name} = {constraint_value}` applies \
                         {name} to {} argument(s), and {name} carries {} field(s)",
                        args.len(),
                        declared.fields.len()
                    ));
                }
                if !same_index_sort(expected, &index.sort) {
                    return Err(format!(
                        "{family}'s constraint `{constraint_name} = {constraint_value}` writes \
                         {term} at sort {}, and {expected} is expected: a declared-sort index \
                         constraint uses its fields at their sorts",
                        index.sort
                    ));
                }
                for (argument, field) in args.iter().zip(&declared.fields) {
                    let field_sort = index_field_sort(&index.sort, sort, field, containers);
                    check_declared_index_term(
                        family,
                        sort,
                        index,
                        containers,
                        constraint_name,
                        constraint_value,
                        argument,
                        &field_sort,
                        locals,
                        fresh,
                        vars,
                    )?;
                }
                Ok(())
            }
            Some((owner, _)) => Err(format!(
                "{family}'s constraint `{constraint_name} = {constraint_value}` names {name}, which \
                 constructs {}, and the index sort {} is not {}: a declared-sort index compares \
                 constructors of its own sort",
                owner.name, sort.name, owner.name
            )),
            None => Err(format!(
                "{family}'s constraint `{constraint_name} = {constraint_value}` names {name}, which \
                 is no constructor of the index sort {}: a declared-sort index compares constructors \
                 of its own sort",
                sort.name
            )),
        },
        other => Err(format!(
            "{family}'s constraint `{constraint_name} = {constraint_value}` writes {other}, which \
             is no constructor application at the index sort {}: a declared-sort index compares \
             constructors of its own sort",
            sort.name
        )),
    }
}

/// The resolved index constraints of one constructor: one value term per declared index component,
/// and the free local index variables that become implicit index fields (`refl`'s `x` in `Id`).
#[derive(Clone, Debug)]
pub struct IndexResolution {
    pub values: Vec<Term>,
    pub free: Vec<(Name, SortName)>,
}

/// The local index variables a constructor's recursive fields bind: every term of every recursive
/// field's index tuple must be a local index variable.
pub fn constructor_bound_vars(
    data: &Data,
    constructor: &Constructor,
) -> Result<BTreeSet<Name>, String> {
    let mut bound = BTreeSet::new();
    for field in &constructor.fields {
        match &field.sort {
            SortName::Indexed(name, _, terms) if name == &data.name => {
                if terms.len() != data.term_arity() {
                    return Err(format!(
                        "{}'s recursive field writes {}, and {} declares {} index component(s), \
                         not {}",
                        constructor.name,
                        field.text(),
                        data.name,
                        data.indices.len(),
                        terms.len().saturating_sub(data.value_params.len())
                    ));
                }
                let (_, trailing) = terms.split_at(data.value_params.len());
                for term in trailing {
                    match term {
                        Term::Var(variable) => {
                            bound.insert(variable.clone());
                        }
                        _ => {
                            return Err(format!(
                                "{}'s recursive field writes {}, and a recursive field is at a \
                                 local index variable",
                                constructor.name,
                                field.text()
                            ));
                        }
                    }
                }
            }
            SortName::Indexed(name, _, _) if name != &data.name => {}
            _ if field.recurs(data) => {
                return Err(format!(
                    "{}'s recursive field writes {}, and a recursive field is at a local index \
                     variable tuple of {} component(s)",
                    constructor.name,
                    field.text(),
                    data.indices.len()
                ));
            }
            _ => {}
        }
    }
    Ok(bound)
}

fn term_vars(term: &Term, into: &mut BTreeSet<Name>) {
    match term {
        Term::Var(name) => {
            into.insert(name.clone());
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            term_vars(a, into);
            term_vars(b, into);
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for arg in args {
                term_vars(arg, into);
            }
        }
        _ => {}
    }
}

/// The local index variables an index expression mentions: every variable except the index sort's
/// own constructors and the declaration's parameters.
fn index_term_variables(
    term: &Term,
    containers: &BTreeMap<Name, Data>,
    parameters: &[IndexParam],
    into: &mut BTreeSet<Name>,
) {
    match term {
        Term::Var(name) => {
            if index_constructor(containers, name).is_none()
                && !parameters.iter().any(|parameter| &parameter.name == name)
            {
                into.insert(name.clone());
            }
        }
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            index_term_variables(a, containers, parameters, into);
            index_term_variables(b, containers, parameters, into);
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for argument in args {
                index_term_variables(argument, containers, parameters, into);
            }
        }
        _ => {}
    }
}

/// Every variable a constructor's fields bind when its constraint is read: a named field, a
/// synthesized index field, and every variable in a field's index terms.
pub fn constructor_field_vars(
    data: &Data,
    constructor: &Constructor,
    containers: &BTreeMap<Name, Data>,
) -> BTreeSet<Name> {
    let mut bound = BTreeSet::new();
    for field in &constructor.fields {
        if let Some(name) = &field.name {
            bound.insert(name.clone());
        }
        if let Some(name) = &field.index_var {
            bound.insert(name.clone());
        }
        let mut sorts = Vec::new();
        indexed_sorts(&field.sort, &mut sorts);
        for (family, _, terms) in sorts {
            let target = if family == &data.name {
                Some(data)
            } else {
                containers.get(family)
            };
            let leading = target.map(|target| target.value_params.len()).unwrap_or(0);
            for term in terms.iter().skip(leading) {
                term_vars(term, &mut bound);
            }
        }
    }
    bound
}

/// The index variables a constructor introduces: the variables of every component's constraint
/// that no field binds, each typed at that component's index sort.
pub fn constructor_fresh_vars(
    data: &Data,
    constructor: &Constructor,
    containers: &BTreeMap<Name, Data>,
    carriers: &BTreeSet<Name>,
) -> Vec<(Name, SortName)> {
    let bound = constructor_field_vars(data, constructor, containers);
    let mut fresh: Vec<(Name, SortName)> = Vec::new();
    for (position, constraint) in constructor.constraints.iter().enumerate() {
        let Some(index) = data.indices.get(position) else {
            continue;
        };
        let int_index = matches!(index.sort, SortName::Int);
        if !int_index
            && data.index_data(index, containers).is_none()
            && !data.carrier_sort(&index.sort, carriers)
        {
            continue;
        }
        let mut variables = BTreeSet::new();
        index_term_variables(
            &constraint.value,
            containers,
            &data.value_params,
            &mut variables,
        );
        for variable in variables {
            if bound.contains(&variable)
                || data.params.contains(&variable)
                || fresh.iter().any(|(held, _)| held == &variable)
            {
                continue;
            }
            fresh.push((variable, index.sort.clone()));
        }
    }
    fresh.sort_by(|left, right| left.0.cmp(&right.0));
    fresh
}

/// Resolve a multi-index constructor's equations into one value per component; an equated class
/// with no field-bound assignment is one free index variable carried as an implicit index field.
pub fn resolve_multi_constraints(
    data: &Data,
    constructor: &Constructor,
    _containers: &BTreeMap<Name, Data>,
) -> Result<IndexResolution, String> {
    let components: BTreeMap<Name, usize> = data
        .indices
        .iter()
        .enumerate()
        .map(|(position, index)| (index.name.clone(), position))
        .collect();
    constructor_bound_vars(data, constructor)?;
    let mut parent: Vec<usize> = (0..data.indices.len()).collect();
    fn find(parent: &mut [usize], mut at: usize) -> usize {
        while parent[at] != at {
            parent[at] = parent[parent[at]];
            at = parent[at];
        }
        at
    }
    fn union(parent: &mut [usize], left: usize, right: usize) {
        let left = find(parent, left);
        let right = find(parent, right);
        if left != right {
            parent[right] = left;
        }
    }
    let mut assignments: Vec<Option<Term>> = vec![None; data.indices.len()];
    let mut seen = BTreeSet::new();
    for constraint in &constructor.constraints {
        let Some(&position) = components.get(&constraint.name) else {
            let written: Vec<String> = data
                .indices
                .iter()
                .map(|index| index.name.clone())
                .collect();
            return Err(format!(
                "{}'s constraint names `{}`, and {}'s index components are {}",
                constructor.name,
                constraint.name,
                data.name,
                written.join(", ")
            ));
        };
        if !seen.insert(position) {
            return Err(format!(
                "{} constrains component `{}` twice",
                constructor.name, constraint.name
            ));
        }
        if let Term::Var(name) = &constraint.value
            && let Some(&other) = components.get(name)
        {
            union(&mut parent, position, other);
            continue;
        }
        if assignments[position].is_some() {
            return Err(format!(
                "{} constrains component `{}` twice",
                constructor.name, constraint.name
            ));
        }
        assignments[position] = Some(constraint.value.clone());
    }
    let mut values: Vec<Option<Term>> = vec![None; data.indices.len()];
    let mut free: Vec<(Name, SortName)> = Vec::new();
    let mut free_names: BTreeSet<Name> = BTreeSet::new();
    let mut visiting: BTreeSet<usize> = BTreeSet::new();
    #[allow(clippy::too_many_arguments)]
    fn resolve_component(
        constructor_name: &str,
        component: usize,
        parent: &mut [usize],
        assignments: &[Option<Term>],
        components: &BTreeMap<Name, usize>,
        data: &Data,
        values: &mut [Option<Term>],
        free: &mut Vec<(Name, SortName)>,
        free_names: &mut BTreeSet<Name>,
        visiting: &mut BTreeSet<usize>,
    ) -> Result<Term, String> {
        let root = find(parent, component);
        if let Some(held) = &values[component] {
            return Ok(held.clone());
        }
        if !visiting.insert(root) {
            return Err(format!(
                "{}'s index constraints determine `{}` from itself",
                data.name, data.indices[root].name
            ));
        }
        let members: Vec<usize> = (0..data.indices.len())
            .filter(|&position| find(parent, position) == root)
            .collect();
        let assignment = members
            .iter()
            .filter_map(|&member| {
                assignments[member]
                    .as_ref()
                    .map(|term| (member, term.clone()))
            })
            .collect::<Vec<_>>();
        if assignment.len() > 1 {
            return Err(format!(
                "{}'s constraints determine `{}` twice",
                data.name, data.indices[root].name
            ));
        }
        let value = if let Some((_, term)) = assignment.first() {
            #[allow(clippy::too_many_arguments)]
            fn substitute_components(
                constructor_name: &str,
                term: &Term,
                parent: &mut [usize],
                assignments: &[Option<Term>],
                components: &BTreeMap<Name, usize>,
                data: &Data,
                values: &mut [Option<Term>],
                free: &mut Vec<(Name, SortName)>,
                free_names: &mut BTreeSet<Name>,
                visiting: &mut BTreeSet<usize>,
            ) -> Result<Term, String> {
                Ok(match term {
                    Term::Var(name) => match components.get(name) {
                        Some(&other) => resolve_component(
                            constructor_name,
                            other,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?,
                        None => term.clone(),
                    },
                    Term::Add(a, b) => Term::Add(
                        Box::new(substitute_components(
                            constructor_name,
                            a,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?),
                        Box::new(substitute_components(
                            constructor_name,
                            b,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?),
                    ),
                    Term::Sub(a, b) => Term::Sub(
                        Box::new(substitute_components(
                            constructor_name,
                            a,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?),
                        Box::new(substitute_components(
                            constructor_name,
                            b,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?),
                    ),
                    Term::Mul(a, b) => Term::Mul(
                        Box::new(substitute_components(
                            constructor_name,
                            a,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?),
                        Box::new(substitute_components(
                            constructor_name,
                            b,
                            parent,
                            assignments,
                            components,
                            data,
                            values,
                            free,
                            free_names,
                            visiting,
                        )?),
                    ),
                    Term::Call(head, args) => Term::Call(
                        head.clone(),
                        args.iter()
                            .map(|arg| {
                                substitute_components(
                                    constructor_name,
                                    arg,
                                    parent,
                                    assignments,
                                    components,
                                    data,
                                    values,
                                    free,
                                    free_names,
                                    visiting,
                                )
                            })
                            .collect::<Result<_, _>>()?,
                    ),
                    other => other.clone(),
                })
            }
            substitute_components(
                constructor_name,
                term,
                parent,
                assignments,
                components,
                data,
                values,
                free,
                free_names,
                visiting,
            )?
        } else if members.len() > 1 {
            let representative = *members.iter().min().expect("a class has a member");
            let name = data.indices[representative].name.clone();
            let sort = data.indices[representative].sort.clone();
            if free_names.insert(name.clone()) {
                free.push((name.clone(), sort));
            }
            Term::Var(name)
        } else {
            let name = &data.indices[root].name;
            return Err(format!(
                "{} writes no constraint for component {}, so its result index component {} is \
                 undetermined",
                constructor_name, name, name
            ));
        };
        visiting.remove(&root);
        for member in members {
            values[member] = Some(value.clone());
        }
        Ok(value)
    }
    for component in 0..data.indices.len() {
        resolve_component(
            &constructor.name,
            component,
            &mut parent,
            &assignments,
            &components,
            data,
            &mut values,
            &mut free,
            &mut free_names,
            &mut visiting,
        )?;
    }
    let resolved: Vec<Term> = values
        .into_iter()
        .map(|value| value.expect("every component is resolved"))
        .collect();
    for field in &constructor.fields {
        if let SortName::Indexed(name, _, terms) = &field.sort
            && name == &data.name
        {
            for (position, term) in terms.iter().enumerate() {
                if let Term::Var(variable) = term
                    && !resolved.iter().any(|value| term_mentions(value, variable))
                {
                    let component = data
                        .indices
                        .get(position)
                        .map(|index| index.name.as_str())
                        .unwrap_or("the result index");
                    return Err(format!(
                        "{}'s recursive field index tuple binds {}, and its constraints do not \
                         mention it, so they do not determine component {}",
                        constructor.name, variable, component
                    ));
                }
            }
        }
    }
    Ok(IndexResolution {
        values: resolved,
        free,
    })
}

/// The declaration with its index constraints resolved to one value per component and each free
/// index variable carried as an implicit index field. A declaration with no index is unchanged, and
/// materializing an already materialized declaration is the identity.
pub fn materialize_data(
    data: &Data,
    containers: &BTreeMap<Name, Data>,
    carriers: &BTreeSet<Name>,
) -> Result<Data, String> {
    if !data.indexed() {
        return Ok(data.clone());
    }
    if data.constructors.iter().any(|constructor| {
        constructor
            .fields
            .iter()
            .any(|field| field.index_var.is_some())
    }) {
        return Ok(data.clone());
    }
    data.refusal_with(containers, carriers)?;
    let mut out = data.clone();
    for (position, constructor) in data.constructors.iter().enumerate() {
        let resolution = if data.indices.len() == 1 {
            let constraint = constructor
                .constraints
                .first()
                .ok_or_else(|| format!("{} writes no index constraint", constructor.name))?;
            IndexResolution {
                values: vec![constraint.value.clone()],
                free: Vec::new(),
            }
        } else {
            resolve_multi_constraints(data, constructor, containers)?
        };
        out.constructors[position].constraints = data
            .indices
            .iter()
            .zip(&resolution.values)
            .map(|(index, value)| IndexConstraint::new(index.name.clone(), value.clone()))
            .collect();
        for (variable, sort) in resolution.free {
            out.constructors[position].fields.push(Field {
                sort,
                arguments: Vec::new(),
                name: None,
                index_var: Some(variable),
            });
        }
    }
    Ok(out)
}

impl Data {
    /// Whether a constructor field carries this indexed family under one `Seq` step, in this sort or
    /// a mutual sibling of its block.
    pub fn seq_contained_in(&self, containers: &BTreeMap<Name, Data>) -> bool {
        if !self.indexed() {
            return false;
        }
        let mut owners: Vec<&Data> = vec![self];
        for name in self.mutual_siblings(containers) {
            if let Some(peer) = containers.get(&name) {
                owners.push(peer);
            }
        }
        owners.iter().any(|owner| {
            owner.constructors.iter().any(|constructor| {
                constructor.fields.iter().any(|field| {
                    wrapped_indexed_terms(&field.sort, &self.name, containers).is_some()
                })
            })
        })
    }

    /// Whether a constructor field carries the declared indexed family under one `Seq` step.
    pub fn has_seq_container(&self) -> bool {
        self.seq_contained_in(&BTreeMap::new())
    }

    fn check_indexed_fields(&self, containers: &BTreeMap<Name, Data>) -> Result<(), String> {
        for constructor in &self.constructors {
            for field in &constructor.fields {
                if field.recurs(self) {
                    continue;
                }
                if let Some(nesting) = field
                    .recursion_with(self, containers)
                    .filter(Recursion::has_container)
                {
                    let written: Vec<SortName> =
                        self.params.iter().cloned().map(SortName::Opaque).collect();
                    if nesting.arguments != written || !nesting.arguments_consistent() {
                        return Err(format!(
                            "{}'s field writes {} and the declared sort is {}, so a nested field \
                             is the declared sort at the declaration's own parameters",
                            constructor.name,
                            field.text(),
                            self.sort_text(),
                        ));
                    }
                    continue;
                }
                if let Some((name, nesting)) = field.container_occurrence(self, containers)
                    && name != self.name
                    && let Some(peer) = containers.get(&name)
                {
                    let written: Vec<SortName> =
                        peer.params.iter().cloned().map(SortName::Opaque).collect();
                    if nesting.arguments != written || !nesting.arguments_consistent() {
                        return Err(format!(
                            "{}'s field writes {} and the declared sort is {}, so a nested field \
                             is the declared sort at the declaration's own parameters",
                            constructor.name,
                            field.text(),
                            peer.sort_text(),
                        ));
                    }
                    continue;
                }
                if field.mentions(self) {
                    return Err(format!(
                        "{}'s field writes {} and {} is an indexed family, whose recursive \
                         field is written at a local index variable",
                        constructor.name,
                        field.text(),
                        self.name
                    ));
                }
            }
        }
        Ok(())
    }
}

fn index_vars(term: &Term, into: &mut BTreeSet<Name>) {
    match term {
        Term::Var(name) => {
            into.insert(name.clone());
        }
        Term::Add(a, b) | Term::Mul(a, b) | Term::Sub(a, b) => {
            index_vars(a, into);
            index_vars(b, into);
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            for argument in args {
                index_vars(argument, into);
            }
        }
        _ => {}
    }
}

/// An affine reading of an `Int` index constraint: the coefficient of every variable and the
/// constant term. A variable whose coefficient is zero is kept, so a constraint that cancels its
/// fresh variable is refused rather than mistaken for one that introduces it.
struct IntAffine {
    coefficients: BTreeMap<Name, i128>,
    constant: i128,
}

enum IntAffineIssue {
    NonArithmetic(Term),
    NonAffine,
}

fn int_index_affine(term: &Term) -> Result<IntAffine, IntAffineIssue> {
    let affine = match term {
        Term::Int(value) => IntAffine {
            coefficients: BTreeMap::new(),
            constant: i128::from(*value),
        },
        Term::Var(name) => IntAffine {
            coefficients: [(name.clone(), 1)].into_iter().collect(),
            constant: 0,
        },
        Term::Add(a, b) => {
            let a = int_index_affine(a)?;
            let b = int_index_affine(b)?;
            let mut coefficients = a.coefficients;
            for (name, coefficient) in b.coefficients {
                *coefficients.entry(name).or_insert(0) += coefficient;
            }
            IntAffine {
                coefficients,
                constant: a
                    .constant
                    .checked_add(b.constant)
                    .ok_or(IntAffineIssue::NonAffine)?,
            }
        }
        Term::Sub(a, b) => {
            let a = int_index_affine(a)?;
            let b = int_index_affine(b)?;
            let mut coefficients = a.coefficients;
            for (name, coefficient) in b.coefficients {
                *coefficients.entry(name).or_insert(0) -= coefficient;
            }
            IntAffine {
                coefficients,
                constant: a
                    .constant
                    .checked_sub(b.constant)
                    .ok_or(IntAffineIssue::NonAffine)?,
            }
        }
        Term::Mul(a, b) => {
            let a = int_index_affine(a)?;
            let b = int_index_affine(b)?;
            let a_variable = a.coefficients.values().any(|coefficient| *coefficient != 0);
            let b_variable = b.coefficients.values().any(|coefficient| *coefficient != 0);
            if a_variable && b_variable {
                return Err(IntAffineIssue::NonAffine);
            }
            if a_variable {
                IntAffine {
                    coefficients: a
                        .coefficients
                        .into_iter()
                        .map(|(name, coefficient)| {
                            coefficient
                                .checked_mul(b.constant)
                                .map(|value| (name, value))
                                .ok_or(IntAffineIssue::NonAffine)
                        })
                        .collect::<Result<_, _>>()?,
                    constant: 0,
                }
            } else if b_variable {
                IntAffine {
                    coefficients: b
                        .coefficients
                        .into_iter()
                        .map(|(name, coefficient)| {
                            coefficient
                                .checked_mul(a.constant)
                                .map(|value| (name, value))
                                .ok_or(IntAffineIssue::NonAffine)
                        })
                        .collect::<Result<_, _>>()?,
                    constant: 0,
                }
            } else {
                IntAffine {
                    coefficients: BTreeMap::new(),
                    constant: a
                        .constant
                        .checked_mul(b.constant)
                        .ok_or(IntAffineIssue::NonAffine)?,
                }
            }
        }
        other => return Err(IntAffineIssue::NonArithmetic(other.clone())),
    };
    Ok(affine)
}

/// Rewrite every applied sort whose head is a declared indexed family into `SortName::Indexed`, so
/// the kernel and the emitter read one shape for a family at its index: `Vec(A, n)` written with a
/// bare variable becomes the same `Indexed` node as `Vec(A, n + 1)`.
pub fn normalize_indexed(declarations: &mut [Decl]) {
    for declaration in declarations.iter_mut() {
        if let Decl::Data(data) = declaration {
            data.classify_parameters();
        }
    }
    let mut shape: BTreeMap<Name, (usize, usize)> = BTreeMap::new();
    for declaration in declarations.iter() {
        match declaration {
            Decl::Data(data) if data.parameterised() => {
                shape.insert(data.name.clone(), (data.params.len(), data.term_arity()));
            }
            Decl::Quotient(quotient) if !quotient.value_params.is_empty() => {
                shape.insert(
                    quotient.name.clone(),
                    (quotient.params.len(), quotient.value_params.len()),
                );
            }
            _ => {}
        }
    }
    if shape.is_empty() {
        return;
    }
    for declaration in declarations.iter_mut() {
        normalize_declaration(declaration, &shape);
    }
}

fn normalize_declaration(declaration: &mut Decl, shape: &BTreeMap<Name, (usize, usize)>) {
    match declaration {
        Decl::Def(def) => {
            for param in &mut def.params {
                normalize_param(param, shape);
            }
            if let Some(result) = &mut def.result {
                normalize_sort(result, shape);
            }
            normalize_body(&mut def.body, shape);
        }
        Decl::Lemma(lemma) => {
            for param in &mut lemma.params {
                normalize_param(param, shape);
            }
            for given in &mut lemma.given {
                normalize_formula(&mut given.formula, shape);
            }
            normalize_formula(&mut lemma.prove, shape);
            match &mut lemma.body {
                LemmaBody::Proof(proof) | LemmaBody::Both { proof, .. } => {
                    normalize_proof(proof, shape);
                }
                _ => {}
            }
        }
        Decl::Symbol(symbol) => {
            for sort in &mut symbol.arguments {
                normalize_sort(sort, shape);
            }
            normalize_sort(&mut symbol.result, shape);
        }
        Decl::Predicate(predicate) => {
            for sort in &mut predicate.arguments {
                normalize_sort(sort, shape);
            }
        }
        Decl::Data(data) => {
            for parameter in data.value_params.iter_mut().chain(&mut data.indices) {
                normalize_sort(&mut parameter.sort, shape);
            }
            for constructor in &mut data.constructors {
                for constraint in &mut constructor.constraints {
                    normalize_term(&mut constraint.value, shape);
                }
                for field in &mut constructor.fields {
                    normalize_field(field, shape);
                    if let SortName::Opaque(family) = &field.sort
                        && let Some(&(params, arity)) = shape.get(family)
                        && field.arguments.len() == params + arity
                    {
                        let arguments: Vec<SortName> = field.arguments[..params]
                            .iter()
                            .cloned()
                            .map(SortName::Opaque)
                            .collect();
                        let terms: Vec<Term> = field.arguments[params..]
                            .iter()
                            .map(|variable| Term::Var(variable.clone()))
                            .collect();
                        *field = Field {
                            sort: SortName::Indexed(family.clone(), arguments, terms),
                            arguments: Vec::new(),
                            name: field.name.clone(),
                            index_var: None,
                        };
                    }
                }
            }
        }
        Decl::Function(function) => {
            for param in &mut function.params {
                normalize_param(param, shape);
            }
            if let Some(result) = &mut function.result {
                normalize_sort(result, shape);
            }
            for arm in &mut function.arms {
                normalize_body(&mut arm.body, shape);
            }
        }
        Decl::Relation(relation) => {
            for param in &mut relation.params {
                normalize_param(param, shape);
            }
            for clause in &mut relation.clauses {
                for (_, sort) in &mut clause.binders {
                    normalize_sort(sort, shape);
                }
                for premise in &mut clause.premises {
                    normalize_formula(premise, shape);
                }
                for argument in &mut clause.args {
                    normalize_term(argument, shape);
                }
            }
        }
        Decl::Alias(alias) => normalize_sort(&mut alias.target, shape),
        Decl::Quotient(quotient) => {
            for parameter in &mut quotient.value_params {
                normalize_sort(&mut parameter.sort, shape);
            }
            normalize_sort(&mut quotient.base, shape);
            normalize_formula(&mut quotient.refl.statement, shape);
            normalize_formula(&mut quotient.symm.statement, shape);
            normalize_formula(&mut quotient.trans.statement, shape);
            if let Some(canon) = &mut quotient.canon {
                normalize_formula(&mut canon.exists.statement, shape);
                normalize_formula(&mut canon.unique.statement, shape);
            }
        }
        Decl::Opaque(_) | Decl::Carrier(_) | Decl::Module(_) | Decl::Use(_) => {}
    }
}

fn normalize_param(param: &mut Param, shape: &BTreeMap<Name, (usize, usize)>) {
    if let Param::Value {
        sort: Some(sort), ..
    } = param
    {
        normalize_sort(sort, shape);
    }
}

fn normalize_field(field: &mut Field, shape: &BTreeMap<Name, (usize, usize)>) {
    normalize_sort(&mut field.sort, shape);
}

fn normalize_sort(sort: &mut SortName, shape: &BTreeMap<Name, (usize, usize)>) {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => normalize_sort(inner, shape),
        SortName::Product(left, right) => {
            normalize_sort(left, shape);
            normalize_sort(right, shape);
        }
        SortName::Applied(name, arguments) => {
            for argument in arguments.iter_mut() {
                normalize_sort(argument, shape);
            }
            if let Some(&(params, indices)) = shape.get(name)
                && arguments.len() == params + indices
            {
                let mut terms: Vec<Term> = Vec::with_capacity(indices);
                for _ in 0..indices {
                    let trailing = arguments.pop().expect("the index argument is present");
                    terms.push(match trailing {
                        SortName::Opaque(variable) => Term::Var(variable),
                        other => crate::sort::constant(&other),
                    });
                }
                terms.reverse();
                *sort = SortName::Indexed(name.clone(), arguments.clone(), terms);
            }
        }
        SortName::Indexed(name, arguments, terms) => {
            for argument in arguments.iter_mut() {
                normalize_sort(argument, shape);
            }
            for term in terms.iter_mut() {
                normalize_term(term, shape);
            }
            let _ = name;
        }
        _ => {}
    }
}

fn normalize_body(body: &mut Body, shape: &BTreeMap<Name, (usize, usize)>) {
    match body {
        Body::Formula(formula) => normalize_formula(formula, shape),
        Body::Term(term) => normalize_term(term, shape),
    }
}

fn normalize_formula(formula: &mut Formula, shape: &BTreeMap<Name, (usize, usize)>) {
    match formula {
        Formula::Atom(atom) => match atom {
            Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
                normalize_term(a, shape);
                normalize_term(b, shape);
            }
            Atom::Call(_, args) => {
                for arg in args {
                    normalize_term(arg, shape);
                }
            }
            Atom::Falsum => {}
        },
        Formula::Not(inner) => normalize_formula(inner, shape),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            normalize_formula(a, shape);
            normalize_formula(b, shape);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            normalize_term(&mut bind.set, shape);
            normalize_formula(&mut bind.body, shape);
        }
        Formula::Let(bind) => {
            normalize_term(&mut bind.value, shape);
            normalize_formula(&mut bind.body, shape);
        }
    }
}

fn normalize_term(term: &mut Term, shape: &BTreeMap<Name, (usize, usize)>) {
    match term {
        Term::Call(_, args) | Term::Apply(_, args) => {
            for arg in args {
                normalize_term(arg, shape);
            }
        }
        Term::Add(a, b)
        | Term::Mul(a, b)
        | Term::Sub(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b)
        | Term::PairSet(a, b)
        | Term::Pair(a, b)
        | Term::Cons(a, b)
        | Term::Append(a, b)
        | Term::Repeat(a, b) => {
            normalize_term(a, shape);
            normalize_term(b, shape);
        }
        Term::Nth(a, b, c) => {
            normalize_term(a, shape);
            normalize_term(b, shape);
            normalize_term(c, shape);
        }
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => normalize_term(inner, shape),
        Term::Seq(sort) => normalize_sort(sort, shape),
        Term::Gfold(a, b, c, d) => {
            normalize_term(a, shape);
            normalize_term(b, shape);
            normalize_term(c, shape);
            normalize_term(d, shape);
        }
        Term::Powers(a, b, c, d, e) => {
            normalize_term(a, shape);
            normalize_term(b, shape);
            normalize_term(c, shape);
            normalize_term(d, shape);
            normalize_term(e, shape);
        }
        Term::OfFn(count, index) => {
            normalize_term(count, shape);
            normalize_term(&mut index.body, shape);
        }
        Term::Filter(sequence, entry) => {
            normalize_term(sequence, shape);
            normalize_formula(&mut entry.body, shape);
        }
        Term::The(described, fallback) => {
            normalize_formula(&mut described.body, shape);
            normalize_term(fallback, shape);
        }
        Term::Cond(condition, first, second) => {
            normalize_formula(condition, shape);
            normalize_term(first, shape);
            normalize_term(second, shape);
        }
        Term::Fold(sequence, identity, bind) => {
            normalize_term(sequence, shape);
            normalize_term(identity, shape);
            normalize_term(&mut bind.body, shape);
        }
        Term::Match(scrutinee, arms) => {
            normalize_term(scrutinee, shape);
            for arm in arms {
                normalize_term(&mut arm.term, shape);
            }
        }
        Term::Let(bind) => {
            normalize_term(&mut bind.value, shape);
            normalize_term(&mut bind.body, shape);
        }
        Term::Comprehend(bind) => {
            normalize_term(&mut bind.set, shape);
            normalize_formula(&mut bind.body, shape);
        }
        _ => {}
    }
}

fn normalize_proof(proof: &mut Proof, shape: &BTreeMap<Name, (usize, usize)>) {
    for local in &mut proof.locals {
        for param in &mut local.params {
            normalize_param(param, shape);
        }
        if let Some(result) = &mut local.result {
            normalize_sort(result, shape);
        }
        normalize_body(&mut local.body, shape);
    }
    for step in &mut proof.steps {
        normalize_formula(&mut step.statement, shape);
        match &mut step.justification {
            Justification::Rule {
                terms, arguments, ..
            } => {
                for term in terms {
                    normalize_term(term, shape);
                }
                for argument in arguments {
                    match &mut argument.value {
                        Value::Term(term) => normalize_term(term, shape),
                        Value::Formula(formula) => normalize_formula(formula, shape),
                    }
                }
            }
            Justification::Cite { arguments, .. } => {
                for argument in arguments {
                    match &mut argument.value {
                        Value::Term(term) => normalize_term(term, shape),
                        Value::Formula(formula) => normalize_formula(formula, shape),
                    }
                }
            }
            Justification::Block {
                blocks, arguments, ..
            } => {
                for argument in arguments {
                    match &mut argument.value {
                        Value::Term(term) => normalize_term(term, shape),
                        Value::Formula(formula) => normalize_formula(formula, shape),
                    }
                }
                for block in blocks {
                    normalize_proof(block, shape);
                }
            }
            Justification::Invoked { .. } => {}
        }
    }
}

/// A file, as the printer writes it: what the file proves first, then the names it uses, because a
/// reader who stops early should have seen the subject.
pub fn render(declarations: &[Decl]) -> String {
    let mut text = String::new();
    let subjects = declarations.iter().filter(|declaration| {
        matches!(
            declaration,
            Decl::Def(_)
                | Decl::Lemma(_)
                | Decl::Symbol(_)
                | Decl::Predicate(_)
                | Decl::Opaque(_)
                | Decl::Carrier(_)
                | Decl::Alias(_)
                | Decl::Data(_)
                | Decl::Function(_)
                | Decl::Relation(_)
        )
    });
    let names = declarations
        .iter()
        .filter(|declaration| matches!(declaration, Decl::Module(_) | Decl::Use(_)));
    for declaration in subjects.chain(names) {
        text.push_str(&declaration.to_string());
        text.push('\n');
    }
    text
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pattern {
    Wild,
    Name(Name),
    Ctor(Name, Vec<Pattern>),
}

impl Pattern {
    /// Every dotted path text: `_`, a name, or a constructor applied to its nested patterns.
    pub fn text(&self) -> String {
        match self {
            Pattern::Wild => "_".to_owned(),
            Pattern::Name(name) => name.clone(),
            Pattern::Ctor(name, fields) => {
                if fields.is_empty() {
                    name.clone()
                } else {
                    let fields: Vec<String> = fields.iter().map(Pattern::text).collect();
                    format!("{name}({})", fields.join(", "))
                }
            }
        }
    }

    /// Every binder name in this pattern, left to right; a wildcard binds nothing.
    pub fn binders(&self) -> Vec<Name> {
        let mut into = Vec::new();
        self.collect_binders(&mut into);
        into
    }

    pub fn collect_binders(&self, into: &mut Vec<Name>) {
        match self {
            Pattern::Wild => {}
            Pattern::Name(name) => into.push(name.clone()),
            Pattern::Ctor(_, fields) => {
                for field in fields {
                    field.collect_binders(into);
                }
            }
        }
    }

    pub fn contains_binder(&self, name: &str) -> bool {
        match self {
            Pattern::Wild => false,
            Pattern::Name(held) => held == name,
            Pattern::Ctor(_, fields) => fields.iter().any(|field| field.contains_binder(name)),
        }
    }

    pub fn rename(&self, name: &str, to: &Name) -> Pattern {
        match self {
            Pattern::Wild => Pattern::Wild,
            Pattern::Name(held) if held == name => Pattern::Name(to.clone()),
            Pattern::Name(held) => Pattern::Name(held.clone()),
            Pattern::Ctor(constructor, fields) => Pattern::Ctor(
                constructor.clone(),
                fields.iter().map(|field| field.rename(name, to)).collect(),
            ),
        }
    }

    pub fn names(&self, into: &mut BTreeSet<Name>) {
        match self {
            Pattern::Wild => {}
            Pattern::Name(name) => {
                into.insert(name.clone());
            }
            Pattern::Ctor(name, fields) => {
                into.insert(name.clone());
                for field in fields {
                    field.names(into);
                }
            }
        }
    }

    /// Whether this pattern binds a field directly (or ignores it) rather than naming a
    /// constructor: a flat field is the shape the old arm set wrote.
    pub fn is_flat(&self) -> bool {
        matches!(self, Pattern::Wild | Pattern::Name(_))
    }

    /// Every binder name in a list of field patterns, left to right.
    pub fn field_binders(fields: &[Pattern]) -> Vec<Name> {
        let mut into = Vec::new();
        for field in fields {
            field.collect_binders(&mut into);
        }
        into
    }

    /// The text of a list of field patterns as an arm writes them, `zero`, `succ(k)` or empty.
    pub fn fields_text(fields: &[Pattern]) -> String {
        fields
            .iter()
            .map(Pattern::text)
            .collect::<Vec<_>>()
            .join(", ")
    }
}
