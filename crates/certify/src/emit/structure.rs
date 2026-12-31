//! A lemma's Lean declaration: its binders and premises, then every numbered step as a named
//! hypothesis, so a Lean message reads back to the step that failed.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use ast::{
    Argument, Atom, Formula, Justification, Lemma, LemmaBody, Name, Param, Proof, Ref, Rule, Step,
    Term, Value,
};
use kernel::block::{self, Expectation};
use kernel::env::{Env, Recorded, bind_params, comparison};
use kernel::sort::{Scope, Sort, Sorts};
use kernel::subst::{Fresh, free_vars, predicate_holes, replace_term};

use super::{
    Citation, SourceLines, arith, blocks, connectives, equality, law_text, line, lines_at, marker,
    minimal_bridge, quantifiers, relation_constant, sets,
};
use crate::translate::{self, Collected, Ctx};

/// One free sort as the citing file's table spells it: the declaring file's variable becomes a
/// fresh variable here, and one index of one file is one variable within one `absorb`.
fn remint(
    sorts: &mut Sorts,
    minted: &mut BTreeMap<SortKey, Sort>,
    sort: &Sort,
    env: &kernel::env::Env,
) -> Sort {
    match sort {
        // A declaration's sort parameter is open at the citation, as the callee's `{α : Type}` is.
        Sort::Opaque(name)
            if env.datatype_parameter(name)
                || (env.datatype(name).is_none() && !env.is_carrier(name)) =>
        {
            let key = SortKey::Parameter(name.clone());
            minted.entry(key).or_insert_with(|| sorts.fresh()).clone()
        }
        Sort::Var(index) => {
            let key = SortKey::Variable(*index);
            minted.entry(key).or_insert_with(|| sorts.fresh()).clone()
        }
        Sort::Set(inner) => Sort::Set(Box::new(remint(sorts, minted, inner, env))),
        Sort::Seq(inner) => Sort::Seq(Box::new(remint(sorts, minted, inner, env))),
        Sort::Product(left, right) => Sort::Product(
            Box::new(remint(sorts, minted, left, env)),
            Box::new(remint(sorts, minted, right, env)),
        ),
        other => other.clone(),
    }
}

/// What one minted sort stands for: an unsolved index, or a declaration parameter's name.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum SortKey {
    Variable(u32),
    Parameter(String),
}

/// The elaborated sort of each parameter of every lemma already emitted in this file, and the
/// element sort each one's `nil`s are one instantiation of: the kernel's `Signature` holds no sort.
#[derive(Default)]
pub(super) struct Signatures {
    lemmas: BTreeMap<String, BTreeMap<String, Elaborated>>,
    nils: BTreeMap<String, Sort>,
}

#[derive(Clone)]
enum Elaborated {
    /// The sort the declaration fixed for a value parameter.
    Value(Sort),
    /// The sorts it applied each argument of a predicate parameter at, `None` where it never did.
    Predicate(Vec<Option<Sort>>),
}

impl Elaborated {
    /// This citation's copy of a parameter the callee's declaration left open: one fresh variable per
    /// sort the signature left free, and a sort the declaration fixed as it stands.
    fn instantiate(
        &self,
        sorts: &mut Sorts,
        minted: &mut BTreeMap<SortKey, Sort>,
        env: &kernel::env::Env,
    ) -> Elaborated {
        match self {
            Elaborated::Value(sort) => Elaborated::Value(remint(sorts, minted, sort, env)),
            Elaborated::Predicate(slots) => Elaborated::Predicate(
                slots
                    .iter()
                    .map(|slot| slot.as_ref().map(|sort| remint(sorts, minted, sort, env)))
                    .collect(),
            ),
        }
    }
}

impl Signatures {
    /// What the declaration fixed about each of its parameters: the scope it bound them in and the
    /// sorts its translation collected.
    pub(super) fn record(
        &mut self,
        name: &str,
        params: &[Param],
        scope: &Scope,
        collected: &Collected,
        sorts: &mut Sorts,
    ) {
        let mut held = BTreeMap::new();
        for param in params {
            let (name, elaborated) = match param {
                Param::Value { name, .. } => {
                    let held = scope
                        .sort(name)
                        .expect("a value parameter is bound in its lemma's scope");
                    (name, Elaborated::Value(sorts.settle(held)))
                }
                Param::Predicate { name, arity } => (
                    name,
                    Elaborated::Predicate(
                        collected
                            .parameter_sorts(name)
                            .map(|held| {
                                held.iter()
                                    .map(|sort| sort.as_ref().map(|sort| sorts.settle(sort)))
                                    .collect()
                            })
                            .unwrap_or_else(|| vec![None; *arity]),
                    ),
                ),
            };
            held.insert(name.clone(), elaborated);
        }
        self.lemmas.insert(name.to_owned(), held);
        match collected.nil() {
            Some(nil) => {
                let nil = sorts.settle(nil);
                self.nils.insert(name.to_owned(), nil);
            }
            None => {
                self.nils.remove(name);
            }
        }
    }

    fn get(&self, lemma: &str, param: &str) -> Option<&Elaborated> {
        self.lemmas.get(lemma)?.get(param)
    }

    /// The element sort the declaration's `nil`s are one instantiation of, if it wrote one.
    fn nil(&self, lemma: &str) -> Option<&Sort> {
        self.nils.get(lemma)
    }

    /// Copy every lemma a used module wrote, so a citing file reads the cited declaration's sorts as
    /// the file that declares it fixed them: a variable that file left free is its table's index, so
    /// here it is minted again and no index of one file names a sort of another.
    pub(super) fn absorb(&mut self, other: &Signatures, sorts: &mut Sorts, env: &kernel::env::Env) {
        let mut minted = BTreeMap::new();
        for (name, held) in &other.lemmas {
            let mut renamed = BTreeMap::new();
            for (param, elaborated) in held {
                let elaborated = match elaborated {
                    Elaborated::Value(sort) => {
                        Elaborated::Value(remint(sorts, &mut minted, sort, env))
                    }
                    Elaborated::Predicate(slots) => Elaborated::Predicate(
                        slots
                            .iter()
                            .map(|slot| {
                                slot.as_ref()
                                    .map(|sort| remint(sorts, &mut minted, sort, env))
                            })
                            .collect(),
                    ),
                };
                renamed.insert(param.clone(), elaborated);
            }
            self.lemmas.insert(name.clone(), renamed);
        }
        for (name, nil) in &other.nils {
            self.nils
                .insert(name.clone(), remint(sorts, &mut minted, nil, env));
        }
    }

    /// The signatures this module wrote for its own lemmas, without the ones it used: a file that
    /// uses this module reads only what this module declares.
    pub(super) fn only<'a>(&self, names: impl Iterator<Item = &'a str>) -> Signatures {
        let mut held = Signatures::default();
        for name in names {
            if let Some(elaborated) = self.lemmas.get(name) {
                held.lemmas.insert(name.to_owned(), elaborated.clone());
            }
            if let Some(nil) = self.nils.get(name) {
                held.nils.insert(name.to_owned(), nil.clone());
            }
        }
        held
    }
}

/// What one emitted file reads besides its declarations: its source lines, the Lean name each
/// imported name is spelled by, its citations, and the equation theorems of its measures.
#[derive(Clone, Copy)]
pub(super) struct File<'a> {
    pub path: &'a Path,
    pub lines: &'a SourceLines,
    pub named: &'a BTreeMap<ast::Name, String>,
    pub citations: &'a BTreeMap<ast::Name, Citation>,
    pub equations: &'a [String],
}

/// A lemma's Lean declaration: a theorem for a proof, a theorem for a `lean:` import the Lean tree
/// holds, an axiom for a statement attributed elsewhere or assumed outright.
pub(super) fn lemma_text(
    env: &mut Env,
    sorts: &mut Sorts,
    lemma: &Lemma,
    file: File<'_>,
    signatures: &mut Signatures,
) -> Result<String, String> {
    let mut scope = Scope::default();
    bind_params(&mut scope, &lemma.params, env, sorts);
    env.open_parameters(&lemma.params);
    let translated = lemma_text_of(env, sorts, lemma, &scope, file, signatures);
    env.close_parameters();
    translated
}

fn lemma_text_of(
    env: &mut Env,
    sorts: &mut Sorts,
    lemma: &Lemma,
    scope: &Scope,
    file: File<'_>,
    signatures: &mut Signatures,
) -> Result<String, String> {
    let mut walk = Walk {
        env,
        sorts,
        recorded: Recorded::default(),
        collected: Collected::default(),
        statements: BTreeMap::new(),
        written: BTreeMap::new(),
        premises: BTreeMap::new(),
        held: BTreeMap::new(),
        scopes: BTreeMap::new(),
        scope: scope.clone(),
        ledger: file.path.to_path_buf(),
        lines: file.lines,
        lemma: lemma.name.clone(),
        signatures,
        named: file.named,
        equations: file.equations,
    };
    let mut visible = BTreeMap::new();
    walk.env.unpresume();
    for (index, given) in lemma.given.iter().enumerate() {
        if given.number as usize != index + 1 {
            return Err(format!(
                "premise {} comes before premise {}",
                index, given.number
            ));
        }
        let normalized = walk.prepare(given.number, &given.formula, scope)?;
        if normalized != given.formula && walk.has_bare_parameterized_constructor(&normalized) {
            walk.prepare_written(given.number, &given.formula, scope)?;
        }
        visible.insert(given.number, (normalized, given.formula.clone()));
    }
    walk.prepare(CONCLUSION, &lemma.prove, scope)?;

    let proof = match &lemma.body {
        LemmaBody::Import(_) | LemmaBody::Axiom => None,
        LemmaBody::Both { .. } => {
            return Err(format!(
                "{} carries both a proof and a source, and a lemma is one or the other",
                lemma.name
            ));
        }
        LemmaBody::Proof(proof) => Some(proof),
    };
    if let Some(proof) = proof {
        let mut frame = kernel::block::Frame::new(scope.clone(), visible);
        let mut next = lemma.given.len() as u32 + 1;
        walk.play(proof, &mut frame, &mut next)?;
    }
    // Every statement is translated once and discarded, in the order the text is written.
    walk.settle(lemma, proof);
    walk.collected.nil_demand(walk.sorts, &walk.recorded)?;
    walk.collected = Collected::default();

    let mut condition_binders = Vec::new();
    {
        let params: BTreeSet<&str> = lemma
            .params
            .iter()
            .filter_map(|param| match param {
                Param::Value { name, .. } => Some(name.as_str()),
                Param::Predicate { .. } => None,
            })
            .collect();
        let predicates: Vec<&str> = lemma
            .params
            .iter()
            .filter_map(|param| match param {
                Param::Predicate { name, .. } => Some(name.as_str()),
                Param::Value { .. } => None,
            })
            .collect();
        let mut conditions: Vec<&Formula> = Vec::new();
        for statement in walk.statements.values() {
            walk_terms(statement, &mut |term| {
                if let Term::Cond(condition, _, _) = term
                    && free_vars(condition)
                        .iter()
                        .all(|name| params.contains(name.as_str()))
                    && predicates
                        .iter()
                        .any(|predicate| kernel::subst::mentions(condition, predicate))
                    && !conditions.iter().any(|held| **held == **condition)
                {
                    conditions.push(condition);
                }
            });
        }
        let mut ctx = Ctx::new(walk.env, walk.sorts, &walk.recorded, &mut walk.collected);
        ctx.qualify(file.named);
        for (index, condition) in conditions.into_iter().enumerate() {
            let condition = ctx.formula(condition)?;
            condition_binders.push(format!("[inst_cond_{index} : Decidable ({condition})]"));
        }
    }

    let mut givens = Vec::new();
    for given in &lemma.given {
        givens.push(format!(
            "(h{} : {})",
            given.number,
            walk.text_written(given.number, None)?
        ));
    }
    let conclusion = walk.text(CONCLUSION, None)?;
    let steps = match proof {
        Some(proof) => walk.write(proof, 1)?,
        None => String::new(),
    };
    walk.signatures.record(
        &lemma.name,
        &lemma.params,
        &walk.scope,
        &walk.collected,
        walk.sorts,
    );
    let Walk {
        env,
        sorts,
        mut collected,
        ..
    } = walk;

    // Every binder's sort text is composed before any type parameter is written.
    let recorded = Recorded::default();
    let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
    ctx.qualify(file.named);
    let explicit: BTreeSet<Name> = lemma
        .params
        .iter()
        .map(|param| param.name().to_owned())
        .collect();
    let mut index_names = BTreeMap::new();
    for param in &lemma.params {
        if let Param::Value {
            sort: Some(sort), ..
        } = param
        {
            collect_index_vars_from_sort(sort, env, &mut index_names);
        }
    }
    let mut index_binders = Vec::new();
    for (name, sort) in index_names {
        if explicit.contains(&name) {
            continue;
        }
        let sort = ctx.sort(&translate::sort_name(&sort)?)?;
        index_binders.push(format!("{{{name} : {sort}}}"));
    }
    let mut binders = Vec::new();
    for param in &lemma.params {
        match param {
            Param::Value { name, .. } => {
                let sort = scope
                    .sort(name)
                    .cloned()
                    .ok_or_else(|| format!("{name} is not in scope"))?;
                let sort = ctx.resolve(&sort);
                binders.push(ctx.binder(name, &sort)?);
            }
            Param::Predicate { name, arity } => {
                let held = ctx.collected_parameter(name).map(<[Option<Sort>]>::to_vec);
                let mut types = Vec::new();
                for position in 0..*arity {
                    match held
                        .as_ref()
                        .and_then(|held| held.get(position).cloned().flatten())
                    {
                        Some(sort) => types.push(ctx.sort(&sort)?),
                        None => types.push(ctx.fresh_sort()?),
                    }
                }
                if *arity == 0 {
                    binders.push(format!("{{{name} : Prop}}"));
                } else {
                    binders.push(format!("{{{name} : {} → Prop}}", types.join(" → ")));
                }
            }
        }
    }
    let types: Vec<String> = ctx
        .collected_types()
        .iter()
        .map(|index| format!("{{α{index} : Type}}"))
        .collect();
    let parts: Vec<String> = types
        .into_iter()
        .chain(index_binders)
        .chain(binders)
        .chain(condition_binders)
        .chain(givens)
        .collect();
    let header = if parts.is_empty() {
        String::new()
    } else {
        format!(" {} ", parts.join(" "))
    };

    let marker = match file.lines.header(&lemma.name) {
        Some(number) => format!("{}\n", marker(file.path, number, 0)),
        None => String::new(),
    };
    Ok(match (&lemma.body, proof) {
        (LemmaBody::Axiom, _) => {
            format!("{marker}axiom {}{header}: {conclusion}\n\n", lemma.name)
        }
        // A held module names the declaration this clause proves; no other clause names a Lean term.
        (LemmaBody::Import(_), _) => match file.citations.get(&lemma.name) {
            Some(citation) => format!(
                "{marker}theorem {}{header}: {conclusion} := by\n  exact {}\n\n",
                lemma.name, citation.constant
            ),
            None => format!("{marker}axiom {}{header}: {conclusion}\n\n", lemma.name),
        },
        (_, Some(_)) => format!(
            "{marker}{}theorem {}{header}: {conclusion} := by\n{steps}\n\n",
            equation_attribute(&lemma.prove),
            lemma.name
        ),
        (_, None) => format!("{marker}axiom {}{header}: {conclusion}\n\n", lemma.name),
    })
}

fn collect_index_vars_from_sort(
    sort: &ast::SortName,
    env: &Env,
    into: &mut BTreeMap<Name, ast::SortName>,
) {
    match sort {
        ast::SortName::Indexed(family, arguments, terms) => {
            let index_sorts: Vec<ast::SortName> = env
                .datatype(family)
                .map(|data| {
                    data.value_params
                        .iter()
                        .chain(&data.indices)
                        .map(|parameter| parameter.sort.clone())
                        .collect()
                })
                .unwrap_or_default();
            for argument in arguments {
                collect_index_vars_from_sort(argument, env, into);
            }
            for (component, term) in terms.iter().enumerate() {
                let index_sort = index_sorts
                    .get(component)
                    .cloned()
                    .unwrap_or(ast::SortName::Int);
                collect_index_vars_from_term(term, env, Some(&index_sort), into);
            }
        }
        ast::SortName::Applied(_, arguments) => {
            for argument in arguments {
                collect_index_vars_from_sort(argument, env, into);
            }
        }
        ast::SortName::Seq(inner) | ast::SortName::Set(inner) => {
            collect_index_vars_from_sort(inner, env, into)
        }
        ast::SortName::Product(a, b) => {
            collect_index_vars_from_sort(a, env, into);
            collect_index_vars_from_sort(b, env, into);
        }
        _ => {}
    }
}

fn collect_index_vars_from_term(
    term: &ast::Term,
    env: &Env,
    index_sort: Option<&ast::SortName>,
    into: &mut BTreeMap<Name, ast::SortName>,
) {
    match term {
        ast::Term::Var(name) => {
            if !env.datatypes().parameter(name) && env.constructor(name).is_none() {
                into.entry(name.clone())
                    .or_insert_with(|| index_sort.cloned().unwrap_or(ast::SortName::Int));
            }
        }
        ast::Term::Add(a, b) | ast::Term::Sub(a, b) | ast::Term::Mul(a, b) => {
            collect_index_vars_from_term(a, env, index_sort, into);
            collect_index_vars_from_term(b, env, index_sort, into);
        }
        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
            for argument in args {
                collect_index_vars_from_term(argument, env, index_sort, into);
            }
        }
        _ => {}
    }
}

/// The attribute a lemma's theorem carries: an equation whose one end is a conditional is one of
/// the conditional's equations, the rewrite Lean's `if_pos`/`if_neg` make, so it is emitted
/// `@[simp]` the way a measure's equations are. Every other theorem carries none.
fn equation_attribute(statement: &Formula) -> &'static str {
    let Formula::Atom(Atom::Eq(left, right)) = statement else {
        return "";
    };
    if matches!(left, Term::Cond(..)) || matches!(right, Term::Cond(..)) {
        "@[simp] "
    } else {
        ""
    }
}

/// The number a lemma's conclusion is kept under: the premises and the steps are numbered from one.
const CONCLUSION: u32 = 0;

/// What the enclosing step says about its nested proofs.
struct Nesting<'a> {
    rule: &'a Rule,
    refs: &'a [Ref],
    blocks: &'a [Proof],
    statement: &'a Formula,
    frame: &'a kernel::block::Frame,
}

struct Walk<'a> {
    env: &'a mut Env,
    sorts: &'a mut Sorts,
    recorded: Recorded,
    collected: Collected,
    statements: BTreeMap<u32, Box<Formula>>,
    /// The written formula of each premise, before normalization unfolds a definition inside it.
    written: BTreeMap<u32, Box<Formula>>,
    /// The hypotheses in force at each step, for a rule that re-reads a statement at emit time.
    premises: BTreeMap<u32, Vec<Formula>>,
    /// The Lean names those hypotheses are bound under.
    held: BTreeMap<u32, Vec<String>>,
    scopes: BTreeMap<u32, Scope>,
    scope: Scope,
    ledger: PathBuf,
    lines: &'a SourceLines,
    lemma: String,
    signatures: &'a mut Signatures,
    named: &'a BTreeMap<ast::Name, String>,
    equations: &'a [String],
}

/// The two sides of a constructor equality: the sort both construct, and each side's clause and
/// fields, which the injectivity and the apartness law are applied to.
/// The sort, whether built-in, clause, fields and optional index of one constructor application.
type ApplicationText = (Name, bool, Name, Vec<String>, Option<Vec<Term>>, Sort);

struct Pairing {
    sort: Name,
    /// Whether the declaration is the sequence family's, whose four laws are the prelude's `List` ones.
    builtin: bool,
    before: Name,
    before_fields: Vec<String>,
    before_index: Option<Vec<Term>>,
    after: Name,
    after_fields: Vec<String>,
    after_index: Option<Vec<Term>>,
}

impl Walk<'_> {
    fn equation_list(&self) -> String {
        format!(
            "Set.mem_setOf_eq, Set.mem_univ, true_and, Ledger.length_eq, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_zero, Ledger.seq_nth, Int.add_sub_cancel, Ledger.gfold_nil, {}, ← Int.add_assoc",
            self.equations.join(", ")
        )
    }

    /// A declaration's own statement — a `given:` line, or the `prove:` line — reads the scope, so a
    /// binder repeating a name it binds is refused, as the replay refuses it.
    fn prepare(
        &mut self,
        number: u32,
        formula: &Formula,
        scope: &Scope,
    ) -> Result<Formula, String> {
        self.prepare_with(number, formula, scope, Some(scope))
    }

    /// Whether a premise contains a bare nullary constructor of a parameterized declared sort, the
    /// shape whose concrete sort arguments normalization can erase when it unfolds a definition.
    fn has_bare_parameterized_constructor(&self, formula: &Formula) -> bool {
        let mut found = false;
        walk_terms(formula, &mut |term| {
            if found {
                return;
            }
            if let ast::Term::Var(name) = term
                && let Some((data, _)) = self.env.constructor(name)
                && !data.builtin()
                && !data.params.is_empty()
                && data.value_params.is_empty()
                && data.indices.is_empty()
            {
                found = true;
            }
        });
        found
    }

    /// Keep a premise's written formula and elaborate it for the theorem signature, so a definition
    /// unfolded during normalization does not lose the sort its application fixed.
    fn prepare_written(
        &mut self,
        number: u32,
        formula: &Formula,
        scope: &Scope,
    ) -> Result<(), String> {
        let held = Box::new(formula.clone());
        let mut trial_sorts = self.sorts.clone();
        let mut trial_recorded = Recorded::default();
        if translate::elaborate(
            self.env,
            &mut trial_sorts,
            &mut trial_recorded,
            &held,
            scope,
        )
        .is_ok()
        {
            translate::elaborate(self.env, self.sorts, &mut self.recorded, &held, scope)?;
            self.written.insert(number, held);
        }
        Ok(())
    }

    /// A step's statement names its binders after the statement it instantiates, so no name is read
    /// from the scope here: `all t in Z: ...` after a lemma parameterised by `t` is the instance the
    /// citation spells.
    fn prepare_step(
        &mut self,
        number: u32,
        formula: &Formula,
        scope: &Scope,
    ) -> Result<Formula, String> {
        self.prepare_with(number, formula, scope, None)
    }

    /// Normalize one statement, keep it by its number, and elaborate it into the file's `Sorts`.
    fn prepare_with(
        &mut self,
        number: u32,
        formula: &Formula,
        scope: &Scope,
        declared: Option<&Scope>,
    ) -> Result<Formula, String> {
        if let Some(reason) = kernel::check::shadowing(formula, self.env, declared) {
            return Err(reason);
        }
        let normalized = self.env.normalize(formula)?;
        self.statements.insert(number, Box::new(normalized));
        self.scopes.insert(number, scope.clone());
        let held = &self.statements[&number];
        translate::elaborate(self.env, self.sorts, &mut self.recorded, held, scope)?;
        Ok((**held).clone())
    }

    /// One statement's Lean text, at the sorts the whole lemma finally fixed.
    fn text(&mut self, number: u32, primitive: Option<ast::PrimitiveId>) -> Result<String, String> {
        self.text_of(number, primitive, false)
    }

    /// A premise's written formula as Lean, for the theorem signature.
    fn text_written(
        &mut self,
        number: u32,
        primitive: Option<ast::PrimitiveId>,
    ) -> Result<String, String> {
        self.text_of(number, primitive, true)
    }

    fn text_of(
        &mut self,
        number: u32,
        primitive: Option<ast::PrimitiveId>,
        written: bool,
    ) -> Result<String, String> {
        let held = if written {
            self.written
                .get(&number)
                .unwrap_or(&self.statements[&number])
        } else {
            &self.statements[&number]
        };
        let unresolved = unresolved(held, &self.recorded, self.sorts);
        if let (Some(primitive), Some(reason)) = (primitive, unresolved) {
            return Err(format!("{primitive} reads one sort, and {reason}"));
        }
        let mut ctx = Ctx::new(self.env, self.sorts, &self.recorded, &mut self.collected);
        ctx.qualify(self.named);
        let scope = self.scopes.get(&number).unwrap_or(&self.scope);
        for (name, sort) in scope.bindings() {
            ctx.note_carrier_binder(sort, name);
        }
        for name in scope.names() {
            ctx.push_local(name.clone(), name);
        }
        ctx.formula(held)
    }

    /// Run the translation over every statement and discard the text, so the sort a predicate
    /// parameter's arguments were applied at is decided before any line is written.
    fn settle(&mut self, lemma: &Lemma, proof: Option<&Proof>) {
        for given in &lemma.given {
            let _ = self.text_written(given.number, None);
        }
        let _ = self.text(CONCLUSION, None);
        if let Some(proof) = proof {
            self.settle_proof(proof);
        }
    }

    fn settle_proof(&mut self, proof: &Proof) {
        for step in &proof.steps {
            if matches!(
                &step.justification,
                Justification::Rule {
                    rule: Rule::DataInduction,
                    ..
                }
            ) {
                // The rule is stated at the element sort its conclusion names, and a conclusion over
                // any other declared sort names none.
                if let Ok(element) = self.induction_element(step.number) {
                    self.collected.nil_sort(self.sorts, &element);
                }
            }
            // A cited declaration's `nil`s are this declaration's one instantiation too.
            if let Justification::Cite { lemma, .. } = &step.justification {
                self.unite_nils(lemma);
            }
            let _ = self.text(step.number, None);
            if let ast::Justification::Block { blocks, .. } = &step.justification {
                for nested in blocks {
                    self.settle_proof(nested);
                }
            }
        }
    }

    /// The element sort a `data_induction` step induces at: the `Seq T` its conclusion names, as the
    /// elaboration that read the statement sorted it.
    fn induction_element(&mut self, number: u32) -> Result<Sort, String> {
        let statement = self.statement(number)?.clone();
        let Formula::All(bind) = &statement else {
            return Err(format!(
                "data_induction concludes `all xs in Seq T: P(xs)`, not `{statement}`"
            ));
        };
        let scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        kernel::env::induction_element(&bind.set, &scope, self.env, self.sorts)
    }

    /// Write a proof's steps and close at the statement it reaches.
    fn write(&mut self, proof: &Proof, depth: usize) -> Result<String, String> {
        let mut out = String::new();
        for step in &proof.steps {
            out.push_str(&self.step(step, depth)?);
        }
        let last = proof
            .steps
            .last()
            .ok_or_else(|| "the proof has no steps".to_owned())?;
        out.push_str(&self.close(last.number, depth));
        Ok(out)
    }

    /// The line that hands a block's last statement to the conclusion it owes: `exact hN`, or the
    /// same re-read through the equation theorems of a definition that states a measure.
    fn close(&self, last: u32, depth: usize) -> String {
        if self.equations.is_empty() {
            return lines_at(depth, &blocks::close(last));
        }
        let mut out = String::new();
        line(&mut out, depth, "first");
        line(&mut out, depth + 1, "| (");
        out.push_str(&lines_at(depth + 2, &blocks::close(last)));
        line(&mut out, depth + 2, ")");
        line(&mut out, depth + 1, "| (");
        line(
            &mut out,
            depth + 3,
            &format!(
                "simpa (discharger := omega) only [{}] using h{last}",
                self.equation_list()
            ),
        );
        line(&mut out, depth + 2, ")");
        out
    }

    /// Write the steps after a block's opening line, then close at what the block reaches.
    fn rest(&mut self, proof: &Proof, depth: usize) -> Result<String, String> {
        let mut out = String::new();
        for step in proof.steps.iter().skip(1) {
            out.push_str(&self.step(step, depth)?);
        }
        let last = proof
            .steps
            .last()
            .ok_or_else(|| "the nested proof has no steps".to_owned())?;
        out.push_str(&self.close(last.number, depth));
        Ok(out)
    }

    /// One numbered step: a named hypothesis whose tactic is the rule's, or a block's recipe.
    fn step(&mut self, step: &Step, depth: usize) -> Result<String, String> {
        if let Some(held) = self.premises.get(&step.number).cloned() {
            self.env.presume(&held);
        }
        let primitive = match &step.justification {
            Justification::Rule { rule, .. } => rule.primitive(),
            Justification::Invoked { primitive, .. } => Some(primitive.clone()),
            _ => None,
        };
        if let Justification::Cite { lemma, .. } = &step.justification {
            self.unite_nils(lemma);
        }
        let text = self.text(step.number, primitive)?;
        let mut out = String::new();
        self.mark(&mut out, depth, step.number);
        line(
            &mut out,
            depth,
            &format!("have h{} : {text} := by", step.number),
        );
        line(
            &mut out,
            depth + 1,
            &format!("-- {}", translate::justification(&step.justification)),
        );
        // A measure definition states its equations as theorems, not definitional equalities, so
        // the rule's own tactic runs first and a step it cannot close is re-read through them.
        let tactic = match &step.justification {
            Justification::Rule {
                rule,
                refs,
                terms,
                arguments,
            } => {
                if self.equations.is_empty() {
                    self.rule(step.number, *rule, refs, terms, arguments, depth + 1)?
                } else {
                    self.rule(step.number, *rule, refs, terms, arguments, depth + 4)?
                }
            }
            Justification::Block {
                rule, refs, blocks, ..
            } => {
                if self.equations.is_empty() {
                    self.block(step.number, *rule, refs, blocks, depth + 1)?
                } else {
                    self.block(step.number, *rule, refs, blocks, depth + 4)?
                }
            }
            Justification::Cite {
                lemma,
                refs,
                arguments,
            } => {
                if self.equations.is_empty() {
                    self.cite(step.number, lemma, refs, arguments, depth + 1)?
                } else {
                    self.cite(step.number, lemma, refs, arguments, depth + 4)?
                }
            }
            Justification::Invoked { refs, .. } => {
                if self.equations.is_empty() {
                    self.invoked(step.number, refs, depth + 1)?
                } else {
                    self.invoked(step.number, refs, depth + 4)?
                }
            }
        };
        if self.equations.is_empty() {
            out.push_str(&tactic);
            return Ok(out);
        }
        let list = self.equation_list();
        let expand = format!(
            "try simp only [Set.mem_setOf_eq, Set.mem_univ, true_and] at {}",
            self.held
                .get(&step.number)
                .map(|names| names.join(" "))
                .unwrap_or_default()
        );
        let expand = if self
            .held
            .get(&step.number)
            .is_some_and(|names| names.is_empty())
        {
            String::new()
        } else {
            expand
        };
        let names: Vec<String> = match &step.justification {
            Justification::Rule { refs, .. }
            | Justification::Cite { refs, .. }
            | Justification::Invoked { refs, .. } => {
                refs.iter().map(translate::reference).collect()
            }
            _ => Vec::new(),
        };
        match &step.justification {
            Justification::Rule {
                rule: Rule::EqRefl, ..
            } => {
                line(&mut out, depth + 1, "first");
                line(&mut out, depth + 2, "| (");
                out.push_str(&tactic);
                line(&mut out, depth + 3, ")");
                line(&mut out, depth + 2, "| (");
                if !expand.is_empty() {
                    line(&mut out, depth + 4, &expand);
                }
                line(
                    &mut out,
                    depth + 4,
                    &format!("simp (discharger := omega) only [{list}]"),
                );
                line(&mut out, depth + 3, ")");
            }
            Justification::Rule { .. } => {
                let application = if tactic.lines().count() == 1 {
                    tactic
                        .trim_start()
                        .strip_prefix("exact ")
                        .map(str::to_owned)
                } else {
                    None
                };
                let Some(application) = application else {
                    out.push_str(&tactic);
                    return Ok(out);
                };
                let wrapped = wrap_terms(&application, &names, &list);
                let sole = names.iter().any(|name| *name == application.trim());
                line(&mut out, depth + 1, "first");
                line(&mut out, depth + 2, "| (");
                out.push_str(&tactic);
                line(&mut out, depth + 3, ")");
                line(&mut out, depth + 2, "| (");
                if !expand.is_empty() {
                    line(&mut out, depth + 4, &expand);
                }
                if sole {
                    line(
                        &mut out,
                        depth + 4,
                        &format!("simpa (discharger := omega) only [{list}] using {application}"),
                    );
                } else {
                    line(&mut out, depth + 4, &format!("exact {wrapped}"));
                }
                line(&mut out, depth + 3, ")");
            }
            Justification::Cite { .. } | Justification::Invoked { .. } => {
                let application = tactic
                    .lines()
                    .next()
                    .and_then(|rule| rule.trim_start().strip_prefix("exact "))
                    .map(str::to_owned);
                let Some(application) = application else {
                    out.push_str(&tactic);
                    return Ok(out);
                };
                let suffix = if names.is_empty() {
                    String::new()
                } else {
                    format!(" {}", names.join(" "))
                };
                let wrapped = application.strip_suffix(&suffix).map(|head| {
                    let mut held = head.to_owned();
                    for name in &names {
                        held.push_str(&format!(
                            " (by simpa (discharger := omega) only [{list}] using {name})"
                        ));
                    }
                    held
                });
                line(&mut out, depth + 1, "first");
                line(&mut out, depth + 2, "| (");
                out.push_str(&tactic);
                line(&mut out, depth + 3, ")");
                line(&mut out, depth + 2, "| (");
                line(
                    &mut out,
                    depth + 4,
                    &format!("simpa (discharger := omega) only [{list}] using {application}"),
                );
                line(&mut out, depth + 3, ")");
                line(&mut out, depth + 2, "| (");
                if let Some(wrapped) = &wrapped {
                    line(
                        &mut out,
                        depth + 4,
                        &format!("simpa (discharger := omega) only [{list}] using {wrapped}"),
                    );
                } else {
                    line(
                        &mut out,
                        depth + 4,
                        &format!("simpa (discharger := omega) only [{list}] using {application}"),
                    );
                }
                line(&mut out, depth + 3, ")");
                if wrapped.is_some() {
                    line(&mut out, depth + 2, "| (");
                    line(
                        &mut out,
                        depth + 4,
                        &format!("simpa (discharger := omega) only [{list}] using {application}"),
                    );
                    line(&mut out, depth + 3, ")");
                }
            }
            _ => out.push_str(&tactic),
        }
        Ok(out)
    }
    fn invoked(&mut self, number: u32, refs: &[Ref], depth: usize) -> Result<String, String> {
        let goal = self.statement(number)?.clone();
        let at = self.comparison(number);
        let cited = self.cited(refs)?;
        Ok(lines_at(depth, &arith::nlinarith(&goal, at, &cited)?))
    }

    fn mark(&self, out: &mut String, depth: usize, step: u32) {
        let number = self
            .lines
            .step(&self.lemma, step)
            .or_else(|| self.lines.header(&self.lemma))
            .unwrap_or(1);
        line(out, depth, &marker(&self.ledger, number, step));
    }

    /// The cited theorem with its parameters in binder order, then the premises; a sort the callee
    /// left free is this citation's.
    fn cite(
        &mut self,
        number: u32,
        lemma: &str,
        refs: &[Ref],
        arguments: &[Argument],
        depth: usize,
    ) -> Result<String, String> {
        let params = self
            .env
            .lemma(lemma)
            .ok_or_else(|| format!("{lemma} is not a lemma"))?
            .params
            .clone();
        // A hole follows the predicate argument it belongs to; an argument naming neither is refused.
        let supplied = ast::supplied(lemma, &params, arguments)?;
        let mut minted = BTreeMap::new();
        let mut instantiated: Vec<(String, Elaborated)> = Vec::new();
        for param in &params {
            let name = param.name().to_owned();
            instantiated.push((
                name.clone(),
                self.elaborated(lemma, &name)?
                    .instantiate(self.sorts, &mut minted, self.env),
            ));
        }
        let mut parts = Vec::new();
        for (name, elaborated) in &instantiated {
            let Some(held) = supplied.iter().find(|held| held.param.name() == name) else {
                continue;
            };
            let argument = held.argument;
            if let Elaborated::Value(wanted) = elaborated {
                let value = self
                    .env
                    .normalize_term(&value_term(self.env, &argument.value)?)?;
                self.positioned(number, wanted, &value)?;
            }
        }
        for (name, elaborated) in &instantiated {
            let text = match supplied.iter().find(|held| held.param.name() == *name) {
                Some(held) => {
                    self.argument(number, name, elaborated, &held.argument.value, &held.holes)?
                }
                None => self.absent(number, name, elaborated)?,
            };
            parts.push(format!("{name} := {text}"));
        }
        let mut application = match self.named.get(lemma) {
            Some(qualified) => qualified.clone(),
            None => match self.env.relations().fact_relation(lemma) {
                Some(relation) => {
                    format!("{}.{lemma}", super::datatype_block(self.named, relation))
                }
                None => lemma.to_owned(),
            },
        };
        for part in parts {
            application.push_str(&format!(" ({part})"));
        }
        for reference in refs {
            application.push(' ');
            application.push_str(&translate::reference(reference));
        }
        Ok(lines_at(depth, &[format!("exact {application}")]))
    }

    /// A declaration's free `nil` element sorts are one instantiation, and a cited declaration
    /// states one: the step and the instance it reaches are one Lean type once the citation's
    /// `nil` element sort is the calling declaration's.
    fn unite_nils(&mut self, lemma: &str) {
        if let Some(held) = self.signatures.nil(lemma).cloned() {
            self.collected.nil_sort(self.sorts, &held);
        }
    }

    /// What the cited declaration fixed about one of its parameters. A citation names a lemma of its
    /// own file, which the schedule writes first, so a miss is a refusal and not a bare signature.
    fn elaborated(&self, lemma: &str, param: &str) -> Result<Elaborated, String> {
        self.signatures.get(lemma, param).cloned().ok_or_else(|| {
            format!("{lemma} is cited before this file writes it, so {param} has no sort")
        })
    }

    /// An argument the citation leaves out: the replay leaves the parameter free, so the citing
    /// lemma's variable of the same name fills the binder.
    fn absent(
        &mut self,
        number: u32,
        name: &str,
        elaborated: &Elaborated,
    ) -> Result<String, String> {
        match elaborated {
            Elaborated::Value(wanted) => {
                self.value_text(number, wanted, &Term::Var(name.to_owned()))
            }
            Elaborated::Predicate(_) => Ok(name.to_owned()),
        }
    }

    /// A value term at the cited parameter's sort, unfolded first as the replay unfolds it.
    fn value_text(&mut self, number: u32, wanted: &Sort, term: &Term) -> Result<String, String> {
        // The argument reads at the stable form the statements are emitted in: a citation's value
        // argument stands beside the hypotheses those statements wrote, so both spell the term one way.
        let held = self.env.premises();
        self.env.unpresume();
        let normalized = self.env.normalize_term(term);
        self.env.presume(&held);
        let term = normalized?;
        let (recorded, at) = self.positioned(number, wanted, &term)?;
        self.render(&recorded, &term, &at)
    }

    /// What one elaboration recorded for `term`, and the sort of the position it fills: the cited
    /// parameter's, which Lean applies the argument at. A position the declaration left open takes the
    /// sort an argument fixed, and one citation unifies them all before it writes any.
    fn positioned(
        &mut self,
        number: u32,
        wanted: &Sort,
        term: &Term,
    ) -> Result<(Recorded, Sort), String> {
        let scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let mut recorded = Recorded::default();
        let own = kernel::env::sort_of(term, &scope, self.env, self.sorts, &mut recorded)?;
        let wanted = self.sorts.find(wanted);
        let _ = self.sorts.unify(&wanted, &own);
        Ok((recorded, self.sorts.find(&wanted)))
    }

    /// A term as Lean text at a sort, at what one elaboration recorded for it.
    fn render(&mut self, recorded: &Recorded, term: &Term, at: &Sort) -> Result<String, String> {
        let mut ctx = Ctx::new(self.env, self.sorts, recorded, &mut self.collected);
        ctx.qualify(self.named);
        ctx.term(term, at)
    }

    /// One argument as the Lean value its parameter takes: a term at the parameter's sort, a lambda
    /// over its hole, or a proposition. An argument is unfolded first, as the replay unfolds the
    /// citation, so a name that is a macro stands as its body.
    fn argument(
        &mut self,
        number: u32,
        name: &str,
        elaborated: &Elaborated,
        value: &Value,
        holes: &[Name],
    ) -> Result<String, String> {
        match elaborated {
            Elaborated::Value(wanted) => {
                self.value_text(number, wanted, &value_term(self.env, value)?)
            }
            Elaborated::Predicate(arguments) => {
                let Value::Formula(body) = value else {
                    return Err(format!(
                        "a predicate parameter takes a statement, not `{value:?}`"
                    ));
                };
                self.predicate_text(number, name, arguments, body, holes)
            }
        }
    }

    /// A predicate argument as the lambda over its holes, at the sorts the declaration fixed; a `None`
    /// argument takes a fresh sort.
    fn predicate_text(
        &mut self,
        number: u32,
        name: &str,
        arguments: &[Option<Sort>],
        body: &Formula,
        named: &[Name],
    ) -> Result<String, String> {
        let mut scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let holes = predicate_holes(
            name,
            arguments.len(),
            body,
            &scope.names(),
            &|nom| self.env.declares(nom) || self.env.parameter(nom).is_some(),
            named,
        )?;
        let mut bound = Vec::new();
        let mut sorts = Vec::new();
        if let Some(holes) = holes {
            for (position, hole) in holes.holes.iter().enumerate() {
                let element = match arguments.get(position).and_then(Option::as_ref) {
                    Some(sort) => match self.sorts.find(sort) {
                        Sort::Var(_) => self.sorts.fresh(),
                        found => found,
                    },
                    None => self.sorts.fresh(),
                };
                scope.bind(hole.clone(), element.clone());
                bound.push(hole.clone());
                sorts.push(element);
            }
        }
        let body = &self.env.normalize(body)?;
        let mut recorded = Recorded::default();
        translate::elaborate(self.env, self.sorts, &mut recorded, body, &scope)?;
        let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
        ctx.qualify(self.named);
        // Each binder carries its type, so Lean solves the motive's element from it.
        let mut binders = Vec::new();
        for (hole, sort) in bound.iter().zip(&sorts) {
            binders.push(format!("({hole} : {})", ctx.sort(sort)?));
        }
        let text = ctx.formula(body)?;
        Ok(if binders.is_empty() {
            text
        } else {
            format!("fun {} => {text}", binders.join(" "))
        })
    }

    fn rule(
        &mut self,
        number: u32,
        rule: Rule,
        refs: &[Ref],
        _terms: &[Term],
        arguments: &[Argument],
        depth: usize,
    ) -> Result<String, String> {
        Ok(match rule {
            Rule::Hypothesis => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &[format!("exact {held}")])
            }
            Rule::ModusPonens => {
                let first = self.fact(refs, 0)?.clone();
                let second = self.fact(refs, 1)?.clone();
                let one = self.name(refs, 0)?;
                let two = self.name(refs, 1)?;
                let (implication, argument) = if matches!(&first, Formula::Imply(antecedent, _) if **antecedent == second)
                {
                    (one, two)
                } else if matches!(&second, Formula::Imply(antecedent, _) if **antecedent == first)
                {
                    (two, one)
                } else {
                    return Err(format!(
                        "modus_ponens finds no `{}` in `{first}` and `{second}`",
                        self.statement(number)?
                    ));
                };
                lines_at(depth, &connectives::modus_ponens(&implication, &argument))
            }
            Rule::NotElim => {
                let first = self.fact(refs, 0)?.clone();
                let second = self.fact(refs, 1)?.clone();
                let one = self.name(refs, 0)?;
                let two = self.name(refs, 1)?;
                let (negation, argument) = match (&first, &second) {
                    (Formula::Not(inner), other) if **inner == *other => (one, two),
                    (other, Formula::Not(inner)) if **inner == *other => (two, one),
                    _ => {
                        return Err(format!(
                            "not_elim needs a statement and its negation, not `{first}` and \
                             `{second}`"
                        ));
                    }
                };
                lines_at(depth, &connectives::not_elim(&negation, &argument))
            }
            Rule::AndIntro => {
                let left = self.name(refs, 0)?;
                let right = self.name(refs, 1)?;
                lines_at(depth, &connectives::and_intro(&left, &right))
            }
            Rule::AndElimL => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &connectives::and_elim_l(&held))
            }
            Rule::AndElimR => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &connectives::and_elim_r(&held))
            }
            Rule::OrIntroL => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &connectives::or_intro_l(&held))
            }
            Rule::OrIntroR => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &connectives::or_intro_r(&held))
            }
            Rule::AllElim => {
                let all = self.name(refs, 0)?;
                let membership = self.membership(refs, 1)?;
                let witness = self.membership_term(membership)?;
                match self.fact(refs, 0)? {
                    Formula::All(bind) if matches!(&bind.set, Term::Seq(_)) => {
                        lines_at(depth, &quantifiers::all_elim_direct(&all, &witness))
                    }
                    _ => lines_at(
                        depth,
                        &quantifiers::all_elim(&all, &witness, &membership_name(refs, 1)),
                    ),
                }
            }
            Rule::SomeIntro => {
                let membership = self.name(refs, 0)?;
                let body = self.name(refs, 1)?;
                let term = self.membership(refs, 0)?;
                let witness = self.membership_term(term)?;
                lines_at(
                    depth,
                    &quantifiers::some_intro(&witness, &membership, &body),
                )
            }
            Rule::EqRefl => lines_at(depth, &equality::eq_refl()),
            Rule::EqSubst => {
                // The three formulas at the stable form the statements are emitted in: Lean reads
                // the step's text, so the direction the tactic rewrites is the one that text gives.
                let held_premises = self.env.premises();
                self.env.unpresume();
                let chosen = (|| -> Result<Vec<String>, String> {
                    let equality = self.env.normalize(self.fact(refs, 0)?)?;
                    let subject = self.env.normalize(self.fact(refs, 1)?)?;
                    let goal = self.env.normalize(self.statement(number)?)?;
                    let Formula::Atom(Atom::Eq(left, right)) = &equality else {
                        return Err(format!("eq_subst needs an equality, not `{equality}`"));
                    };
                    let mut fresh = Fresh::default();
                    let forwards = self
                        .env
                        .normalize(&replace_term(&subject, left, right, &mut fresh))?;
                    let mut fresh = Fresh::default();
                    let backwards = self
                        .env
                        .normalize(&replace_term(&subject, right, left, &mut fresh))?;
                    let mut fresh = Fresh::default();
                    let substituted_forwards = self
                        .env
                        .normalize(&replace_term(&goal, left, right, &mut fresh))?;
                    let mut fresh = Fresh::default();
                    let substituted_back = self
                        .env
                        .normalize(&replace_term(&goal, right, left, &mut fresh))?;
                    if same_rewrite(&forwards, &goal) {
                        Ok(vec!["forward".to_owned()])
                    } else if same_rewrite(&backwards, &goal) {
                        Ok(vec!["back".to_owned()])
                    } else if same_rewrite(&substituted_forwards, &subject) {
                        Ok(vec!["goal_forward".to_owned()])
                    } else if same_rewrite(&substituted_back, &subject) {
                        Ok(vec!["goal_back".to_owned()])
                    } else {
                        Err(format!(
                            "eq_subst finds no `{goal}` in `{subject}` with `{equality}`"
                        ))
                    }
                })();
                self.env.presume(&held_premises);
                let direction = chosen?.remove(0);
                let held = self.name(refs, 0)?;
                let content = self.name(refs, 1)?;
                let list = if self.equations.is_empty() {
                    String::new()
                } else {
                    self.equation_list()
                };
                match direction.as_str() {
                    "forward" => {
                        lines_at(depth, &equality::eq_subst_forward(&held, &content, &list))
                    }
                    "back" => lines_at(depth, &equality::eq_subst_back(&held, &content, &list)),
                    "goal_forward" => lines_at(
                        depth,
                        &equality::eq_subst_goal_forward(&held, &content, &list),
                    ),
                    _ => lines_at(depth, &equality::eq_subst_goal_back(&held, &content, &list)),
                }
            }
            Rule::SetExt => {
                let first = self.name(refs, 0)?;
                let second = self.name(refs, 1)?;
                lines_at(depth, &equality::set_ext(&first, &second))
            }
            Rule::ComprehendIn => {
                let inside = self.name(refs, 0)?;
                let condition = self.name(refs, 1)?;
                lines_at(depth, &sets::comprehend_in(&inside, &condition))
            }
            Rule::TheIntro => {
                let held = self.name(refs, 0)?;
                lines_at(
                    depth,
                    &[
                        format!("rw [dif_pos {held}]"),
                        format!("exact (Classical.choose_spec {held}).2.1"),
                    ],
                )
            }
            Rule::ComprehendOut => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &sets::comprehend_out(&held))
            }
            Rule::ZIn => {
                let element = self.membership_term(number)?;
                let statement = self
                    .statements
                    .get(&number)
                    .map(Box::as_ref)
                    .ok_or_else(|| format!("step {number} is not in scope"))?;
                let Formula::Atom(Atom::In(_, set)) = statement else {
                    return Err(format!(
                        "z_in concludes a membership, and `{statement}` is not one"
                    ));
                };
                match set {
                    Term::Seq(_) => lines_at(depth, &sets::z_in_seq()),
                    Term::Universe(_) => lines_at(depth, &sets::z_in_universe(&element)),
                    set => lines_at(depth, &sets::z_in_constant(&element, set)),
                }
            }
            Rule::Duality => {
                let first = self.fact(refs, 0)?.clone();
                let held = self.name(refs, 0)?;
                let tactic = duality(&first, &held)?;
                lines_at(depth, &tactic)
            }
            Rule::Classical => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &[format!("exact Classical.byContradiction {held}")])
            }
            Rule::ExFalso => {
                let held = self.name(refs, 0)?;
                lines_at(depth, &[format!("exact False.elim {held}")])
            }
            Rule::Arith => lines_at(depth, &arith::arith()),
            Rule::RatArith => {
                let goal = self.statement(number)?.clone();
                let complex = self.comparison(number);
                let cited = self.cited(refs)?;
                lines_at(depth, &arith::rat_arith(&goal, complex, &cited)?)
            }
            Rule::Ring => {
                let goal = self.statement(number)?.clone();
                let complex = self.comparison(number);
                let cited = self.cited(refs)?;
                lines_at(depth, &arith::ring(&goal, complex, &cited)?)
            }
            Rule::WellOrdering => {
                let set = self.set_text(number)?;
                let element = self.membership_term(self.membership(refs, 0)?)?;
                let membership = self.name(refs, 0)?;
                let bound = self.name(refs, 1)?;
                lines_at(
                    depth,
                    &arith::well_ordering(&set, &element, &membership, &bound),
                )
            }
            Rule::DataInj => self.datatype_inj(number, refs, depth)?,
            Rule::DataDisjoint => self.datatype_disjoint(number, refs, depth)?,
            Rule::DataInduction => self.datatype_induction(number, refs, arguments, depth)?,
            Rule::RelationInduction => self.relation_induction(number, refs, depth)?,
            Rule::WellFoundedInduction => {
                self.well_founded_induction(number, refs, arguments, depth)?
            }
            Rule::QuotientLift => self.quotient_lift(number, refs, depth)?,
            Rule::ImplyIntro
            | Rule::NotIntro
            | Rule::AllIntro
            | Rule::SomeElim
            | Rule::OrElim
            | Rule::Suppose
            | Rule::Intro
            | Rule::Witness => {
                return Err(format!("{rule} reads a nested proof, and no block is here"));
            }
        })
    }

    fn block(
        &mut self,
        number: u32,
        rule: Rule,
        refs: &[Ref],
        blocks: &[Proof],
        depth: usize,
    ) -> Result<String, String> {
        let statement = self.statement(number)?.to_owned();
        let expectations = block::expectations(rule, &statement)?;
        if expectations.len() != blocks.len() {
            return Err(format!(
                "{rule} reads {count} nested proof(s), and {here} are here",
                count = expectations.len(),
                here = blocks.len()
            ));
        }
        let mut out = String::new();
        match rule {
            Rule::ImplyIntro | Rule::NotIntro => {
                let nested = &blocks[0];
                let first = opening(nested)?;
                self.mark(&mut out, depth, first.number);
                out.push_str(&lines_at(depth, &blocks::intro(first.number)));
                out.push_str(&self.rest(nested, depth)?);
            }
            Rule::AllIntro => {
                let Expectation::Intro { var, set } = &expectations[0] else {
                    return Err("all_intro opens on `intro`".to_owned());
                };
                let nested = &blocks[0];
                let first = opening(nested)?;
                self.mark(&mut out, depth, first.number);
                let lines = match set {
                    Term::Seq(_) => blocks::intro_var_seq(var, first.number),
                    _ => blocks::intro_var(var, first.number),
                };
                out.push_str(&lines_at(depth, &lines));
                out.push_str(&self.rest(nested, depth)?);
            }
            Rule::SomeElim => {
                let cited = self.name(refs, 0)?;
                let fact = self.fact(refs, 0)?.clone();
                let nested = &blocks[0];
                let first = opening(nested)?;
                let witness = self.witness(first.number, &fact)?;
                self.mark(&mut out, depth, first.number);
                out.push_str(&lines_at(
                    depth,
                    &blocks::obtain(&witness, first.number, &cited),
                ));
                out.push_str(&self.rest(nested, depth)?);
            }
            Rule::OrElim => {
                let cited = self.name(refs, 0)?;
                let left = &blocks[0];
                let right = &blocks[1];
                let left_opening = opening(left)?;
                let right_opening = opening(right)?;
                self.mark(&mut out, depth, left_opening.number);
                out.push_str(&lines_at(
                    depth,
                    &blocks::rcases(&cited, left_opening.number, right_opening.number),
                ));
                out.push_str(&lines_at(depth, &["·".to_owned()]));
                out.push_str(&self.rest(left, depth + 1)?);
                self.mark(&mut out, depth, right_opening.number);
                out.push_str(&lines_at(depth, &["·".to_owned()]));
                out.push_str(&self.rest(right, depth + 1)?);
            }
            _ => return Err(format!("{rule} reads no nested proof")),
        }
        Ok(out)
    }

    /// The one name in the opening statement that the block introduces.
    fn witness(&self, number: u32, cited: &Formula) -> Result<String, String> {
        let opening = self
            .statements
            .get(&number)
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let mut names = free_vars(opening);
        for name in free_vars(cited) {
            names.remove(&name);
        }
        match names.into_iter().next() {
            Some(name) => Ok(name),
            None => Err(format!(
                "`{opening}` must name exactly one fresh variable, and names none"
            )),
        }
    }

    fn name(&self, refs: &[Ref], index: usize) -> Result<String, String> {
        let reference = refs
            .get(index)
            .ok_or_else(|| format!("the rule needs a fact at position {}", index + 1))?;
        Ok(translate::reference(reference))
    }

    fn fact<'b>(&'b self, refs: &[Ref], index: usize) -> Result<&'b Formula, String> {
        let reference = refs
            .get(index)
            .ok_or_else(|| format!("the rule needs a fact at position {}", index + 1))?;
        let number = match reference {
            Ref::Given(number) | Ref::Step(number) => *number,
        };
        self.statements
            .get(&number)
            .map(Box::as_ref)
            .ok_or_else(|| format!("step {number} is not in scope"))
    }

    /// The cited facts of an arithmetic step: the name each is emitted under, its statement, and the
    /// sort the elaboration embedded its comparison at.
    fn cited(&mut self, refs: &[Ref]) -> Result<Vec<arith::Cited>, String> {
        let mut cited = Vec::new();
        for index in 0..refs.len() {
            let formula = self.fact(refs, index)?.clone();
            let name = self.name(refs, index)?;
            let at = self.comparison(self.membership(refs, index)?);
            cited.push(arith::Cited { name, formula, at });
        }
        Ok(cited)
    }

    /// The sort a statement compares at, when a comparison is what it states.
    fn comparison(&mut self, number: u32) -> Option<Sort> {
        let atom = comparison(self.statements.get(&number)?.as_ref())?;
        self.recorded.relation(atom, self.sorts)
    }

    /// The set a well-ordering step concludes over: the `some` its statement is names it.
    fn set_text(&mut self, number: u32) -> Result<String, String> {
        let formula = self
            .statements
            .get(&number)
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let Formula::Some(bind) = formula.as_ref() else {
            return Err(format!(
                "well_ordering states `{formula}`, and not a `some`"
            ));
        };
        let mut ctx = Ctx::new(self.env, self.sorts, &self.recorded, &mut self.collected);
        ctx.qualify(self.named);
        ctx.term(&bind.set, &Sort::Set(Box::new(Sort::Int)))
    }

    /// One side of a constructor equality, as the `inductive` writes it: the sort it constructs, whether
    /// that sort is the sequence family's, the clause, and the fields' text in the order the declaration
    /// writes them.
    fn application(&mut self, number: u32, term: &Term) -> Result<ApplicationText, String> {
        let Some((data, index, fields)) = self.env.datatypes().application(term) else {
            return Err(match term {
                Term::Call(name, _) | Term::Var(name) => format!(
                    "{name} is no declared constructor, so `{term}` is no constructor application"
                ),
                other => format!(
                    "`{other}` is no constructor application, and a declared sort's constructors \
                     are the only terms an equality decides of itself"
                ),
            });
        };
        let sort = data.name.clone();
        let builtin = data.builtin();
        let clause = data.constructors[index].name.clone();
        let declared = data.constructors[index].fields.clone();
        let mut written = Vec::new();
        for argument in &fields {
            let (recorded, at) = self.sorted(number, argument)?;
            let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
            ctx.qualify(self.named);
            written.push(ctx.cited(argument, &at)?);
        }
        if written.len() != declared.len() {
            return Err(format!(
                "{sort}_{clause} carries {} field(s), and this application supplies {}",
                declared.len(),
                written.len()
            ));
        }
        let (_, result_sort) = self.sorted(number, term)?;
        let index = match self.sorts.find(&result_sort) {
            Sort::Indexed(_, _, index) => Some(index),
            _ => None,
        };
        Ok((sort, builtin, clause, written, index, result_sort))
    }

    /// The two sides of a constructor equality: the statement's premise, and the two applications.
    fn pairing(&mut self, number: u32, refs: &[Ref]) -> Result<Pairing, String> {
        let premise = self.fact(refs, 0)?.clone();
        let Formula::Atom(Atom::Eq(left, right)) = &premise else {
            return Err(format!(
                "the premise is an equality of two constructor applications, and this line cites \
                 `{premise}`"
            ));
        };
        let (sort, builtin, before, before_fields, mut before_index, before_sort) =
            self.application(number, left)?;
        let (other, _, after, after_fields, mut after_index, after_sort) =
            self.application(number, right)?;
        if let (Sort::Indexed(left_family, _, _), Sort::Indexed(right_family, _, _)) =
            (self.sorts.find(&before_sort), self.sorts.find(&after_sort))
            && left_family == right_family
        {
            let mut trial = self.sorts.clone();
            if trial.unify(&before_sort, &after_sort).is_ok() {
                if let Sort::Indexed(_, _, terms) = trial.find(&before_sort) {
                    before_index = Some(terms);
                }
                if let Sort::Indexed(_, _, terms) = trial.find(&after_sort) {
                    after_index = Some(terms);
                }
                *self.sorts = trial;
            }
        }
        if sort != other {
            return Err(format!(
                "{before} constructs {sort} and {after} constructs {other}, and two declared sorts \
                 hold no common term"
            ));
        }
        Ok(Pairing {
            sort,
            builtin,
            before,
            before_fields,
            before_index,
            after,
            after_fields,
            after_index,
        })
    }

    /// `c(a…) = c(b…)` yields the fields equal one by one, which is the declaration's own injectivity
    /// law applied to the premise.
    fn datatype_inj(&mut self, number: u32, refs: &[Ref], depth: usize) -> Result<String, String> {
        let premise = self.fact(refs, 0)?.clone();
        if let Formula::Atom(Atom::Eq(left, right)) = &premise
            && matches!((left, right), (Term::Pair(..), Term::Pair(..)))
        {
            let held = self.name(refs, 0)?;
            return Ok(lines_at(depth, &[format!("exact Prod.mk.inj {held}")]));
        }
        let Pairing {
            sort,
            builtin,
            before,
            before_fields,
            after,
            after_fields,
            ..
        } = self.pairing(number, refs)?;
        if before != after {
            return Err(format!(
                "{before} and {after} are two constructors of {sort}, and `data_disjoint` is the \
                 rule that reads two"
            ));
        }
        let law = law_text(self.named, builtin, &sort, &format!("{before}_injective"));
        let held = self.name(refs, 0)?;
        let fixed: Vec<bool> = self
            .env
            .datatype(&sort)
            .and_then(|data| data.constructors.iter().find(|c| c.name == before))
            .map(|constructor| {
                fn mentions(term: &ast::Term, name: &str) -> bool {
                    match term {
                        ast::Term::Var(held) => held == name,
                        ast::Term::Add(a, b) | ast::Term::Sub(a, b) | ast::Term::Mul(a, b) => {
                            mentions(a, name) || mentions(b, name)
                        }
                        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
                            args.iter().any(|arg| mentions(arg, name))
                        }
                        _ => false,
                    }
                }
                constructor
                    .fields
                    .iter()
                    .map(|field| {
                        field.name.as_ref().is_some_and(|name| {
                            constructor
                                .constraints
                                .iter()
                                .any(|constraint| mentions(&constraint.value, name))
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut arguments = Vec::new();
        if fixed.iter().any(|fixed| *fixed) {
            for position in 0..before_fields.len() {
                arguments.push(before_fields[position].clone());
                if !fixed.get(position).copied().unwrap_or(false) {
                    arguments.push(after_fields[position].clone());
                }
            }
        } else {
            arguments = before_fields;
            arguments.extend(after_fields);
        }
        arguments.push(held);
        // The law states the fields `injEq`'s way; the step's conjunction is the surface's.
        Ok(lines_at(
            depth,
            &[format!(
                "simpa only [and_assoc] using {law} {}",
                arguments.join(" ")
            )],
        ))
    }

    /// `c(a…) = d(b…)` is the apartness law, read at either order through the equality's symmetry.
    fn datatype_disjoint(
        &mut self,
        number: u32,
        refs: &[Ref],
        depth: usize,
    ) -> Result<String, String> {
        let Pairing {
            sort,
            builtin,
            before,
            before_fields,
            before_index,
            after,
            after_fields,
            after_index,
        } = self.pairing(number, refs)?;
        if before == after {
            return Err(format!(
                "{before} and {after} are one constructor of {sort}, and `data_inj` is the rule that \
                 reads one"
            ));
        }
        let held = self.name(refs, 0)?;
        if let (Some(left_index), Some(right_index)) = (&before_index, &after_index)
            && (left_index.len() != right_index.len()
                || !left_index
                    .iter()
                    .zip(right_index)
                    .all(|(left, right)| kernel::sort::index_equal(left, right)))
        {
            return Ok(lines_at(depth, &[format!("exact {held}")]));
        }
        let data = self
            .env
            .datatype(&sort)
            .ok_or_else(|| format!("{sort} is no declared sort"))?
            .clone();
        let order = |name: &str| {
            data.constructors
                .iter()
                .position(|constructor| constructor.name == name)
                .expect("the clause is one the declaration writes")
        };
        let indexed = data.indexed();
        let (first, second, first_fields, second_fields, held) = if order(&before) < order(&after) {
            (before, after, before_fields, after_fields, held)
        } else {
            (
                after,
                before,
                after_fields,
                before_fields,
                format!("({held}).symm"),
            )
        };
        let law = law_text(
            self.named,
            builtin,
            &sort,
            &format!("{first}_{second}_apart"),
        );
        let mut arguments = first_fields;
        arguments.extend(second_fields);
        if indexed {
            let components = data.indices.len().max(1);
            for component in 0..components {
                let equal = match (&before_index, &after_index) {
                    (Some(left), Some(right)) => left
                        .get(component)
                        .zip(right.get(component))
                        .is_some_and(|(left, right)| kernel::sort::index_equal(left, right)),
                    _ => false,
                };
                arguments.push(if equal {
                    "rfl".to_owned()
                } else {
                    "(by omega)".to_owned()
                });
            }
        }
        if indexed {
            arguments.push(format!("(heq_of_eq {held})"));
        } else {
            arguments.push(held);
        }
        Ok(lines_at(
            depth,
            &[format!("exact {law} {}", arguments.join(" "))],
        ))
    }

    /// The sort's principle: its recursor, or the prelude's `Ledger.seq_principle` at the sequence.
    fn datatype_induction(
        &mut self,
        number: u32,
        refs: &[Ref],
        arguments: &[Argument],
        depth: usize,
    ) -> Result<String, String> {
        let statement = self.statement(number)?.clone();
        let Formula::All(bind) = &statement else {
            return Err(format!(
                "data_induction concludes `all u in X: P(u)` for a declared sort X, and this line \
                 concludes `{statement}`"
            ));
        };
        let (_, set_sort) = self.sorted(number, &bind.set)?;
        let over_product = matches!(
            self.sorts.find(&set_sort),
            Sort::Set(element) if matches!(self.sorts.find(&element), Sort::Product(..))
        );
        if over_product {
            let Some(argument) = arguments.iter().find(|argument| argument.param == "P") else {
                return Err("data_induction needs the statement its `P` is".to_owned());
            };
            if !matches!(&argument.value, Value::Formula(_)) {
                return Err("data_induction takes a statement for P".to_owned());
            }
            let held = self.name(refs, 0)?;
            return Ok(lines_at(
                depth,
                &[
                    "intro «prod.p» _".to_owned(),
                    "rw [← Prod.eta «prod.p»]".to_owned(),
                    format!("exact {held} «prod.p».1 (Set.mem_univ _) «prod.p».2 (Set.mem_univ _)"),
                ],
            ));
        }
        let Some((data, _)) = self.env.datatypes().instance(&bind.set) else {
            return Err(format!(
                "data_induction concludes over a declared sort, and `{}` names none",
                bind.set
            ));
        };
        let name = data.name.clone();
        let group = self.env.datatypes().mutual_group(&data.name);
        let lifted = !data.value_params.is_empty()
            && group
                .iter()
                .filter_map(|member| self.env.datatypes().all().get(member))
                .any(|other| other.value_params != data.value_params);
        let emitted_data = if lifted {
            super::lifted_data(&data)
        } else {
            data.clone()
        };
        let law = law_text(self.named, data.builtin(), &name, "principle");
        let Some(argument) = arguments.iter().find(|argument| argument.param == "P") else {
            return Err("data_induction needs the statement its `P` is".to_owned());
        };
        let Value::Formula(predicate) = &argument.value else {
            return Err("data_induction takes a statement for P".to_owned());
        };
        let mut named = Vec::new();
        for extra in arguments.iter().filter(|extra| extra.param != "P") {
            let Some(hole) = extra.hole() else {
                return Err(format!(
                    "data_induction takes one statement argument, and this line supplies {}",
                    extra.param
                ));
            };
            named.push(hole.clone());
        }
        let (_, set) = self.sorted(number, &bind.set)?;
        let Sort::Set(element) = self.sorts.find(&set) else {
            return Err(format!("`{}` is {set}, and not a set", bind.set));
        };
        let over_sequences = matches!(self.sorts.find(&element), Sort::Seq(_));
        let fibre = if emitted_data.indexed() {
            let (_, all_terms) = self
                .env
                .datatypes()
                .indexed_instance(&bind.set)
                .ok_or_else(|| {
                    format!(
                        "data_induction over {name} binds a fibre `{name}(…, n)`, and `{}` is no \
                         fibre",
                        bind.set
                    )
                })?;
            let leading = emitted_data.value_params.len();
            let mut value_terms = Vec::new();
            for value_term in &all_terms[..leading.min(all_terms.len())] {
                value_terms.push(self.env.normalize_term(value_term)?);
            }
            let index_terms = all_terms[leading.min(all_terms.len())..].to_vec();
            let mut variables = Vec::new();
            let mut normalized_terms = Vec::new();
            for index_term in index_terms {
                let term = self.env.normalize_term(&index_term)?;
                match kernel::sort::normalize_index(&term) {
                    Term::Var(variable) => variables.push(variable),
                    other => {
                        return Err(format!(
                            "data_induction over {name} concludes at a variable index tuple, and \
                             `{other}` is no variable"
                        ));
                    }
                }
                normalized_terms.push(term);
            }
            Some((variables, normalized_terms, value_terms))
        } else {
            None
        };
        let predicate = match &fibre {
            Some((index_vars, _, value_terms)) => {
                let sort_args = match self.sorts.find(&element) {
                    Sort::Indexed(_, arguments, _) => arguments,
                    _ => emitted_data
                        .params
                        .iter()
                        .cloned()
                        .map(Sort::Opaque)
                        .collect(),
                };
                self.fibre_predicate_text(
                    number,
                    &emitted_data,
                    &sort_args,
                    value_terms,
                    index_vars,
                    &predicate.clone(),
                    &named,
                )?
            }
            None => self.predicate_text(
                number,
                "P",
                &[Some((*element).clone())],
                &predicate.clone(),
                &named,
            )?,
        };
        let memberships: Vec<Vec<bool>> = data
            .constructors
            .iter()
            .map(|constructor| {
                constructor
                    .fields
                    .iter()
                    .map(|field| !matches!(ast::sort::constant(&field.sort), ast::Term::Seq(_)))
                    .collect()
            })
            .collect();
        let mut givens = Vec::new();
        for index in 0..refs.len() {
            let held = self.name(refs, index)?;
            let Some(fields) = memberships.get(index) else {
                return Err(format!("{name} declares no constructor {index}"));
            };
            if emitted_data.indexed() {
                let constructor = &data.constructors[index];
                let index_vars = super::constructor_index_vars(
                    &emitted_data,
                    constructor,
                    self.env.datatypes().all(),
                );
                let lifted_count = if lifted { data.value_params.len() } else { 0 };
                if index_vars.is_empty() && fields.is_empty() {
                    givens.push(held);
                    continue;
                }
                let mut binders = Vec::new();
                let mut applied = vec![held];
                for (position, _) in index_vars.iter().enumerate() {
                    let name = format!("i{position}");
                    binders.push(format!("{{{name}}}"));
                    if position >= lifted_count {
                        applied.push(name);
                        applied.push("(by simp)".to_owned());
                    }
                }
                let names: Vec<String> = (0..fields.len())
                    .map(|position| format!("x{position}"))
                    .collect();
                for (name, member) in names.iter().zip(fields) {
                    binders.push(name.clone());
                    applied.push(name.clone());
                    if *member {
                        applied.push("(by simp)".to_owned());
                    }
                }
                givens.push(format!(
                    "(fun {} => {})",
                    binders.join(" "),
                    applied.join(" ")
                ));
                continue;
            }
            if fields.is_empty() {
                givens.push(held);
                continue;
            }
            let names: Vec<String> = (0..fields.len())
                .map(|position| format!("x{position}"))
                .collect();
            let mut applied = vec![held];
            for (name, member) in names.iter().zip(fields) {
                applied.push(name.clone());
                if *member {
                    applied.push("(by simp)".to_owned());
                }
            }
            givens.push(format!(
                "(fun {} => {})",
                names.join(" "),
                applied.join(" ")
            ));
        }
        // A sequence field and a sequence conclusion write no membership; the binder is the emitter's.
        let mut binder = "xs".to_owned();
        while predicate.contains(&binder) || givens.iter().any(|given| given.contains(&binder)) {
            binder.push('0');
        }
        let armed = if over_sequences {
            binder.clone()
        } else {
            format!("{binder} _")
        };
        let applied = match &fibre {
            Some((_, index_terms, _)) => {
                let mut pieces = Vec::new();
                for (component, index_term) in index_terms.iter().enumerate() {
                    let index_sort = emitted_data
                        .indices
                        .get(component)
                        .map(|index| translate::sort_name(&index.sort))
                        .transpose()?
                        .unwrap_or(Sort::Int);
                    let (recorded, _) = self.positioned(number, &index_sort, index_term)?;
                    pieces.push(self.render(&recorded, index_term, &index_sort)?);
                }
                pieces.push(binder.clone());
                pieces.join(" ")
            }
            None => binder.clone(),
        };
        Ok(lines_at(
            depth,
            &[format!(
                "exact fun {armed} => {law} (P := {predicate}) {} {applied}",
                givens.join(" "),
            )],
        ))
    }

    /// The fibre motive of an indexed family: `fun (m : ℤ) (v : Vec A m) => body` with the
    /// conclusion's index variables read as the motive's own, one binder per index component.
    #[allow(clippy::too_many_arguments)]
    fn fibre_predicate_text(
        &mut self,
        number: u32,
        data: &ast::Data,
        sort_args: &[Sort],
        value_terms: &[Term],
        index_vars: &[Name],
        body: &Formula,
        named: &[Name],
    ) -> Result<String, String> {
        let scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let index_leanes: Vec<String> = if data.indices.len() == 1 {
            vec!["«fibre.index»".to_owned()]
        } else {
            (0..data.indices.len())
                .map(|component| format!("«fibre.index{component}»"))
                .collect()
        };
        let mut body = body.clone();
        for (variable, lean) in index_vars.iter().zip(&index_leanes) {
            body = kernel::subst::substitute(
                &body,
                variable,
                &Term::Var(lean.clone()),
                &mut Fresh::default(),
            );
        }
        let index_sorts: Vec<Sort> = data
            .indices
            .iter()
            .map(|index| translate::sort_name(&index.sort))
            .collect::<Result<_, _>>()?;
        let mut inner = scope.clone();
        for (lean, sort) in index_leanes.iter().zip(&index_sorts) {
            inner.bind(lean.clone(), sort.clone());
        }
        let holes = predicate_holes(
            "P",
            1,
            &body,
            &inner.names(),
            &|nom| self.env.declares(nom) || self.env.parameter(nom).is_some(),
            named,
        )?
        .ok_or_else(|| "the argument for P must have one free variable".to_owned())?;
        let hole = holes.holes[0].clone();
        let mut element_terms = value_terms.to_vec();
        element_terms.extend(index_leanes.iter().map(|lean| Term::Var(lean.clone())));
        let element = Sort::Indexed(data.name.clone(), sort_args.to_vec(), element_terms);
        inner.bind(hole.clone(), element.clone());
        let normalized = self.env.normalize(&body)?;
        let mut recorded = Recorded::default();
        translate::elaborate(self.env, self.sorts, &mut recorded, &normalized, &inner)?;
        let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
        ctx.qualify(self.named);
        let mut index_binders = String::new();
        for (lean, sort) in index_leanes.iter().zip(&index_sorts) {
            let index_type = ctx.sort(sort)?;
            index_binders.push_str(&format!("({lean} : {index_type}) "));
        }
        let hole_sort = ctx.sort(&element)?;
        let text = ctx.formula(&normalized)?;
        Ok(format!(
            "fun {index_binders}({hole} : {hole_sort}) => {text}"
        ))
    }

    /// The inductive's own recursor at the motive the conclusion states, one case per clause.
    fn relation_induction(
        &mut self,
        number: u32,
        refs: &[Ref],
        depth: usize,
    ) -> Result<String, String> {
        let statement = self.statement(number)?.clone();
        if matches!(statement, Formula::And(..)) {
            return self.relation_induction_block(number, refs, depth, &statement);
        }
        let mut held = &statement;
        let mut columns: Vec<(Name, Sort)> = Vec::new();
        let mut scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        while let Formula::All(bind) = held {
            let sort = kernel::env::sort_of(
                &bind.set,
                &scope,
                self.env,
                self.sorts,
                &mut Recorded::default(),
            )?;
            let sort = self.sorts.settle(&sort);
            let element = self.sorts.as_set(&sort)?;
            columns.push((bind.var.clone(), element.clone()));
            scope.bind(bind.var.clone(), element);
            held = &bind.body;
        }
        let Formula::Imply(premise, motive) = held else {
            return Err(format!(
                "relation_induction concludes `<relation>(…) => P`, and this line concludes \
                 `{statement}`"
            ));
        };
        let Formula::Atom(Atom::Call(name, _)) = premise.as_ref() else {
            return Err(format!(
                "relation_induction eliminates a relation, and `{premise}` is no application of one"
            ));
        };
        let name = name.clone();
        let (_predicates, _) = self
            .env
            .relation(&name)
            .map(|shape| (shape.predicates.to_vec(), shape.columns.to_vec()))
            .ok_or_else(|| format!("{name} is no declared relation"))?;
        let clauses = self
            .env
            .relation_clauses(&name)
            .ok_or_else(|| format!("{name} declares no clause"))?;
        if refs.len() != clauses {
            return Err(format!(
                "{name} declares {clauses} clause(s), so relation_induction cites one given each, \
                 and this line cites {}",
                refs.len()
            ));
        }
        let motive = {
            let mut recorded = Recorded::default();
            translate::elaborate(self.env, self.sorts, &mut recorded, motive, &scope)?;
            let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
            ctx.qualify(self.named);
            ctx.formula(motive)?
        };
        let names: Vec<String> = columns.iter().map(|(var, _)| var.clone()).collect();
        let mut cases = Vec::new();
        for index in 0..clauses {
            let variables = self
                .env
                .relations()
                .variables(&name, index)
                .ok_or_else(|| format!("{name} declares no clause {index}"))?
                .to_vec();
            let premises = self
                .env
                .relations()
                .premises(&name, index)
                .ok_or_else(|| format!("{name} declares no clause {index}"))?;
            let recursive = self
                .env
                .relations()
                .recursive(&name, index)
                .ok_or_else(|| format!("{name} declares no clause {index}"))?
                .to_vec();
            let mut binds = Vec::new();
            for (var, _) in &variables {
                binds.push(var.clone());
            }
            for position in 0..premises {
                binds.push(format!("h{position}"));
            }
            let mut hypotheses = 0;
            for recursive in &recursive {
                if *recursive {
                    binds.push(format!("ih{hypotheses}"));
                    hypotheses += 1;
                }
            }
            let mut arguments: Vec<String> = Vec::new();
            for (var, sort) in &variables {
                // A membership is the next argument, and a sequence column binds no membership.
                arguments.push(var.clone());
                if !translate::typed_binder(&translate::sort_name(sort)?) {
                    arguments.push("(by simp)".to_owned());
                }
            }
            let mut hypotheses = 0;
            for (position, recursive) in recursive.iter().enumerate() {
                if *recursive {
                    arguments.push(format!("ih{hypotheses}"));
                    hypotheses += 1;
                } else {
                    arguments.push(format!("h{position}"));
                }
            }
            let given = self.name(refs, index)?;
            let applied = if arguments.is_empty() {
                String::new()
            } else {
                format!(" {}", arguments.join(" "))
            };
            // A clause that binds nothing is the given itself.
            cases.push(if binds.is_empty() && arguments.is_empty() {
                given
            } else {
                format!("fun {} => {given}{applied}", binds.join(" "))
            });
        }
        let rec = format!("{}.{name}.rec", super::datatype_block(self.named, &name));
        let binders: Vec<String> = columns
            .iter()
            .flat_map(|(var, sort)| {
                if translate::typed_binder(sort) {
                    vec![var.clone()]
                } else {
                    vec![var.clone(), "_".to_owned()]
                }
            })
            .collect();
        let mut line = format!(
            "exact fun {} h => {rec} (motive := fun {} _ => {motive})",
            binders.join(" "),
            names.join(" ")
        );
        for case in &cases {
            line.push_str(&format!(" ({case})"));
        }
        line.push_str(" h");
        Ok(lines_at(depth, &[line]))
    }

    /// A mutual block's elimination: one recursor application per relation, paired as the conjunction
    /// the statement states.
    fn relation_induction_block(
        &mut self,
        number: u32,
        refs: &[Ref],
        depth: usize,
        statement: &Formula,
    ) -> Result<String, String> {
        struct Part {
            relation: Name,
            columns: Vec<(Name, Sort)>,
            motive: String,
        }
        fn leaves<'a>(formula: &'a Formula, out: &mut Vec<&'a Formula>) {
            match formula {
                Formula::And(left, right) => {
                    leaves(left, out);
                    leaves(right, out);
                }
                other => out.push(other),
            }
        }
        fn assemble(formula: &Formula, proofs: &mut impl Iterator<Item = String>) -> String {
            match formula {
                Formula::And(left, right) => format!(
                    "(And.intro {} {})",
                    assemble(left, proofs),
                    assemble(right, proofs)
                ),
                _ => proofs.next().expect("every conjunct has a proof"),
            }
        }
        let mut written = Vec::new();
        leaves(statement, &mut written);
        let mut parts: Vec<Part> = Vec::with_capacity(written.len());
        let mut block: Vec<Name> = Vec::new();
        for leaf in &written {
            let mut scope = self
                .scopes
                .get(&number)
                .cloned()
                .ok_or_else(|| format!("step {number} is not in scope"))?;
            let mut columns = Vec::new();
            let mut held = *leaf;
            while let Formula::All(bind) = held {
                let sort = kernel::env::sort_of(
                    &bind.set,
                    &scope,
                    self.env,
                    self.sorts,
                    &mut Recorded::default(),
                )?;
                let sort = self.sorts.settle(&sort);
                let element = self.sorts.as_set(&sort)?;
                columns.push((bind.var.clone(), element.clone()));
                scope.bind(bind.var.clone(), element);
                held = &bind.body;
            }
            let Formula::Imply(premise, motive) = held else {
                return Err(format!(
                    "relation_induction concludes `<relation>(…) => P`, and this line concludes \
                     `{statement}`"
                ));
            };
            let Formula::Atom(Atom::Call(name, _)) = premise.as_ref() else {
                return Err(format!(
                    "relation_induction eliminates a relation, and `{premise}` is no application \
                     of one"
                ));
            };
            let found = self
                .env
                .relations()
                .block(name)
                .ok_or_else(|| format!("{name} is no declared relation"))?
                .to_vec();
            if block.is_empty() {
                block = found;
            } else if block != found {
                return Err(format!(
                    "relation_induction joins {name} with another block, and one call eliminates \
                     one mutual block"
                ));
            }
            let motive = {
                let mut recorded = Recorded::default();
                translate::elaborate(self.env, self.sorts, &mut recorded, motive, &scope)?;
                let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
                ctx.qualify(self.named);
                ctx.formula(motive)?
            };
            parts.push(Part {
                relation: name.clone(),
                columns,
                motive,
            });
        }
        if parts.len() != block.len() {
            return Err(format!(
                "relation_induction on a mutual block concludes one implication per relation, and \
                 this line concludes {} for {} relation(s)",
                parts.len(),
                block.len()
            ));
        }
        let mut by_name: BTreeMap<Name, &Part> = BTreeMap::new();
        for part in &parts {
            if by_name.insert(part.relation.clone(), part).is_some() {
                return Err(format!(
                    "relation_induction writes the elimination for {} twice",
                    part.relation
                ));
            }
        }
        for relation in &block {
            if !by_name.contains_key(relation) {
                return Err(format!(
                    "relation_induction on a mutual block states an elimination for every relation, \
                     and {relation} has none"
                ));
            }
        }
        let total: usize = block
            .iter()
            .map(|name| self.env.relation_clauses(name).unwrap_or(0))
            .sum();
        if refs.len() != total {
            let names = block.join(", ");
            return Err(format!(
                "{names} declare {total} clause(s), so relation_induction cites one given each, \
                 and this line cites {}",
                refs.len()
            ));
        }
        let signatures: Vec<Vec<(Name, usize)>> = block
            .iter()
            .map(|name| {
                self.env
                    .relation(name)
                    .map(|shape| shape.predicates.to_vec())
                    .unwrap_or_default()
            })
            .collect();
        let indexed_predicates = signatures.windows(2).any(|pair| pair[0] != pair[1]);
        let motives: Vec<String> = block
            .iter()
            .enumerate()
            .map(|(at, relation)| {
                let part = by_name
                    .get(relation)
                    .expect("every block relation has a conjunct");
                let mut names: Vec<String> = Vec::new();
                if indexed_predicates {
                    names.extend(std::iter::repeat_n("_".to_owned(), signatures[at].len()));
                }
                names.extend(part.columns.iter().map(|(var, _)| var.clone()));
                format!(
                    "(motive_{} := fun {} _ => {})",
                    at + 1,
                    names.join(" "),
                    part.motive
                )
            })
            .collect();
        let mut cases = Vec::new();
        let mut offset = 0;
        for relation in &block {
            let clauses = self.env.relation_clauses(relation).unwrap_or(0);
            for index in 0..clauses {
                let variables = self
                    .env
                    .relations()
                    .variables(relation, index)
                    .ok_or_else(|| format!("{relation} declares no clause {index}"))?
                    .to_vec();
                let premises = self
                    .env
                    .relations()
                    .premises(relation, index)
                    .ok_or_else(|| format!("{relation} declares no clause {index}"))?;
                let recursive = self
                    .env
                    .relations()
                    .recursive(relation, index)
                    .ok_or_else(|| format!("{relation} declares no clause {index}"))?
                    .to_vec();
                let mut binds = Vec::new();
                if indexed_predicates {
                    let predicates = self
                        .env
                        .relation(relation)
                        .map(|shape| shape.predicates.len())
                        .unwrap_or(0);
                    for _ in 0..predicates {
                        binds.push("{_}".to_owned());
                    }
                }
                for (var, _) in &variables {
                    binds.push(var.clone());
                }
                for position in 0..premises {
                    binds.push(format!("h{position}"));
                }
                let mut hypotheses = 0;
                for recursive in &recursive {
                    if *recursive {
                        binds.push(format!("ih{hypotheses}"));
                        hypotheses += 1;
                    }
                }
                let mut arguments: Vec<String> = Vec::new();
                for (var, sort) in &variables {
                    arguments.push(var.clone());
                    if !translate::typed_binder(&translate::sort_name(sort)?) {
                        arguments.push("(by simp)".to_owned());
                    }
                }
                let mut hypotheses = 0;
                for (position, recursive) in recursive.iter().enumerate() {
                    if *recursive {
                        arguments.push(format!("ih{hypotheses}"));
                        hypotheses += 1;
                    } else {
                        arguments.push(format!("h{position}"));
                    }
                }
                let given = self.name(&refs[offset + index..], 0)?;
                let applied = if arguments.is_empty() {
                    String::new()
                } else {
                    format!(" {}", arguments.join(" "))
                };
                cases.push(if binds.is_empty() && arguments.is_empty() {
                    given
                } else {
                    format!("fun {} => {given}{applied}", binds.join(" "))
                });
            }
            offset += clauses;
        }
        let cases_text: Vec<String> = cases.iter().map(|case| format!("({case})")).collect();
        let mut proofs = Vec::with_capacity(parts.len());
        for part in &parts {
            let binders: Vec<String> = part
                .columns
                .iter()
                .flat_map(|(var, sort)| {
                    if translate::typed_binder(sort) {
                        vec![var.clone()]
                    } else {
                        vec![var.clone(), "_".to_owned()]
                    }
                })
                .collect();
            let recursor = format!(
                "{}.{}.rec",
                super::datatype_block(self.named, &part.relation),
                part.relation
            );
            let mut line = format!("fun {} h => {recursor}", binders.join(" "));
            for motive in &motives {
                line.push_str(&format!(" {motive}"));
            }
            for case in &cases_text {
                line.push_str(&format!(" {case}"));
            }
            line.push_str(" h");
            proofs.push(format!("({line})"));
        }
        let mut iterator = proofs.into_iter();
        let proof = assemble(statement, &mut iterator);
        Ok(lines_at(depth, &[format!("exact {proof}")]))
    }

    /// `well_founded_induction`: the minimal-element lemma paired with the bridge to Lean's
    /// `WellFounded`, then `WellFounded.induction` at the statement's own binder, so the kernel
    /// generates the induction rather than the checker asserting it.
    fn well_founded_induction(
        &mut self,
        number: u32,
        refs: &[Ref],
        arguments: &[Argument],
        depth: usize,
    ) -> Result<String, String> {
        let statement = self.statement(number)?.clone();
        let Formula::All(bind) = &statement else {
            return Err(format!(
                "well_founded_induction concludes `all x in S: P(x)` over the relation's carrier, \
                 and this line concludes `{statement}`"
            ));
        };
        let relation = named_argument(arguments, "R")?;
        let well_founded = named_argument(arguments, "W")?;
        if refs.len() != 1 {
            return Err(format!(
                "well_founded_induction reads the one induction step, and this line cites {}",
                refs.len()
            ));
        }
        let step = self.name(refs, 0)?;
        let (_, set) = self.sorted(number, &bind.set)?;
        let Sort::Set(element) = self.sorts.find(&set) else {
            return Err(format!("`{}` is {set}, and not a set", bind.set));
        };
        let element = (*element).clone();
        let variable = bind.var.clone();
        let motive = Formula::Imply(
            Formula::Atom(Atom::In(Term::Var(variable.clone()), bind.set.clone())).boxed(),
            bind.body.clone(),
        );
        let mut scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        scope.bind(variable.clone(), element.clone());
        let motive = self.env.normalize(&motive)?;
        let mut recorded = Recorded::default();
        translate::elaborate(self.env, self.sorts, &mut recorded, &motive, &scope)?;
        let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
        ctx.qualify(self.named);
        let sort_text = ctx.sort(&element)?;
        let motive = ctx.formula(&motive)?;
        let spelled = self
            .named
            .get(&well_founded)
            .cloned()
            .unwrap_or(well_founded);
        let relation = relation_constant(self.named, &relation);
        let bridge = minimal_bridge(self.env);
        let (outer, below, witness) = self.fresh_names(refs, &statement)?;
        let line = format!(
            "exact fun {outer} h{outer} => WellFounded.induction (C := fun ({variable} : {sort_text}) \
             => {motive}) ({bridge} (R := {relation}) {spelled}) {outer} (fun {below} ih h{below} => \
             {step} {below} h{below} (fun {witness} h{witness} hr => ih {witness} hr h{witness})) \
             h{outer}"
        );
        Ok(lines_at(depth, &[line]))
    }

    /// Three names no formula in scope leaves free, for the goals the induction opens: neither a name
    /// the statement or a premise leaves free nor the hypothesis named beside it shadows a variable
    /// the emission reads.
    fn fresh_names(
        &self,
        refs: &[Ref],
        statement: &Formula,
    ) -> Result<(String, String, String), String> {
        let mut taken = free_vars(statement);
        for index in 0..refs.len() {
            taken.extend(free_vars(self.fact(refs, index)?));
        }
        let fresh = |base: &str| {
            let mut name = base.to_owned();
            while taken.contains(&name) || taken.contains(&format!("h{name}")) {
                name.push('0');
            }
            name
        };
        Ok((fresh("a"), fresh("z"), fresh("y")))
    }

    /// A step's term with the sort that step's own elaboration recorded for it.
    fn sorted(&mut self, number: u32, term: &Term) -> Result<(Recorded, Sort), String> {
        if let Some(sort) = self.recorded.term(term, self.sorts) {
            return Ok((self.recorded.clone(), sort));
        }
        let scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let mut recorded = Recorded::default();
        let sort = kernel::env::sort_of(term, &scope, self.env, self.sorts, &mut recorded)?;
        Ok((recorded, sort))
    }

    /// `quotient_lift`: the description at a representative computes as the term family there, and
    /// Lean's `Quot.lift` is the function the description is shown to name.
    fn quotient_lift(&mut self, number: u32, refs: &[Ref], depth: usize) -> Result<String, String> {
        let statement = self.statement(number)?.clone();
        let refused = || {
            format!(
                "quotient_lift concludes `all a in X: the(y, some x in X: q(a) = q(x) && y = F(x)) = F(a)`, and step {number} states `{statement}`"
            )
        };
        let Formula::Atom(Atom::Eq(lhs, rhs)) = &statement else {
            return Err(refused());
        };
        let Term::The(described, _) = lhs else {
            return Err(refused());
        };
        let y = described.var.clone();
        let Formula::Some(inner) = described.body.as_ref() else {
            return Err(refused());
        };
        let x = inner.var.clone();
        let Formula::And(first, second) = inner.body.as_ref() else {
            return Err(refused());
        };
        let class_part = |part: &Formula| -> Option<(String, String, bool)> {
            let Formula::Atom(Atom::Eq(left, right)) = part else {
                return None;
            };
            let head = |side: &Term| match side {
                Term::Call(name, args)
                    if args.len() == 1 && self.env.quotient_of_map(name).is_some() =>
                {
                    match &args[0] {
                        Term::Var(var) => Some((name.clone(), var.clone())),
                        _ => None,
                    }
                }
                _ => None,
            };
            let (q1, u1) = head(left)?;
            let (q2, u2) = head(right)?;
            if q1 != q2 {
                return None;
            }
            if u2 == x && u1 != x {
                Some((q1, u1, true))
            } else if u1 == x && u2 != x {
                Some((q1, u2, false))
            } else {
                None
            }
        };
        let (map, a, forward, other) = if let Some((map, a, forward)) = class_part(first) {
            (map, a, forward, second.as_ref().clone())
        } else if let Some((map, a, forward)) = class_part(second) {
            (map, a, forward, first.as_ref().clone())
        } else {
            return Err(refused());
        };
        let info = self
            .env
            .quotient_of_map(&map)
            .cloned()
            .ok_or_else(|| format!("{map} is no quotient class map"))?;
        let Formula::Atom(Atom::Eq(left, right)) = other else {
            return Err(refused());
        };
        let template = if left == Term::Var(y.clone()) {
            right
        } else if right == Term::Var(y.clone()) {
            left
        } else {
            return Err(refused());
        };
        let (_recorded_rhs, out_sort) = self.sorted(number, rhs)?;
        let out_sort = self.sorts.find(&out_sort);
        let base_sort = self
            .scopes
            .get(&number)
            .and_then(|scope| scope.sort(&a))
            .cloned()
            .unwrap_or_else(|| self.env.sort_of_name(&info.base));
        let mut template_scope = self
            .scopes
            .get(&number)
            .cloned()
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        template_scope.bind(x.clone(), base_sort.clone());
        let mut recorded = Recorded::default();
        kernel::env::sort_of(
            &template,
            &template_scope,
            self.env,
            self.sorts,
            &mut recorded,
        )?;
        let map_lean = self.named.get(&map).cloned().unwrap_or_else(|| map.clone());
        let q_a_text = format!("{map_lean} {a}");
        let q_x_text = format!("{map_lean} {x}");
        let q_b_text = format!("{map_lean} b");
        let class_sort = if info.params.is_empty() && info.value_params.is_empty() {
            Sort::Opaque(info.name.clone())
        } else {
            let mut bound = BTreeMap::new();
            let _ = kernel::function::match_formal(
                &self.env.sort_of_name(&info.base),
                &base_sort,
                &info.params,
                &mut bound,
                self.sorts,
            );
            let arguments = info
                .params
                .iter()
                .map(|parameter| {
                    bound
                        .get(parameter)
                        .cloned()
                        .unwrap_or_else(|| Sort::Opaque(parameter.clone()))
                })
                .collect();
            if info.value_params.is_empty() {
                Sort::Applied(info.name.clone(), arguments)
            } else {
                let terms = match &base_sort {
                    Sort::Indexed(_, _, terms) if terms.len() == info.value_params.len() => {
                        terms.clone()
                    }
                    _ => info
                        .value_params
                        .iter()
                        .map(|parameter| Term::Var(parameter.name.clone()))
                        .collect(),
                };
                Sort::Indexed(info.name.clone(), arguments, terms)
            }
        };
        let (base_type, class_type, out_type, fx_text) = {
            let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
            ctx.qualify(self.named);
            let base_type = ctx.sort(&base_sort)?;
            let class_type = ctx.sort(&class_sort)?;
            let out_type = ctx.sort(&out_sort)?;
            let fx = ctx.term(&template, &out_sort)?;
            (base_type, class_type, out_type, fx)
        };
        let held = self.name(refs, 0)?;
        let hq = if forward {
            "hq".to_owned()
        } else {
            "hq.symm".to_owned()
        };
        let seq_base = translate::typed_binder(&base_sort);
        let atom = |text: &str| {
            if text.contains(' ') {
                format!("({text})")
            } else {
                text.to_owned()
            }
        };
        let base_atom = atom(&base_type);
        let class_atom = atom(&class_type);
        let out_atom = atom(&out_type);
        let set_base = format!("Set {base_atom}");
        let set_out = format!("Set {out_atom}");
        let lines = vec![
            format!("let f : {base_atom} → {out_atom} := fun {x} : {base_atom} => {fx_text}"),
            format!(
                "have hresp : ∀ b, b ∈ (Set.univ : {set_base}) → {q_a_text} = {q_b_text} → f {a} = f b := by"
            ),
            "  intro b hb hq".to_owned(),
            if seq_base {
                format!("  exact {held} {a} b (Quotient.exact {hq})")
            } else {
                format!("  exact {held} {a} (by simp) b hb (Quotient.exact {hq})")
            },
            if seq_base {
                format!(
                    "let g : {class_atom} → {out_atom} := Quot.lift f (fun x y hxy => {held} x y hxy)"
                )
            } else {
                format!(
                    "let g : {class_atom} → {out_atom} := Quot.lift f (fun x y hxy => {held} x (by simp) y (by simp) hxy)"
                )
            },
            format!("have hthe : ∃ y : {out_atom}, y ∈ (Set.univ : {set_out}) ∧"),
            format!(
                "  ((∃ x : {base_atom}, x ∈ (Set.univ : {set_base}) ∧ ({q_a_text} = {q_x_text} ∧ y = f {x})) ∧"
            ),
            format!("   (∀ y2 : {out_atom}, y2 ∈ (Set.univ : {set_out}) →"),
            format!(
                "     ((∃ x : {base_atom}, x ∈ (Set.univ : {set_base}) ∧ ({q_a_text} = {q_x_text} ∧ y2 = f {x})) → y2 = y))) := by"
            ),
            format!("  refine ⟨g ({q_a_text}), by simp, ?_⟩"),
            format!("  refine ⟨⟨{a}, by simp, rfl, rfl⟩, ?_⟩"),
            "  intro y2 hy2 hsome".to_owned(),
            "  rcases hsome with ⟨x, hx, hq, heq⟩".to_owned(),
            "  rw [heq]".to_owned(),
            format!("  exact (hresp x hx {hq}).symm"),
            "rw [dif_pos hthe]".to_owned(),
            format!(
                "exact ((Classical.choose_spec hthe).2.2 (f {a}) (by simp) ⟨{a}, by simp, rfl, rfl⟩).symm"
            ),
        ];
        Ok(lines_at(depth, &lines))
    }

    fn statement(&self, number: u32) -> Result<&Formula, String> {
        self.statements
            .get(&number)
            .map(Box::as_ref)
            .ok_or_else(|| format!("step {number} is not in scope"))
    }

    /// The number of the fact at a citation position, so its membership can be read as a term.
    fn membership(&self, refs: &[Ref], index: usize) -> Result<u32, String> {
        let reference = refs
            .get(index)
            .ok_or_else(|| format!("the rule needs a fact at position {}", index + 1))?;
        Ok(match reference {
            Ref::Given(number) | Ref::Step(number) => *number,
        })
    }

    /// The element term of a cited membership, read at the sort that step's own elaboration gave it.
    fn membership_term(&mut self, number: u32) -> Result<String, String> {
        let statement = self
            .statements
            .get(&number)
            .map(Box::as_ref)
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        let Formula::Atom(Atom::In(element, _)) = statement else {
            return Err(format!("`{statement}` is not a membership"));
        };
        let sort = self
            .recorded
            .term(element, self.sorts)
            .ok_or_else(|| format!("step {number} recorded no sort for `{element}`"))?;
        let recorded = self.recorded.clone();
        let mut ctx = Ctx::new(self.env, self.sorts, &recorded, &mut self.collected);
        ctx.qualify(self.named);
        ctx.cited(element, &sort)
    }

    fn play(
        &mut self,
        proof: &Proof,
        frame: &mut kernel::block::Frame,
        next: &mut u32,
    ) -> Result<(), String> {
        self.env.open_scope();
        let played = self.play_scoped(proof, frame, next);
        self.env.close_scope();
        played
    }

    fn play_scoped(
        &mut self,
        proof: &Proof,
        frame: &mut kernel::block::Frame,
        next: &mut u32,
    ) -> Result<(), String> {
        for local in &proof.locals {
            kernel::check::define(
                self.env,
                local,
                frame.outer(),
                self.sorts,
                &mut kernel::env::Quiet,
            )?;
        }
        for step in &proof.steps {
            if step.number != *next {
                return Err(format!(
                    "step {} comes where step {next} belongs",
                    step.number
                ));
            }
            *next += 1;
            self.premises.insert(step.number, frame.assumed().to_vec());
            self.held.insert(
                step.number,
                frame
                    .numbers()
                    .into_iter()
                    .map(|number| format!("h{number}"))
                    .collect(),
            );
            // The statement text is the written form: no clause guard is decided here.
            self.env.unpresume();
            let normalized = self.prepare_step(step.number, &step.statement, frame.outer())?;
            frame.see(step.number, normalized.clone(), step.statement.clone());
            frame.hold(normalized.clone());
            if let ast::Justification::Block {
                rule, refs, blocks, ..
            } = &step.justification
            {
                let nesting = Nesting {
                    rule,
                    refs,
                    blocks,
                    statement: &normalized,
                    frame,
                };
                self.block_play(&nesting, next)?;
            }
        }
        Ok(())
    }

    fn block_play(&mut self, nesting: &Nesting, next: &mut u32) -> Result<(), String> {
        let expectations = block::expectations(*nesting.rule, nesting.statement)?;
        let conclusion = block::conclusion(*nesting.rule, nesting.statement)?;
        if expectations.len() != nesting.blocks.len() {
            return Err(format!(
                "{} reads {count} nested proof(s), and {here} are here",
                nesting.rule,
                count = expectations.len(),
                here = nesting.blocks.len()
            ));
        }
        let cited = match (nesting.rule.cites(), nesting.refs) {
            (false, []) => None,
            (true, [one]) => Some(nesting.frame.fact(one)?.clone()),
            _ => {
                return Err(format!(
                    "{} reads {count} fact(s), and this line names {here}",
                    nesting.rule,
                    count = usize::from(nesting.rule.cites()),
                    here = nesting.refs.len()
                ));
            }
        };
        for (nested, expectation) in nesting.blocks.iter().zip(&expectations) {
            let Some(first) = nested.steps.first() else {
                return Err("the nested proof has no steps".to_owned());
            };
            let opened = block::open(
                expectation,
                cited.as_ref(),
                &conclusion,
                &first.statement,
                nesting.frame.outer(),
                self.env,
                self.sorts,
            )?;
            let mut child = nesting.frame.fork(opened.scope);
            child.supposes(opened.assumption.clone());
            self.play(nested, &mut child, next)?;
        }
        Ok(())
    }
}

/// The name one named argument writes: `R = Desc` supplies the name `Desc` itself, which is no term
/// of the language, so the emitter reads the declaration the name resolves to.
fn named_argument(arguments: &[Argument], param: &str) -> Result<Name, String> {
    let mut found: Option<Name> = None;
    for argument in arguments.iter().filter(|argument| argument.param == param) {
        let Value::Formula(Formula::Atom(Atom::Call(name, args))) = &argument.value else {
            return Err(format!(
                "well_founded_induction reads the name `{param}` writes, and `{}` is no name",
                argument.value
            ));
        };
        if !args.is_empty() {
            return Err(format!(
                "well_founded_induction reads the name `{param}` writes, and `{}` is an application",
                argument.value
            ));
        }
        if found.is_some() {
            return Err(format!(
                "well_founded_induction supplies `{param}` twice, and one parameter is one argument"
            ));
        }
        found = Some(name.clone());
    }
    found.ok_or_else(|| {
        format!(
            "well_founded_induction reads the relation and its well-foundedness from `R` and `W`, \
             and this line supplies no `{param}`"
        )
    })
}

fn opening(proof: &Proof) -> Result<&Step, String> {
    proof
        .steps
        .first()
        .ok_or_else(|| "the nested proof has no steps".to_owned())
}

/// A value parameter's argument as a term: the one reading `Env` settles for a value, refused when
/// the argument's name makes it a statement.
fn value_term(env: &Env, value: &Value) -> Result<Term, String> {
    env.value_as_term(value)
        .ok_or_else(|| format!("a value parameter takes a term, and `{value}` is a statement"))
}

fn membership_name(refs: &[Ref], index: usize) -> String {
    refs.get(index)
        .map(translate::reference)
        .unwrap_or_else(|| "h0".to_owned())
}

/// The four directions of `duality`, each the constructive equivalence except the classical
/// `!(all)` to `some !`.
fn duality(fact: &Formula, held: &str) -> Result<Vec<String>, String> {
    Ok(match fact {
        Formula::Not(inner) => match inner.as_ref() {
            Formula::All(_) => vec![
                format!("rcases Classical.not_forall.mp {held} with ⟨x, hx⟩"),
                "exact ⟨x, Classical.not_imp.mp hx⟩".to_owned(),
            ],
            Formula::Some(_) => vec![
                "intro x hx hf".to_owned(),
                format!("exact (not_exists.mp {held}) x ⟨hx, hf⟩"),
            ],
            _ => return Err(format!("duality needs a quantified fact, not `{fact}`")),
        },
        Formula::All(_) => vec![
            "intro hsome".to_owned(),
            "rcases hsome with ⟨x, hx, hnf⟩".to_owned(),
            format!("exact hnf ({held} x hx)"),
        ],
        Formula::Some(_) => vec![
            "intro hall".to_owned(),
            format!("rcases {held} with ⟨x, hx, hf⟩"),
            "exact (hall x hx) hf".to_owned(),
        ],
        _ => return Err(format!("duality needs a quantified fact, not `{fact}`")),
    })
}

/// The first term of a statement whose sort the elaboration never fixed: a primitive reads one
/// sort, so a step that cites one is refused rather than narrowed to the primitive's sort.
pub(super) fn unresolved(
    formula: &Formula,
    recorded: &Recorded,
    sorts: &mut Sorts,
) -> Option<String> {
    let mut found = None;
    walk_terms(formula, &mut |term| {
        if found.is_some() {
            return;
        }
        if let Some(sort) = recorded.term(term, sorts)
            && matches!(sort, Sort::Var(_))
        {
            found = Some(format!("`{term}` sits at {sort}"));
        }
    });
    found
}

fn walk_terms<'a>(formula: &'a Formula, visit: &mut dyn FnMut(&'a ast::Term)) {
    match formula {
        Formula::Atom(atom) => match atom {
            ast::Atom::Eq(a, b) | ast::Atom::Lt(a, b) | ast::Atom::In(a, b) => {
                walk_term(a, visit);
                walk_term(b, visit);
            }
            ast::Atom::Call(_, args) => {
                for arg in args {
                    walk_term(arg, visit);
                }
            }
            ast::Atom::Falsum => {}
        },
        Formula::Not(inner) => walk_terms(inner, visit),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            walk_terms(a, visit);
            walk_terms(b, visit);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            walk_term(&bind.set, visit);
            walk_terms(&bind.body, visit);
        }
        Formula::Let(bind) => {
            walk_term(&bind.value, visit);
            walk_terms(&bind.body, visit);
        }
    }
}

fn walk_term<'a>(term: &'a ast::Term, visit: &mut dyn FnMut(&'a ast::Term)) {
    visit(term);
    match term {
        ast::Term::Add(a, b)
        | ast::Term::Sub(a, b)
        | ast::Term::Mul(a, b)
        | ast::Term::Union(a, b)
        | ast::Term::Inter(a, b) => {
            walk_term(a, visit);
            walk_term(b, visit);
        }
        ast::Term::Power(inner) => walk_term(inner, visit),
        ast::Term::Universe(inner) => walk_term(inner, visit),
        ast::Term::SUnion(inner) => walk_term(inner, visit),
        ast::Term::PairSet(left, right) => {
            walk_term(left, visit);
            walk_term(right, visit);
        }
        ast::Term::Pair(left, right) => {
            walk_term(left, visit);
            walk_term(right, visit);
        }
        ast::Term::Cons(head, tail)
        | ast::Term::Append(head, tail)
        | ast::Term::Repeat(head, tail) => {
            walk_term(head, visit);
            walk_term(tail, visit);
        }
        ast::Term::Nth(list, index, fallback) => {
            walk_term(list, visit);
            walk_term(index, visit);
            walk_term(fallback, visit);
        }
        ast::Term::Product(inner) | ast::Term::Length(inner) => walk_term(inner, visit),
        ast::Term::Gfold(carrier, op, identity, sequence) => {
            walk_term(carrier, visit);
            walk_term(op, visit);
            walk_term(identity, visit);
            walk_term(sequence, visit);
        }
        ast::Term::Powers(carrier, op, identity, head, count) => {
            walk_term(carrier, visit);
            walk_term(op, visit);
            walk_term(identity, visit);
            walk_term(head, visit);
            walk_term(count, visit);
        }
        ast::Term::OfFn(count, index) => {
            walk_term(count, visit);
            walk_term(&index.body, visit);
        }
        ast::Term::Filter(sequence, entry) => {
            walk_term(sequence, visit);
            walk_terms(&entry.body, visit);
        }
        ast::Term::The(described, fallback) => {
            walk_terms(&described.body, visit);
            walk_term(fallback, visit);
        }
        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
            for arg in args {
                walk_term(arg, visit);
            }
        }
        ast::Term::Comprehend(bind) => {
            walk_term(&bind.set, visit);
            walk_terms(&bind.body, visit);
        }
        ast::Term::Cond(condition, first, second) => {
            walk_terms(condition, visit);
            walk_term(first, visit);
            walk_term(second, visit);
        }
        ast::Term::Fold(sequence, identity, bind) => {
            walk_term(sequence, visit);
            walk_term(identity, visit);
            walk_term(&bind.body, visit);
        }
        ast::Term::Match(scrutinee, arms) => {
            walk_term(scrutinee, visit);
            for arm in arms {
                walk_term(&arm.term, visit);
            }
        }
        ast::Term::Let(bind) => {
            walk_term(&bind.value, visit);
            walk_term(&bind.body, visit);
        }
        ast::Term::Var(_)
        | ast::Term::Int(_)
        | ast::Term::Rat(_)
        | ast::Term::Imag(_)
        | ast::Term::Ints
        | ast::Term::Rats
        | ast::Term::Reals
        | ast::Term::Complexes
        | ast::Term::Any
        | ast::Term::Opaque(_)
        | ast::Term::Empty
        | ast::Term::Seq(_)
        | ast::Term::Nil
        | ast::Term::Absurd => {}
    }
}

/// Two formulas are one rewrite's two ends when they agree up to the names a binder renames to: the
/// comparison the kernel's `eq_subst` makes, since a capture-avoiding rename is the rewrite read.
fn same_rewrite(left: &Formula, right: &Formula) -> bool {
    kernel::subst::canonical_formula(left) == kernel::subst::canonical_formula(right)
}

/// One `exact` application's facts, each re-read through the equation theorems where the type the
/// application gives it differs from the type the fact was stated at. A name is a whole word of the
/// application, so a hypothesis the statement shares a prefix with is left alone.
fn wrap_terms(application: &str, names: &[String], lemmas: &str) -> String {
    let mut out = String::new();
    let bytes = application.as_bytes();
    let mut at = 0;
    let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    while at < bytes.len() {
        let starts = !word(bytes[at]) || at == 0 || !word(bytes[at - 1]);
        let matched = if starts && at != 0 {
            names.iter().find(|name| {
                application[at..].starts_with(name.as_str())
                    && (at + name.len() == bytes.len() || !word(bytes[at + name.len()]))
            })
        } else {
            None
        };
        match matched {
            Some(name) => {
                out.push_str(&format!(
                    "(by simpa (discharger := omega) only [{lemmas}] using {name})"
                ));
                at += name.len();
            }
            None => {
                let ch = application[at..].chars().next().expect("a character");
                out.push(ch);
                at += ch.len_utf8();
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use kernel::sort::{Sort, Sorts};

    use super::remint;

    /// A product's two operands are reminted as a `Set`'s or a `Seq`'s is: a variable the declaring
    /// file left free is that file's index, and the citing file's table is not it.
    #[test]
    fn a_reminted_product_remints_its_two_operands() {
        let mut sorts = Sorts::default();
        let mut minted = BTreeMap::new();
        let declaring = Sort::Product(Box::new(Sort::Var(3)), Box::new(Sort::Int));
        let env = kernel::env::Env::default();
        let Sort::Product(left, right) = remint(&mut sorts, &mut minted, &declaring, &env) else {
            panic!("a product is a product");
        };
        assert_ne!(*left, Sort::Var(3), "the operand is the declaring file's");
        assert_eq!(*right, Sort::Int, "a named operand is no variable");
    }
}
