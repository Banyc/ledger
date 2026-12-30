//! One function per rule: each reads premises and terms the replay has already unfolded, and nothing
//! else, so what a rule cannot see it cannot depend on.

mod arithmetic;
mod connectives;
mod data;
mod equality;
mod order;
mod quantifiers;
mod quotient;
mod relation;
mod sets;
mod structure;
mod the;

use ast::{Argument, Atom, Formula, Name, Rule, SortName, Term, Value};

use std::collections::BTreeSet;

use crate::env::Quiet;
use crate::env::elaborate_open;
use crate::sort::{Scope, Sort, Sorts};

/// The statements a rule reads, in the order its citation names them, the terms it carries, the
/// schema arguments it supplies, and the elaboration a substituted instance is read back through.
pub struct Facts<'a> {
    rule: Rule,
    refs: &'a [Formula],
    terms: &'a [Term],
    arguments: &'a [Argument],
    env: &'a crate::env::Env,
    scope: &'a Scope,
    sorts: &'a Sorts,
    /// The premises and the statement as the citing line wrote them: only that form names a constructor.
    written: &'a [Formula],
    stated: Option<&'a Formula>,
}

impl<'a> Facts<'a> {
    /// The facts one citation supplies: the rule, the statements and terms it names, the schema
    /// arguments it supplies, and the elaboration a substituted instance is read back through.
    pub fn new(
        rule: Rule,
        refs: &'a [Formula],
        terms: &'a [Term],
        arguments: &'a [Argument],
        env: &'a crate::env::Env,
        scope: &'a Scope,
        sorts: &'a Sorts,
    ) -> Facts<'a> {
        Facts {
            rule,
            refs,
            terms,
            arguments,
            env,
            scope,
            sorts,
            written: &[],
            stated: None,
        }
    }

    /// The same facts with the citation as it was written: the premises before the elaboration, and
    /// the statement the step states. Every rule but the three a declared sort is decided by reads
    /// only the elaborated form, so this is supplied where a replay has both.
    pub fn written(mut self, premises: &'a [Formula], stated: &'a Formula) -> Facts<'a> {
        self.written = premises;
        self.stated = Some(stated);
        self
    }
}

impl Facts<'_> {
    /// The statement at `index` of the citation.
    pub fn reference(&self, index: usize) -> Result<&Formula, String> {
        self.refs
            .get(index)
            .ok_or_else(|| format!("{} needs a reference at position {}", self.rule, index + 1))
    }

    /// The term at `index` of the `[...]` list.
    pub fn term(&self, index: usize) -> Result<&Term, String> {
        self.terms
            .get(index)
            .ok_or_else(|| format!("{} needs a term at position {}", self.rule, index + 1))
    }

    /// The premise at `index` as the citing line wrote it, which is the only form still naming a
    /// constructor.
    pub fn written_reference(&self, index: usize) -> Result<&Formula, String> {
        self.written.get(index).ok_or_else(|| {
            format!(
                "{} reads the premise as it is written, and this line supplies none at position {}",
                self.rule,
                index + 1
            )
        })
    }

    /// The statement the step states as it wrote it.
    pub fn stated(&self) -> Result<&Formula, String> {
        self.stated
            .ok_or_else(|| format!("{} reads the statement as it is written", self.rule))
    }

    /// The declared sorts, so a rule reads a declaration and not a name: the sort a binder set names,
    /// and the declaration a written term is a constructor of.
    pub fn datatypes(&self) -> &crate::datatype::Datatypes {
        self.env.datatypes()
    }

    /// The declaration a constructor term belongs to, the clause that writes it, and the fields it
    /// carries.
    pub fn application(&self, term: &Term) -> Option<(&ast::Data, usize, Vec<Term>)> {
        self.env.datatypes().application(term)
    }

    pub fn premises(&self) -> &[Formula] {
        self.refs
    }

    /// The environment, so a rule that reads a declaration by name reads the one the replay checked.
    pub fn environment(&self) -> &crate::env::Env {
        self.env
    }

    /// The name each named argument writes, by the parameter it fills: `R = Desc` supplies the name
    /// `Desc` itself, so a rule reads a declaration rather than a term of the language. A repeated
    /// parameter and a value that is no name are refused.
    pub fn names(&self) -> Result<std::collections::BTreeMap<Name, Name>, String> {
        let mut names = std::collections::BTreeMap::new();
        for argument in self.arguments {
            let name = match &argument.value {
                Value::Formula(Formula::Atom(Atom::Call(name, args))) if args.is_empty() => name,
                other => {
                    return Err(format!(
                        "{} reads the name `{}` writes, and `{other}` is no name",
                        self.rule, argument.param
                    ));
                }
            };
            if names.insert(argument.param.clone(), name.clone()).is_some() {
                return Err(format!(
                    "{} supplies `{}` twice, and one parameter is one argument",
                    self.rule, argument.param
                ));
            }
        }
        Ok(names)
    }

    /// The quotient a class map returns, when the name is one.
    pub fn quotient_of_map(&self, name: &str) -> Option<&crate::quotient::QuotientInfo> {
        self.env.quotient_of_map(name)
    }

    pub fn relation(&self, name: &str) -> Option<crate::relation::Shape<'_>> {
        self.env.relation(name)
    }

    /// How many clauses a declared relation writes.
    pub fn relation_clauses(&self, name: &str) -> Option<usize> {
        self.env.relation_clauses(name)
    }

    /// The mutual block a relation belongs to, in declaration order.
    pub fn relation_block(&self, name: &str) -> Option<&[Name]> {
        self.env.relations().block(name)
    }

    /// The given the elimination reads for one clause of a declared relation in its block.
    pub fn relation_step(
        &self,
        name: &str,
        index: usize,
        motives: &std::collections::BTreeMap<Name, crate::relation::StepMotive>,
    ) -> Result<Formula, String> {
        self.env.relations().step(name, index, motives)
    }

    /// The scope of a rule's conclusion extended with its `all` binders, each at the element sort of
    /// its own binder set: a later binder set names an earlier binder (`all v in Vec(A, n)`).
    pub fn bind_columns(&self, columns: &[(Name, Term)]) -> Result<Scope, String> {
        let mut scope = self.scope.clone();
        let mut sorts = self.sorts.clone();
        for (var, set) in columns {
            let shallow = self.env.normalize_term_shallow(set)?;
            let sort = crate::env::sort_of(&shallow, &scope, self.env, &mut sorts, &mut Quiet)?;
            let sort = sorts.settle(&sort);
            let element = sorts.as_set(&sort)?;
            scope.bind(var.clone(), element);
        }
        Ok(scope)
    }

    /// The sorts a citation fixes for a declaration's parameters, read from the element sort each of
    /// the conclusion's binders is found at: the one reading a citation and its rule share, so a
    /// clause stated at the declaration's sorts is read at the sorts this line supplied.
    pub fn instantiation(
        &self,
        declared: &[SortName],
        sets: &[Term],
        parameters: &[Name],
        scope: &Scope,
    ) -> Result<crate::scheme::Instantiation, String> {
        if parameters.is_empty() {
            return Ok(crate::scheme::Instantiation::default());
        }
        let mut sorts = self.sorts.clone();
        let mut bound = std::collections::BTreeMap::new();
        for (index, (declared, set)) in declared.iter().zip(sets).enumerate() {
            let found = {
                let shallow = self.env.normalize_term_shallow(set)?;
                let sort = crate::env::sort_of(&shallow, scope, self.env, &mut sorts, &mut Quiet)?;
                let sort = sorts.settle(&sort);
                sorts.as_set(&sort)?
            };
            crate::function::match_written(
                declared,
                &found,
                self.datatypes(),
                parameters,
                &mut bound,
                &mut sorts,
            )
            .map_err(|_| {
                format!(
                    "column {} is declared {declared}, and this line binds it at {found}",
                    index + 1
                )
            })?;
        }
        for parameter in parameters {
            if !bound
                .get(parameter)
                .is_some_and(|sort| !matches!(sorts.find(sort), crate::sort::Sort::Var(_)))
            {
                return Err(format!(
                    "the declaration is written over `{parameter}`, and no column of this line \
                     fixes it"
                ));
            }
        }
        Ok(crate::scheme::Instantiation::new(
            parameters.to_vec(),
            bound,
            self.env.datatypes().declared_parameters(),
        ))
    }

    /// The formula as the statement's elaboration would write it: unfolded, sorted, its `nth`
    /// defaults written, and reduced. A copy of the sorts is read, so the comparison mints no sort
    /// the enclosing elaboration keeps, and a variable the rule's own premise binds is one here too.
    pub fn elaborate(&self, formula: &Formula) -> Result<Formula, String> {
        let mut sorts = self.sorts.clone();
        elaborate_open(formula, self.scope, self.env, &mut sorts)
    }

    /// The term as the statement's elaboration writes it: every definition unfolded and every
    /// sequence operation reduced.
    pub fn normalize_term(&self, term: &Term) -> Result<Term, String> {
        self.env.normalize_term(term)
    }

    /// The set constant of a term's own sort, read from a copy of the sorts so the comparison mints
    /// no sort the enclosing elaboration keeps.
    pub fn sorted_constant(&self, term: &Term) -> Result<Option<Term>, String> {
        crate::env::sorted_constant(term, self.scope, self.env, self.sorts)
    }

    /// The base sort a quotient_lift description ranges over, and the set constant it names.
    pub fn quotient_base(
        &self,
        base: &SortName,
        parameters: &[Name],
        set: &Term,
    ) -> Result<Option<(SortName, Term)>, String> {
        let shallow = self.env.normalize_term_shallow(set)?;
        let mut sorts = self.sorts.clone();
        let found = crate::env::sort_of(&shallow, self.scope, self.env, &mut sorts, &mut Quiet)?;
        let found = sorts.settle(&found);
        let element = sorts.as_set(&found)?;
        let wanted = self.env.sort_of_name(base);
        let mut bound = std::collections::BTreeMap::new();
        crate::function::match_formal(&wanted, &element, parameters, &mut bound, &mut sorts)?;
        for parameter in parameters {
            if !bound
                .get(parameter)
                .is_some_and(|sort| !matches!(sorts.find(sort), Sort::Var(_)))
            {
                return Err(format!(
                    "the quotient base is written over `{parameter}`, and the set fixes it nowhere"
                ));
            }
        }
        let lookup = |name: &str| self.env.datatype(name).map(|data| data.params.as_slice());
        let Some(name) = crate::env::sort_name_of(&element, &lookup) else {
            return Ok(None);
        };
        Ok(Some((name.clone(), ast::sort::constant(&name))))
    }

    /// The names the enclosing scope binds, so a schema argument can tell its hole, which the
    /// induction variable occupies, from a name the enclosing context fixes.
    pub fn bound(&self) -> BTreeSet<Name> {
        self.scope.names()
    }

    /// Whether the tree declares `name` — a definition, a declared sort or a constructor, or a
    /// lemma's predicate parameter — so a schema argument reads it as a term and not as a free
    /// variable.
    pub fn defines(&self, name: &str) -> bool {
        self.env.declares(name) || self.env.parameter(name).is_some()
    }

    /// A set that is the whole product universe of its component set constants: the product set
    /// constant in any normal form (`pair_set(A, B)` alone or unfolded through its definition),
    /// returned as its two component constants.
    pub fn product_set_constant(&self, set: &Term) -> Result<Option<(Term, Term)>, String> {
        let mut sorts = self.sorts.clone();
        let found = crate::env::sort_of(set, self.scope, self.env, &mut sorts, &mut Quiet)?;
        let Sort::Set(element) = sorts.find(&found) else {
            return Ok(None);
        };
        let Sort::Product(left, right) = sorts.find(&element) else {
            return Ok(None);
        };
        let parameters = |name: &str| {
            self.env
                .datatypes()
                .sort(name)
                .map(|data| data.params.as_slice())
        };
        let Some(left_name) = crate::env::sort_name_of(&left, &parameters) else {
            return Ok(None);
        };
        let Some(right_name) = crate::env::sort_name_of(&right, &parameters) else {
            return Ok(None);
        };
        let left_constant = ast::sort::constant(&left_name);
        let right_constant = ast::sort::constant(&right_name);
        let expected = Term::PairSet(
            left_constant.clone().boxed(),
            right_constant.clone().boxed(),
        );
        let normalized_set = self.normalize_term(set)?;
        let normalized_expected = self.normalize_term(&expected)?;
        if crate::subst::canonical(&normalized_set) == crate::subst::canonical(&normalized_expected)
        {
            Ok(Some((left_constant, right_constant)))
        } else {
            Ok(None)
        }
    }

    /// The statement the one schema parameter `name` is supplied, which must be a formula.
    pub fn predicate(&self, name: &str) -> Result<&Formula, String> {
        let mut found = None;
        for argument in self.arguments {
            if argument.param == name {
                if found.is_some() {
                    return Err(format!(
                        "{}'s parameter {name} is cited twice, and one parameter is one argument",
                        self.rule
                    ));
                }
                found = Some(argument);
            } else if argument.hole().is_none() {
                return Err(format!(
                    "{} has no parameter {}, and this line supplies {}",
                    self.rule, name, argument.param
                ));
            }
        }
        let Some(argument) = found else {
            return Err(format!(
                "{} takes one argument, and this line supplies {}",
                self.rule,
                self.arguments.len()
            ));
        };
        let Value::Formula(formula) = &argument.value else {
            return Err(format!("{} takes a statement for {name}", self.rule));
        };
        Ok(formula)
    }

    /// The holes the line writes after its schema argument, in the order it writes them: a rule's
    /// parameter fills them at the one arity it declares.
    pub fn holes(&self, name: &str) -> Vec<Name> {
        self.arguments
            .iter()
            .filter(|argument| argument.param != name)
            .filter_map(|argument| argument.hole().cloned())
            .collect()
    }
}

/// The refusal for a rule that reads no schema argument, which is every rule but `data_induction`.
pub fn arguments_refused(rule: Rule, count: usize) -> String {
    format!("{rule} takes no schema argument, and this line supplies {count}")
}

/// Whether the statement follows from the premises, under the named rule.
pub fn check(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let rule = facts.rule;
    let arguments = facts.arguments;
    if !arguments.is_empty() && !rule.takes_arguments() {
        return Err(arguments_refused(rule, arguments.len()));
    }
    match rule {
        Rule::Hypothesis => structure::hypothesis(facts, statement),
        Rule::Duality => structure::duality(facts, statement),
        Rule::Classical => structure::classical(facts, statement),
        Rule::ExFalso => structure::ex_falso(facts, statement),
        Rule::ModusPonens => connectives::modus_ponens(facts, statement),
        Rule::AndIntro => connectives::and_intro(facts, statement),
        Rule::AndElimL => connectives::and_elim_l(facts, statement),
        Rule::AndElimR => connectives::and_elim_r(facts, statement),
        Rule::OrIntroL => connectives::or_intro_l(facts, statement),
        Rule::OrIntroR => connectives::or_intro_r(facts, statement),
        Rule::NotElim => connectives::not_elim(facts, statement),
        Rule::AllElim => quantifiers::all_elim(facts, statement),
        Rule::SomeIntro => quantifiers::some_intro(facts, statement),
        Rule::EqRefl => equality::eq_refl(facts, statement),
        Rule::EqSubst => equality::eq_subst(facts, statement),
        Rule::SetExt => equality::set_ext(facts, statement),
        Rule::ComprehendIn => sets::comprehend_in(facts, statement),
        Rule::ComprehendOut => sets::comprehend_out(facts, statement),
        Rule::ZIn => sets::z_in(facts, statement),
        Rule::Arith => arithmetic::arith(facts, statement),
        Rule::RatArith => arithmetic::rat_arith(facts, statement),
        Rule::Ring => arithmetic::ring(facts, statement),
        Rule::WellOrdering => order::well_ordering(facts, statement),
        Rule::TheIntro => the::the_intro(facts, statement),
        Rule::DataInj => data::data_inj(facts, statement),
        Rule::DataDisjoint => data::data_disjoint(facts, statement),
        Rule::DataInduction => data::data_induction(facts, statement),
        Rule::RelationInduction => relation::relation_induction(facts, statement),
        Rule::WellFoundedInduction => relation::well_founded_induction(facts, statement),
        Rule::QuotientLift => quotient::quotient_lift(facts, statement),
        Rule::ImplyIntro | Rule::NotIntro | Rule::AllIntro | Rule::SomeElim | Rule::OrElim => {
            Err(format!("{rule} reads a nested proof"))
        }
        Rule::Suppose | Rule::Intro | Rule::Witness => {
            Err(format!("{rule} opens a block, and no block is here"))
        }
    }
}

/// The one message shape: what the rule built, and what the step says. Both sides are elaborated
/// and reduced here, and compared up to the names they bind, because a substitution freshens a
/// binder the substituted term would be captured by.
pub fn same(facts: &Facts<'_>, left: &Formula, right: &Formula, what: &str) -> Result<(), String> {
    let left = facts.elaborate(left)?;
    let right = facts.elaborate(right)?;
    if crate::subst::canonical_formula(&left) == crate::subst::canonical_formula(&right) {
        return Ok(());
    }
    Err(format!("{what} is `{left}`, and the step says `{right}`"))
}

/// The same comparison at the term level, for a rule that builds one term of its instance and reads
/// it against a term the step states: every definition unfolded and every sequence operation
/// reduced, so a reduction the step's own elaboration applied is one the rule reads back.
pub fn same_term(facts: &Facts<'_>, left: &Term, right: &Term, what: &str) -> Result<(), String> {
    let left = facts.normalize_term(left)?;
    let right = facts.normalize_term(right)?;
    if crate::subst::canonical(&left) == crate::subst::canonical(&right) {
        return Ok(());
    }
    Err(format!("{what} is `{left}`, and the step says `{right}`"))
}
