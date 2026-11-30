use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use ast::{
    Atom, Body, Decl, Def, Formula, Justification, Lemma, LemmaBody, Name, Predicate, Proof, Ref,
    Rule, Step, Symbol, Term, Value,
};

use crate::env::{Env, Signature, bind_params, sort_of, well_sorted};
use crate::rules;
use crate::site::{Refusal, Site};
use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, Instantiation, free_vars, instantiate, substitute};

/// Which declaration a report is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Def,
    Lemma,
    Symbol,
}

/// One declaration, checked or refused.
pub struct Report {
    pub name: String,
    pub kind: Kind,
    pub result: Result<(), Refusal>,
}

/// Replay every declaration in dependency order: a use site may come before what it uses, and only a
/// declaration that reaches itself is refused for the order. `origin` is the file, where a symbol,
/// being trusted, may be declared; `mod` and `use` are not replayed, so the loop skips them.
pub fn check_file(declarations: &[Decl], origin: &Path) -> Vec<Report> {
    let mut checker = Checker {
        env: Env::default(),
        sorts: Sorts::default(),
    };
    let declarations: Vec<&Decl> = declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration,
                Decl::Def(_) | Decl::Lemma(_) | Decl::Symbol(_) | Decl::Predicate(_)
            )
        })
        .collect();
    let names: Vec<Name> = declarations
        .iter()
        .map(|declaration| declaration_name(declaration))
        .collect();
    let known: BTreeMap<Name, usize> = names
        .iter()
        .enumerate()
        .map(|(index, name)| (name.clone(), index))
        .collect();

    let mut refused: Vec<Option<String>> = vec![None; declarations.len()];
    for (index, declaration) in declarations.iter().enumerate() {
        match declaration {
            Decl::Symbol(symbol) => {
                refused[index] = declare(&mut checker.env, symbol, origin).err();
            }
            Decl::Predicate(predicate) => {
                refused[index] = declare_predicate(&mut checker.env, predicate, origin).err();
            }
            Decl::Lemma(lemma) => {
                if let LemmaBody::Import(_) = &lemma.body {
                    refused[index] = trusted_base_only(origin, "an import").err();
                }
            }
            Decl::Def(_) | Decl::Module(_) | Decl::Use(_) => {}
        }
    }
    for (index, declaration) in declarations.iter().enumerate() {
        if let Decl::Lemma(lemma) = declaration
            && let Err(reason) = checker.env.register_lemma(lemma)
        {
            refused[index] = Some(reason);
        }
    }

    let uses: Vec<BTreeSet<usize>> = declarations
        .iter()
        .map(|declaration| {
            let mut named = BTreeSet::new();
            collect_names(declaration, &mut named);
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
            Decl::Module(_) | Decl::Use(_) => Kind::Def,
        })
        .collect();
    let order = schedule(&uses, &names, &kinds, &mut refused);
    let mut results: Vec<Option<Result<(), Refusal>>> = refused
        .iter()
        .map(|reason| {
            reason.clone().map(|reason| {
                Err(Refusal {
                    site: Site {
                        unit: String::new(),
                        path: Vec::new(),
                    },
                    reason,
                })
            })
        })
        .collect();
    for (index, result) in results.iter_mut().enumerate() {
        if let Some(Err(refusal)) = result {
            *result = Some(Err(Refusal {
                site: Site {
                    unit: names[index].clone(),
                    path: Vec::new(),
                },
                reason: refusal.reason.clone(),
            }));
        }
    }

    for index in order {
        if results[index].is_some() {
            continue;
        }
        let broken = uses[index]
            .iter()
            .find(|used| matches!(results[**used], Some(Err(_))));
        if let Some(used) = broken {
            results[index] = Some(Err(Refusal {
                site: Site {
                    unit: names[index].clone(),
                    path: Vec::new(),
                },
                reason: format!("depends on {}, which was refused", names[*used]),
            }));
            continue;
        }
        let site = Site {
            unit: names[index].clone(),
            path: Vec::new(),
        };
        results[index] = Some(checker.declaration(declarations[index], &site));
    }

    declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| Report {
            name: names[index].clone(),
            kind: match declaration {
                Decl::Def(_) => Kind::Def,
                Decl::Lemma(_) => Kind::Lemma,
                Decl::Symbol(_) | Decl::Predicate(_) => Kind::Symbol,
                Decl::Module(_) | Decl::Use(_) => Kind::Def,
            },
            result: results[index].clone().unwrap_or(Ok(())),
        })
        .collect()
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
                // A signature holds no term, so a symbol depends on nothing and cannot be held
                // back here.
                Kind::Symbol => unreachable!("a symbol is never pending"),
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

struct Frame {
    scope: Scope,
    steps: Vec<Formula>,
    visible: BTreeMap<u32, Formula>,
}

impl Frame {
    fn fact(&self, reference: &Ref) -> Result<&Formula, String> {
        match reference {
            Ref::Given(number) | Ref::Step(number) => self
                .visible
                .get(number)
                .ok_or_else(|| format!("step {number} is not in scope")),
        }
    }
}

struct Checker {
    env: Env,
    sorts: Sorts,
}

impl Checker {
    fn declaration(&mut self, declaration: &Decl, site: &Site) -> Result<(), Refusal> {
        match declaration {
            Decl::Def(def) => {
                let scope = Scope::default();
                self.definition(def, &scope, site)
            }
            Decl::Lemma(lemma) => self.lemma(lemma),
            Decl::Symbol(_) | Decl::Predicate(_) => Ok(()),
            Decl::Module(_) | Decl::Use(_) => Ok(()),
        }
    }

    fn lemma(&mut self, lemma: &Lemma) -> Result<(), Refusal> {
        let site = Site {
            unit: lemma.name.clone(),
            path: Vec::new(),
        };
        let mut declared = BTreeSet::new();
        for param in &lemma.params {
            let name = match param {
                ast::Param::Value(name) => name,
                ast::Param::Predicate { name, .. } => name,
            };
            if !declared.insert(name.clone()) {
                return Err(Refusal {
                    site: site.clone(),
                    reason: format!("{name} is a parameter twice, and a name is one thing"),
                });
            }
            self.owned(name, &site)?;
        }
        let scope = bind_params(lemma, &mut self.sorts);
        self.env.open_parameters(&lemma.params);
        let checked = self.lemma_body(lemma, scope, site);
        self.env.close_parameters();
        checked
    }

    fn lemma_body(&mut self, lemma: &Lemma, scope: Scope, site: Site) -> Result<(), Refusal> {
        let mut visible = BTreeMap::new();
        for (index, given) in lemma.given.iter().enumerate() {
            if given.number as usize != index + 1 {
                return Err(Refusal {
                    site: site.clone(),
                    reason: format!("premise {} comes before premise {}", index, given.number),
                });
            }
            let formula = self.statement(&given.formula, &scope, &site)?;
            visible.insert(given.number, formula);
        }
        let mut next = lemma.given.len() as u32 + 1;
        let goal = self.statement(&lemma.prove, &scope, &site)?;
        let proof = match &lemma.body {
            // An import is attributed, not asserted: the kernel settles the shape and never that the
            // statement is the one the source names, so fidelity is the author's claim and the one
            // thing here a reader checks outside the tree.
            LemmaBody::Import(_) => return Ok(()),
            LemmaBody::Both { .. } => {
                return Err(Refusal {
                    site,
                    reason: format!(
                        "{} carries both a proof and a source, and a lemma is one or the other",
                        lemma.name
                    ),
                });
            }
            LemmaBody::Proof(proof) => proof,
        };
        let mut frame = Frame {
            scope,
            steps: Vec::new(),
            visible,
        };
        self.replay(proof, &mut frame, &mut next, &site)?;
        let reached = frame.steps.last().ok_or_else(|| Refusal {
            site: site.clone(),
            reason: "the proof has no steps".to_owned(),
        })?;
        if *reached != goal {
            return Err(Refusal {
                site,
                reason: format!("the proof ends at `{reached}`, and the lemma states `{goal}`"),
            });
        }
        Ok(())
    }

    /// A name a definition or a symbol owns may not be bound by anything: the owner would win.
    fn owned(&self, name: &str, site: &Site) -> Result<(), Refusal> {
        if let Some(reason) = claimed(&self.env, name) {
            return Err(Refusal {
                site: site.clone(),
                reason,
            });
        }
        Ok(())
    }

    fn statement(
        &mut self,
        formula: &Formula,
        scope: &Scope,
        site: &Site,
    ) -> Result<Formula, Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        if let Some(reason) = shadowing(formula, &self.env) {
            return Err(refused(reason));
        }
        let normalized = self.env.normalize(formula).map_err(refused)?;
        well_sorted(&normalized, scope, &self.env, &mut self.sorts).map_err(refused)?;
        Ok(normalized)
    }

    fn replay(
        &mut self,
        proof: &Proof,
        frame: &mut Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        self.env.open_scope();
        let played = self
            .definition_list(&proof.locals, frame, site)
            .and_then(|()| self.play(&proof.steps, frame, next, site));
        self.env.close_scope();
        played
    }

    /// A proof's local names: macros, scoped to the block that declares them.
    fn definition_list(
        &mut self,
        locals: &[Def],
        frame: &Frame,
        site: &Site,
    ) -> Result<(), Refusal> {
        for local in locals {
            self.definition(local, &frame.scope, site)?;
        }
        Ok(())
    }

    fn definition(&mut self, def: &Def, outer: &Scope, site: &Site) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let mut scope = outer.clone();
        for param in &def.params {
            if let ast::Param::Value(name) = param {
                self.owned(name, site)?;
                let sort = self.sorts.fresh();
                scope.bind(name.clone(), sort);
            }
        }
        match &def.body {
            Body::Formula(body) => {
                let body = self.env.normalize(body).map_err(refused)?;
                well_sorted(&body, &scope, &self.env, &mut self.sorts).map_err(refused)?;
            }
            Body::Term(body) => {
                let body = self.env.normalize_term(body).map_err(refused)?;
                sort_of(&body, &scope, &self.env, &mut self.sorts).map_err(refused)?;
            }
        }
        self.env
            .define(def, &outer.names().into_iter().collect::<Vec<_>>())
            .map_err(refused)
    }

    fn play(
        &mut self,
        steps: &[Step],
        frame: &mut Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        for step in steps {
            let here = Site {
                unit: site.unit.clone(),
                path: {
                    let mut path = site.path.clone();
                    path.push(step.number);
                    path
                },
            };
            if step.number != *next {
                return Err(Refusal {
                    site: here,
                    reason: format!(
                        "step {number} comes where step {} belongs",
                        *next,
                        number = step.number
                    ),
                });
            }
            *next += 1;
            let statement = self.statement(&step.statement, &frame.scope, &here)?;
            self.justify(step, &statement, frame, next, &here)?;
            frame.visible.insert(step.number, statement.clone());
            frame.steps.push(statement);
        }
        Ok(())
    }

    fn justify(
        &mut self,
        step: &Step,
        statement: &Formula,
        frame: &Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let gated = match &step.justification {
            Justification::Cite { .. } => None,
            Justification::Rule { rule, refs, terms } => {
                Some((*rule, terms.as_slice(), refs.as_slice()))
            }
            Justification::Block { rule, refs, .. } => {
                Some((*rule, &[] as &[Term], refs.as_slice()))
            }
        };
        if let Some((rule, terms, refs)) = gated {
            self.read_by_primitive(rule, terms, refs, statement, frame)
                .map_err(refused)?;
        }
        match &step.justification {
            Justification::Cite {
                lemma,
                refs,
                arguments,
            } => self.cite(lemma, refs, arguments, statement, frame, site),
            Justification::Block { rule, .. } => {
                self.block_rule(*rule, step, statement, frame, next, site)
            }
            Justification::Rule { rule, refs, terms } => self
                .plain_rule(*rule, refs, terms, statement, frame)
                .map_err(refused),
        }
    }

    /// Every plain rule reads resolved premises and unfolded terms, and nothing else.
    fn plain_rule(
        &mut self,
        rule: Rule,
        refs: &[Ref],
        terms: &[Term],
        statement: &Formula,
        frame: &Frame,
    ) -> Result<(), String> {
        let premises: Vec<Formula> = refs
            .iter()
            .map(|reference| frame.fact(reference).cloned())
            .collect::<Result<_, _>>()?;
        let terms: Vec<Term> = terms
            .iter()
            .map(|term| self.env.normalize_term(term))
            .collect::<Result<_, _>>()?;
        rules::check(rule, &premises, &terms, statement)
    }

    /// No primitive reads a sort its declaration does not name. The registry is the authority: a rule
    /// naming a primitive's id is gated by the sorts that primitive declares, whichever dispatcher
    /// runs it, so a rule added with a primitive is gated without anything here naming it.
    fn read_by_primitive(
        &mut self,
        rule: Rule,
        terms: &[Term],
        refs: &[Ref],
        statement: &Formula,
        frame: &Frame,
    ) -> Result<(), String> {
        let Some(primitive) = crate::primitives::Primitive::reads(rule) else {
            return Ok(());
        };
        let declared = primitive.sorts();
        for term in terms {
            let term = self.env.normalize_term(term)?;
            self.read_term(rule, &declared, &term, &frame.scope)?;
        }
        for reference in refs {
            let premise = frame.fact(reference)?.clone();
            self.read_formula(rule, &declared, &premise, &frame.scope)?;
        }
        self.read_formula(rule, &declared, statement, &frame.scope)
    }

    /// A term is one the primitive reads when its sort is what the declaration names, or a sort the
    /// tower embeds into it, or the element sort of a declared set; and when no part of it walks
    /// `Real`, which `Real` being opaque is what no declaration covers.
    fn read_sort(
        &mut self,
        rule: Rule,
        declared: &[Sort],
        term: &Term,
        scope: &Scope,
    ) -> Result<(), String> {
        let found = sort_of(term, scope, &self.env, &mut self.sorts)?;
        let found = self.sorts.find(&found);
        if reads(&mut self.sorts, &found, declared) {
            return Ok(());
        }
        if found == Sort::Real {
            return Err(format!(
                "{rule} does not read Real: a real is a sort for stating, not deciding"
            ));
        }
        if found == Sort::Any {
            return Err(format!(
                "{rule} does not read Any: an opaque sort is for stating, not deciding"
            ));
        }
        let names: Vec<String> = declared.iter().map(ToString::to_string).collect();
        Err(format!(
            "{rule} reads {}, and {term} is a {found}",
            names.join(", ")
        ))
    }

    fn read_term(
        &mut self,
        rule: Rule,
        declared: &[Sort],
        term: &Term,
        scope: &Scope,
    ) -> Result<(), String> {
        self.read_sort(rule, declared, term, scope)?;
        match term {
            Term::Add(a, b)
            | Term::Sub(a, b)
            | Term::Mul(a, b)
            | Term::Union(a, b)
            | Term::Inter(a, b) => {
                self.read_term(rule, declared, a, scope)?;
                self.read_term(rule, declared, b, scope)
            }
            Term::Power(inner) => self.read_term(rule, declared, inner, scope),
            Term::Call(_, args) | Term::Apply(_, args) => {
                for argument in args {
                    self.read_term(rule, declared, argument, scope)?;
                }
                Ok(())
            }
            Term::Comprehend(bind) => {
                self.read_term(rule, declared, &bind.set, scope)?;
                let element = self.element_sort(&bind.set, scope)?;
                let mut inner = scope.clone();
                inner.bind(bind.var.clone(), element);
                self.read_formula(rule, declared, &bind.body, &inner)
            }
            Term::Var(_)
            | Term::Int(_)
            | Term::Rat(_)
            | Term::Imag(_)
            | Term::Ints
            | Term::Rats
            | Term::Reals
            | Term::Complexes
            | Term::Any
            | Term::Empty => Ok(()),
        }
    }

    fn read_formula(
        &mut self,
        rule: Rule,
        declared: &[Sort],
        formula: &Formula,
        scope: &Scope,
    ) -> Result<(), String> {
        match formula {
            Formula::Atom(atom) => match atom {
                Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::In(a, b) => {
                    self.read_term(rule, declared, a, scope)?;
                    self.read_term(rule, declared, b, scope)
                }
                Atom::Call(_, args) => {
                    for argument in args {
                        self.read_term(rule, declared, argument, scope)?;
                    }
                    Ok(())
                }
                Atom::Falsum => Ok(()),
            },
            Formula::Not(inner) => self.read_formula(rule, declared, inner, scope),
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
                self.read_formula(rule, declared, a, scope)?;
                self.read_formula(rule, declared, b, scope)
            }
            Formula::All(bind) | Formula::Some(bind) => {
                self.read_term(rule, declared, &bind.set, scope)?;
                let element = self.element_sort(&bind.set, scope)?;
                let mut inner = scope.clone();
                inner.bind(bind.var.clone(), element);
                self.read_formula(rule, declared, &bind.body, &inner)
            }
        }
    }

    /// The element sort of a set term, for the variable a quantifier or a comprehension binds.
    fn element_sort(&mut self, set: &Term, scope: &Scope) -> Result<Sort, String> {
        let sort = sort_of(set, scope, &self.env, &mut self.sorts)?;
        self.sorts.as_set(&sort)
    }

    /// A block rule fixes what each nested proof opens with and where it ends.
    fn block_rule(
        &mut self,
        rule: Rule,
        step: &Step,
        statement: &Formula,
        frame: &Frame,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        let (refs, blocks) = match &step.justification {
            Justification::Block { refs, blocks, .. } => (refs.as_slice(), blocks.as_slice()),
            _ => {
                return Err(Refusal {
                    site: site.clone(),
                    reason: format!("{rule} reads a nested proof"),
                });
            }
        };
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let cited = match (rule.cites(), refs) {
            (false, []) => None,
            (false, _) => {
                return Err(refused(format!(
                    "{rule} takes nothing but a block, and this line names {}",
                    refs.len()
                )));
            }
            (true, [one]) => Some(frame.fact(one).map_err(refused)?.clone()),
            (true, _) => {
                return Err(refused(format!(
                    "{rule} names the fact it eliminates, and this line names {}",
                    refs.len()
                )));
            }
        };
        let openings = rules::expectations(rule, statement).map_err(refused)?;
        let conclusion = rules::conclusion(rule, statement).map_err(refused)?;
        if openings.len() != blocks.len() {
            return Err(refused(format!(
                "{rule} reads {count} nested proof(s), and {here} are here",
                count = openings.len(),
                here = blocks.len()
            )));
        }
        for (block, expectation) in blocks.iter().zip(openings) {
            let mut scope = frame.scope.clone();
            let expectation = match expectation {
                rules::Expectation::Intro { var, set } => {
                    let set = self.env.normalize_term(&set).map_err(refused)?;
                    let element = self.element(&set, &frame.scope, site)?;
                    scope.bind(var.clone(), element);
                    rules::Expectation::Intro { var, set }
                }
                other => other,
            };
            self.nested(
                block,
                frame,
                Opening {
                    scope,
                    expectation,
                    cited: cited.clone(),
                    conclusion: conclusion.clone(),
                },
                next,
                site,
            )?;
        }
        Ok(())
    }

    fn element(&mut self, set: &Term, scope: &Scope, site: &Site) -> Result<Sort, Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let sort = sort_of(set, scope, &self.env, &mut self.sorts).map_err(refused)?;
        self.sorts.as_set(&sort).map_err(refused)
    }

    /// Replay a block: its first line states what the block assumes, and its last line states what
    /// the block concludes.
    fn nested(
        &mut self,
        block: &Proof,
        frame: &Frame,
        opening: Opening,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        self.env.open_scope();
        let nested = self.nested_scoped(block, frame, opening, next, site);
        self.env.close_scope();
        nested
    }

    fn nested_scoped(
        &mut self,
        block: &Proof,
        frame: &Frame,
        opening: Opening,
        next: &mut u32,
        site: &Site,
    ) -> Result<(), Refusal> {
        let Opening {
            mut scope,
            expectation,
            cited: parent,
            conclusion,
        } = opening;
        self.definition_list(&block.locals, frame, site)?;
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        if let rules::Expectation::Intro { var, .. } = &expectation {
            self.owned(var, site)?;
        }
        let Some(first) = block.steps.first() else {
            return Err(refused("the nested proof has no steps".to_owned()));
        };
        if first.number != *next {
            return Err(refused(format!(
                "the block opens at {number}, where {next} belongs",
                number = first.number
            )));
        }
        let (rule, refs) = match &first.justification {
            Justification::Rule { rule, refs, .. } => (*rule, refs.as_slice()),
            _ => {
                return Err(refused(format!(
                    "the block opens with `{}`, which takes no nested proof",
                    expectation.rule()
                )));
            }
        };
        if rule != expectation.rule() {
            return Err(refused(format!(
                "the block opens on `{}`, and this line says `{rule}`",
                expectation.rule()
            )));
        }
        let named = match (expectation.cites(), refs) {
            (false, []) => None,
            (false, _) => {
                return Err(refused(format!(
                    "`{}` takes the assumption from the enclosing step, and this line names {}",
                    expectation.rule(),
                    refs.len()
                )));
            }
            (true, [one]) => Some(frame.fact(one).map_err(refused)?.clone()),
            (true, _) => {
                return Err(refused(format!(
                    "`{}` names the fact it eliminates, and this line names {}",
                    expectation.rule(),
                    refs.len()
                )));
            }
        };
        if let (Some(held), Some(opening)) = (&parent, &named)
            && held != opening
        {
            return Err(refused(format!(
                "the step eliminates `{held}`, and this line names `{opening}`"
            )));
        }
        let introduced = match (&expectation, &named) {
            (rules::Expectation::Witness, Some(Formula::Some(bind))) => {
                let name = self
                    .witness_name(&first.statement, &scope)
                    .map_err(refused)?;
                self.owned(&name, site)?;
                let element = self.element(&bind.set, &frame.scope, site)?;
                scope.bind(name.clone(), element);
                Some((
                    name,
                    bind.var.clone(),
                    bind.set.clone(),
                    (*bind.body).clone(),
                ))
            }
            (rules::Expectation::Witness, _) => {
                return Err(refused(
                    "`witness` names a `some` fact, and this one is not".to_owned(),
                ));
            }
            _ => None,
        };
        if let Some((name, ..)) = &introduced
            && escapes(&conclusion, std::slice::from_ref(name))
        {
            return Err(refused(format!(
                "the block concludes `{conclusion}`, which mentions the witness {name}"
            )));
        }
        let statement = self.statement(&first.statement, &scope, site)?;
        let expected = match (&expectation, &introduced, &named) {
            (rules::Expectation::FromStatement(assumed), _, _) => assumed.clone(),
            (rules::Expectation::Intro { var, set }, _, _) => {
                Formula::Atom(Atom::In(Term::Var(var.clone()), set.clone()))
            }
            (rules::Expectation::Witness, Some((name, var, set, body)), _) => {
                let mut fresh = Fresh::default();
                let instance = substitute(body, var, &Term::Var(name.clone()), &mut fresh);
                Formula::And(
                    Formula::Atom(Atom::In(Term::Var(name.clone()), set.clone())).boxed(),
                    instance.boxed(),
                )
            }
            (rules::Expectation::Witness, None, _) => {
                return Err(refused("the block names no witness".to_owned()));
            }
            (rules::Expectation::OrCase { side }, _, Some(Formula::Or(left, right))) => {
                match side {
                    rules::Side::Left => (**left).clone(),
                    rules::Side::Right => (**right).clone(),
                }
            }
            (rules::Expectation::OrCase { .. }, _, _) => {
                return Err(refused(
                    "an `or_elim` branch names a `||` fact, and this one is not".to_owned(),
                ));
            }
        };
        self.same(&expected, &statement, "what the block assumes")
            .map_err(refused)?;
        *next += 1;
        let mut visible = frame.visible.clone();
        visible.insert(first.number, statement.clone());
        let mut child = Frame {
            scope,
            steps: vec![statement],
            visible,
        };
        self.play(&block.steps[1..], &mut child, next, site)?;
        let reached = child.steps.last().cloned().ok_or_else(|| Refusal {
            site: site.clone(),
            reason: "the nested proof has no steps".to_owned(),
        })?;
        self.same(&reached, &conclusion, "what the block concludes")
            .map_err(refused)
    }

    /// The one name in the opening statement that the block introduces.
    fn witness_name(&self, statement: &Formula, scope: &Scope) -> Result<Name, String> {
        let named: Vec<Name> = free_vars(statement)
            .into_iter()
            .filter(|name| scope.sort(name).is_none() && !self.env.defines(name))
            .collect();
        match named.as_slice() {
            [one] => Ok(one.clone()),
            _ => Err(format!(
                "`{statement}` must name exactly one fresh variable, and names {}",
                named.len()
            )),
        }
    }

    fn cite(
        &mut self,
        lemma: &str,
        refs: &[Ref],
        arguments: &[ast::Argument],
        statement: &Formula,
        frame: &Frame,
        site: &Site,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        let Some(signature) = self.env.lemma(lemma).cloned() else {
            return Err(refused(format!("{lemma} is not a lemma")));
        };
        let Signature {
            given,
            prove,
            params,
        } = signature;
        let mut values = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let Some(param) = params.iter().find(|param| match param {
                ast::Param::Value(name) => *name == argument.param,
                ast::Param::Predicate { name, .. } => *name == argument.param,
            }) else {
                return Err(refused(format!(
                    "{lemma} has no parameter {}",
                    argument.param
                )));
            };
            let value = match (&argument.value, param) {
                (
                    ast::Value::Formula(Formula::Atom(Atom::Call(bare, args))),
                    ast::Param::Value(_),
                ) if args.is_empty() => ast::Value::Term(Term::Var(bare.clone())),
                (value, _) => value.clone(),
            };
            match (param, value) {
                (ast::Param::Value(name), ast::Value::Term(term)) => {
                    values.push((name.as_str(), Instantiation::Value(term)));
                }
                (ast::Param::Predicate { name, arity }, ast::Value::Formula(body)) => {
                    values.push((
                        name.as_str(),
                        Instantiation::Predicate {
                            arity: *arity,
                            body,
                        },
                    ));
                }
                _ => return Err(refused(format!("{} has the wrong kind", argument.param))),
            }
        }
        let mut fresh = Fresh::default();
        let given = given
            .iter()
            .map(|formula| instantiate(formula, &values, &mut fresh))
            .collect::<Result<Vec<_>, _>>()
            .map_err(refused)?;
        let prove = instantiate(&prove, &values, &mut fresh).map_err(refused)?;
        let given = given
            .iter()
            .map(|formula| self.env.normalize(formula))
            .collect::<Result<Vec<_>, _>>()
            .map_err(refused)?;
        let prove = self.env.normalize(&prove).map_err(refused)?;
        for (reference, expected) in refs.iter().zip(&given) {
            let fact = frame.fact(reference).map_err(refused)?.clone();
            self.same(&fact, expected, "the premise the citation needs")
                .map_err(refused)?;
        }
        if refs.len() != given.len() {
            return Err(refused(format!(
                "{lemma} needs {} premises, and {} were cited",
                given.len(),
                refs.len()
            )));
        }
        self.same(statement, &prove, "the lemma's conclusion")
            .map_err(refused)
    }

    fn same(&self, left: &Formula, right: &Formula, what: &str) -> Result<(), String> {
        let left = self.env.normalize(left)?;
        let right = self.env.normalize(right)?;
        if left == right {
            return Ok(());
        }
        Err(format!("{what} is `{left}`, and the step says `{right}`"))
    }
}

/// Whether a primitive declaring `declared` reads a term of this sort: one the tower embeds into a
/// declared sort, or an element of a declared set, and none that walks `Real`, which no declaration
/// covers.
fn reads(sorts: &mut Sorts, found: &Sort, declared: &[Sort]) -> bool {
    if found.has_real() {
        return false;
    }
    declared.iter().any(|one| {
        sorts.compatible(found, one)
            || found.at_most(one)
            || matches!(one, Sort::Set(element) if sorts.compatible(found, element))
    })
}

/// Names a statement cannot mention, used to keep a witness out of the conclusion.
pub fn escapes(formula: &Formula, names: &[String]) -> bool {
    let free = free_vars(formula);
    names.iter().any(|name| free.contains(name))
}

fn declaration_name(declaration: &Decl) -> String {
    match declaration {
        Decl::Def(def) => def.name.clone(),
        Decl::Lemma(lemma) => lemma.name.clone(),
        Decl::Symbol(symbol) => symbol.name.clone(),
        Decl::Predicate(predicate) => predicate.name.clone(),
        Decl::Module(name) => format!("mod {name}"),
        Decl::Use(path) => format!("use {path}"),
    }
}

/// Declare a symbol, if the file is one that may declare it. A symbol is trusted to denote a
/// function of its signature, so the trusted base grows only where the assumptions are stated.
fn declare(env: &mut Env, symbol: &Symbol, origin: &Path) -> Result<(), String> {
    trusted_base_only(origin, "a symbol")?;
    env.declare_symbol(symbol)
}

/// Declare a predicate, under the same rule: it is trusted to denote a relation of its signature.
fn declare_predicate(env: &mut Env, predicate: &Predicate, origin: &Path) -> Result<(), String> {
    trusted_base_only(origin, "a predicate")?;
    env.declare_predicate(predicate)
}

/// Why a name in the trusted base -- a symbol, an import -- may be declared here, or may not: the
/// base grows in one directory, so `assumptions/` is where a reader looks for what is assumed.
fn trusted_base_only(origin: &Path, what: &str) -> Result<(), String> {
    if under_assumptions(origin) {
        return Ok(());
    }
    Err(format!(
        "{what} may be declared only in a file under `assumptions/`"
    ))
}

/// Whether a path is under an `assumptions` directory, at any depth. The directory is the whole of
/// the rule, so this is also what a generator asks of the directory it writes a tree under.
pub fn under_assumptions(origin: &Path) -> bool {
    origin
        .components()
        .any(|component| component.as_os_str() == "assumptions")
}

/// Why a declaration already owns a name, so a binder may not claim it.
fn claimed(env: &Env, name: &str) -> Option<String> {
    if env.defines(name) {
        return Some(format!(
            "{name} names a definition and cannot also be bound"
        ));
    }
    if env.is_symbol(name) {
        return Some(format!("{name} is a symbol, and cannot also be bound"));
    }
    if env.predicate(name).is_some() {
        return Some(format!("{name} is a predicate, and cannot also be bound"));
    }
    None
}

/// A name a definition owns cannot also be a bound variable: the macro would win.
fn shadowing(formula: &Formula, env: &Env) -> Option<String> {
    let mut found = None;
    walk_shadowing(formula, env, &mut found);
    found
}

fn walk_shadowing(formula: &Formula, env: &Env, found: &mut Option<String>) {
    if found.is_some() {
        return;
    }
    match formula {
        Formula::Atom(Atom::Eq(a, b))
        | Formula::Atom(Atom::Lt(a, b))
        | Formula::Atom(Atom::In(a, b)) => {
            walk_term(a, env, found);
            walk_term(b, env, found);
        }
        Formula::Atom(Atom::Call(_, args)) => {
            for arg in args {
                walk_term(arg, env, found);
            }
        }
        Formula::Atom(Atom::Falsum) => {}
        Formula::Not(inner) => walk_shadowing(inner, env, found),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            walk_shadowing(a, env, found);
            walk_shadowing(b, env, found);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            if found.is_none() {
                *found = claimed(env, &bind.var);
            }
            walk_term(&bind.set, env, found);
            walk_shadowing(&bind.body, env, found);
        }
    }
}

fn walk_term(term: &Term, env: &Env, found: &mut Option<String>) {
    match term {
        Term::Comprehend(bind) => {
            if found.is_none() {
                *found = claimed(env, &bind.var);
            }
            walk_term(&bind.set, env, found);
            walk_shadowing(&bind.body, env, found);
        }
        Term::Call(_, args) => {
            for arg in args {
                walk_term(arg, env, found);
            }
        }
        Term::Apply(_, args) => {
            for arg in args {
                walk_term(arg, env, found);
            }
        }
        Term::Add(a, b)
        | Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Union(a, b)
        | Term::Inter(a, b) => {
            walk_term(a, env, found);
            walk_term(b, env, found);
        }
        Term::Power(inner) => walk_term(inner, env, found),
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Empty => {}
    }
}

/// What a block opens with and where it must end: the two facts the enclosing step fixes.
struct Opening {
    scope: Scope,
    expectation: rules::Expectation,
    cited: Option<Formula>,
    conclusion: Formula,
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
                LemmaBody::Import(_) => {}
            }
        }
        Decl::Symbol(_) | Decl::Predicate(_) | Decl::Module(_) | Decl::Use(_) => {}
    }
}

fn jumps(proof: &Proof, named: &mut BTreeSet<Name>) -> BTreeSet<Name> {
    let mut cited = BTreeSet::new();
    for local in &proof.locals {
        collect_names(&Decl::Def(local.clone()), named);
    }
    for step in &proof.steps {
        collect_formula(&step.statement, named);
        match &step.justification {
            Justification::Rule { terms, .. } => {
                for term in terms {
                    collect_term(term, named);
                }
            }
            Justification::Cite {
                lemma, arguments, ..
            } => {
                cited.insert(lemma.clone());
                for argument in arguments {
                    match &argument.value {
                        Value::Term(term) => collect_term(term, named),
                        Value::Formula(formula) => collect_formula(formula, named),
                    }
                }
            }
            Justification::Block { blocks, .. } => {
                for block in blocks {
                    cited.extend(jumps(block, named));
                }
            }
        }
    }
    cited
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
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Empty => {}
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
