use std::collections::{BTreeMap, BTreeSet};

use ast::{
    Atom, Bind, Body, Decl, Def, Formula, Justification, Lemma, Name, Proof, Ref, Rule, Step, Term,
    Value,
};

use crate::arith;
use crate::env::{Env, Signature, bind_params, sort_of, well_sorted};
use crate::site::{Refusal, Site};
use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, free_vars, replace_term, substitute, substitute_predicate};

/// Which declaration a report is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Def,
    Lemma,
}

/// One declaration, checked or refused.
pub struct Report {
    pub name: String,
    pub kind: Kind,
    pub result: Result<(), Refusal>,
}

/// Replay every declaration. A use site may come before what it uses: the order below is the
/// dependency order, and only a declaration that reaches itself is refused for the order.
pub fn check_file(declarations: &[Decl]) -> Vec<Report> {
    let mut checker = Checker {
        env: Env::default(),
        sorts: Sorts::default(),
    };
    let names: Vec<Name> = declarations.iter().map(declaration_name).collect();
    let known: BTreeMap<Name, usize> = names
        .iter()
        .enumerate()
        .map(|(index, name)| (name.clone(), index))
        .collect();

    let mut refused: Vec<Option<String>> = vec![None; declarations.len()];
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
        results[index] = Some(checker.declaration(&declarations[index], &site));
    }

    declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| Report {
            name: names[index].clone(),
            kind: match declaration {
                Decl::Def(_) => Kind::Def,
                Decl::Lemma(_) => Kind::Lemma,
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
        }
    }

    fn lemma(&mut self, lemma: &Lemma) -> Result<(), Refusal> {
        let site = Site {
            unit: lemma.name.clone(),
            path: Vec::new(),
        };
        for param in &lemma.params {
            if let ast::Param::Value(name) = param {
                self.owned(name, &site)?;
            }
        }
        let scope = bind_params(lemma, &mut self.sorts);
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
        let mut frame = Frame {
            scope,
            steps: Vec::new(),
            visible,
        };
        self.replay(&lemma.proof, &mut frame, &mut next, &site)?;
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

    /// A name a definition owns may not be bound by anything: the macro would win.
    fn owned(&self, name: &str, site: &Site) -> Result<(), Refusal> {
        if !self.env.defines(name) {
            return Ok(());
        }
        Err(Refusal {
            site: site.clone(),
            reason: format!("{name} names a definition and cannot also be bound"),
        })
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
        if let Some(name) = shadowing(formula, &self.env) {
            return Err(refused(format!(
                "{name} names a definition and cannot also be bound"
            )));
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

    fn plain_rule(
        &mut self,
        rule: Rule,
        refs: &[Ref],
        terms: &[Term],
        statement: &Formula,
        frame: &Frame,
    ) -> Result<(), String> {
        let atmosphere = |index: usize| {
            refs.get(index)
                .ok_or_else(|| format!("{rule} needs a reference at position {}", index + 1))
        };
        match rule {
            Rule::ZIn => match statement {
                Formula::Atom(Atom::In(_, set)) if *set == Term::Ints => Ok(()),
                _ => Err("z_in concludes `t in Z`".to_owned()),
            },
            Rule::Duality => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                let dual = dual_of(&fact)
                    .ok_or_else(|| format!("duality needs a quantified fact, not `{fact}`"))?;
                self.same(&dual, statement, "the dual of the cited fact")
            }
            Rule::EqSubst => {
                let equality = frame.fact(atmosphere(0)?)?.clone();
                let subject = frame.fact(atmosphere(1)?)?.clone();
                let Formula::Atom(Atom::Eq(left, right)) = equality else {
                    return Err(format!("eq_subst needs an equality, not `{equality}`"));
                };
                let mut fresh = Fresh::default();
                let forwards = replace_term(&subject, &left, &right, &mut fresh);
                let mut fresh = Fresh::default();
                let backwards = replace_term(&subject, &right, &left, &mut fresh);
                let replaced = if self.env.normalize(&forwards)? == *statement {
                    forwards
                } else {
                    backwards
                };
                self.same(
                    &replaced,
                    statement,
                    "the statement with the equal term replaced",
                )
            }
            Rule::Classical => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                let Formula::Not(inner) = &fact else {
                    return Err(format!("classical needs a double negation, not `{fact}`"));
                };
                let Formula::Not(core) = inner.as_ref() else {
                    return Err(format!("classical needs a double negation, not `{fact}`"));
                };
                self.same(core, statement, "the statement under two negations")
            }
            Rule::EmptyElim => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                let Formula::Atom(Atom::In(_, set)) = &fact else {
                    return Err(format!("empty_elim needs a membership, not `{fact}`"));
                };
                if *set != Term::Empty {
                    return Err(format!(
                        "empty_elim needs a membership in `{{}}`, not `{fact}`"
                    ));
                }
                self.same(&Formula::falsum(), statement, "false")
            }
            Rule::ComprehendIn => {
                let Formula::Atom(Atom::In(element, set)) = statement else {
                    return Err("comprehend_in concludes `t in {x in a: F}`".to_owned());
                };
                let Term::Comprehend(bind) = set else {
                    return Err(format!("comprehend_in needs a comprehension, not `{set}`"));
                };
                let inside = frame.fact(atmosphere(0)?)?.clone();
                self.same(
                    &Formula::Atom(Atom::In(element.clone(), bind.set.clone())),
                    &inside,
                    "the element is in the underlying set",
                )?;
                let mut fresh = Fresh::default();
                let condition = substitute(&bind.body, &bind.var, element, &mut fresh);
                self.same(
                    &condition,
                    &frame.fact(atmosphere(1)?)?.clone(),
                    "the condition",
                )
            }
            Rule::ComprehendOut => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                let Formula::Atom(Atom::In(element, set)) = fact else {
                    return Err(format!("comprehend_out needs `t in {{..}}`, not `{fact}`"));
                };
                let Term::Comprehend(bind) = &set else {
                    return Err(format!("comprehend_out needs a comprehension, not `{set}`"));
                };
                let mut fresh = Fresh::default();
                let condition = substitute(&bind.body, &bind.var, &element, &mut fresh);
                let both = Formula::And(
                    Formula::Atom(Atom::In(element, bind.set.clone())).boxed(),
                    condition.boxed(),
                );
                self.same(
                    &both,
                    statement,
                    "the underlying membership and the condition",
                )
            }
            Rule::Hypothesis => {
                let fact = frame.fact(atmosphere(0)?)?;
                self.same(fact, statement, "the cited fact")?;
                Ok(())
            }
            Rule::ModusPonens => {
                let first = frame.fact(atmosphere(0)?)?.clone();
                let second = frame.fact(atmosphere(1)?)?.clone();
                for (left, right) in [(&first, &second), (&second, &first)] {
                    if let Formula::Imply(antecedent, consequent) = left
                        && **antecedent == *right
                        && **consequent == *statement
                    {
                        return Ok(());
                    }
                }
                Err(format!(
                    "modus_ponens finds no `{statement}` in `{first}` and `{second}`"
                ))
            }
            Rule::AndIntro => {
                let left = frame.fact(atmosphere(0)?)?.clone();
                let right = frame.fact(atmosphere(1)?)?.clone();
                self.same(
                    &Formula::And(left.boxed(), right.boxed()),
                    statement,
                    "and_intro of the two cited facts",
                )
            }
            Rule::AndElimL => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                match fact {
                    Formula::And(left, _) => self.same(&left, statement, "the left side"),
                    other => Err(format!("and_elim_l needs a conjunction, not `{other}`")),
                }
            }
            Rule::AndElimR => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                match fact {
                    Formula::And(_, right) => self.same(&right, statement, "the right side"),
                    other => Err(format!("and_elim_r needs a conjunction, not `{other}`")),
                }
            }
            Rule::OrIntroL => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                match statement {
                    Formula::Or(left, _) => self.same(left, &fact, "the left side"),
                    _ => Err("or_intro_l needs an `||` statement".to_owned()),
                }
            }
            Rule::OrIntroR => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                match statement {
                    Formula::Or(_, right) => self.same(right, &fact, "the right side"),
                    _ => Err("or_intro_r needs an `||` statement".to_owned()),
                }
            }
            Rule::AllElim => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                let membership = frame.fact(atmosphere(1)?)?.clone();
                let witness = terms
                    .first()
                    .ok_or_else(|| "all_elim needs an instance in `[...]`".to_owned())?
                    .clone();
                let Formula::All(bind) = fact else {
                    return Err("all_elim needs an `all` fact".to_owned());
                };
                let needed = Formula::Atom(Atom::In(witness.clone(), bind.set.clone()));
                self.same(&needed, &membership, "the instance's membership")?;
                let mut fresh = Fresh::default();
                let instance = substitute(&bind.body, &bind.var, &witness, &mut fresh);
                self.same(&instance, statement, "the instance")
            }
            Rule::SomeIntro => {
                let Formula::Some(bind) = statement else {
                    return Err("some_intro needs a `some` statement".to_owned());
                };
                let witness = terms
                    .first()
                    .ok_or_else(|| "some_intro needs a witness in `[...]`".to_owned())?
                    .clone();
                let inside = frame.fact(atmosphere(0)?)?.clone();
                self.same(
                    &Formula::Atom(Atom::In(witness.clone(), bind.set.clone())),
                    &inside,
                    "the witness is in the set",
                )?;
                let fact = frame.fact(atmosphere(1)?)?.clone();
                let mut fresh = Fresh::default();
                let instance = substitute(&bind.body, &bind.var, &witness, &mut fresh);
                self.same(&instance, &fact, "the instance the witness satisfies")
            }
            Rule::NotElim => {
                let first = frame.fact(atmosphere(0)?)?.clone();
                let second = frame.fact(atmosphere(1)?)?.clone();
                let negated = |left: &Formula, right: &Formula| matches!(left, Formula::Not(inner) if **inner == *right);
                if !negated(&first, &second) && !negated(&second, &first) {
                    return Err(format!(
                        "not_elim needs a statement and its negation, not `{first}` and `{second}`"
                    ));
                }
                self.same(&Formula::falsum(), statement, "false")
            }
            Rule::ExFalso => {
                let fact = frame.fact(atmosphere(0)?)?.clone();
                self.same(&Formula::falsum(), &fact, "false")
            }
            Rule::EqRefl => match statement {
                Formula::Atom(Atom::Eq(left, right)) if left == right => Ok(()),
                _ => Err("eq_refl states `t = t` for one term `t`".to_owned()),
            },
            Rule::Arith => {
                let hypotheses = refs
                    .iter()
                    .map(|reference| frame.fact(reference).cloned())
                    .collect::<Result<Vec<_>, _>>()?;
                if arith::entails(&hypotheses, statement) {
                    Ok(())
                } else {
                    Err(format!(
                        "arith does not decide `{statement}` from {hypotheses_len} premise(s)",
                        hypotheses_len = hypotheses.len()
                    ))
                }
            }
            Rule::WellOrdering => {
                let set = terms
                    .first()
                    .ok_or_else(|| "well_ordering needs the set in `[...]`".to_owned())?
                    .clone();
                let set = self.env.normalize_term(&set)?;
                let inhabitant = frame.fact(atmosphere(0)?)?.clone();
                let Formula::Atom(Atom::In(_, inside)) = &inhabitant else {
                    return Err(format!(
                        "well_ordering needs an element of `{set}`, not `{inhabitant}`"
                    ));
                };
                if *inside != set {
                    return Err(format!(
                        "well_ordering takes an element of `{set}` and this one is in `{inside}`"
                    ));
                }
                let bounded = frame.fact(atmosphere(1)?)?.clone();
                let Formula::All(inside) = &bounded else {
                    return Err(format!(
                        "well_ordering needs `all v in {set}: 0 < v || 0 = v`, not `{bounded}`"
                    ));
                };
                if inside.set != set {
                    return Err(format!(
                        "well_ordering bounds `{set}` and the premise ranges over `{}`",
                        inside.set
                    ));
                }
                let own = Term::Var(inside.var.clone());
                let zero = Term::Int(0);
                let floor = Formula::Or(
                    Formula::Atom(Atom::Lt(zero.clone(), own.clone())).boxed(),
                    Formula::Atom(Atom::Eq(zero, own)).boxed(),
                );
                self.same(&floor, &inside.body, "the set inside Z>=0")?;
                let Formula::Some(least) = statement else {
                    return Err(format!(
                        "well_ordering concludes `some m in {set}: …`, not `{statement}`"
                    ));
                };
                if least.set != set {
                    return Err(format!(
                        "well_ordering concludes over `{set}` and states `{}`",
                        least.set
                    ));
                }
                let Formula::All(floor) = least.body.as_ref() else {
                    return Err(format!(
                        "well_ordering concludes a least element, and `{statement}` is not one"
                    ));
                };
                if floor.set != set {
                    return Err(format!(
                        "well_ordering compares inside `{set}` and states `{}`",
                        floor.set
                    ));
                }
                let bound = Term::Var(least.var.clone());
                let other = Term::Var(floor.var.clone());
                let comparison = Formula::Or(
                    Formula::Atom(Atom::Lt(bound.clone(), other.clone())).boxed(),
                    Formula::Atom(Atom::Eq(bound, other)).boxed(),
                );
                self.same(&comparison, &floor.body, "the least element's comparison")
            }
            Rule::ImplyIntro | Rule::NotIntro | Rule::AllIntro | Rule::SomeElim | Rule::OrElim => {
                Err(format!("{rule} reads a nested proof"))
            }
            Rule::Suppose | Rule::Intro | Rule::Witness => {
                Err(format!("{rule} opens a block, and no block is here"))
            }
            Rule::SetExt => {
                let first = frame.fact(atmosphere(0)?)?.clone();
                let second = frame.fact(atmosphere(1)?)?.clone();
                let (Formula::All(left), Formula::All(right)) = (&first, &second) else {
                    return Err(format!(
                        "set_ext needs two `all` facts, not `{first}` and `{second}`"
                    ));
                };
                let mut fresh = Fresh::default();
                let renamed = substitute(
                    &right.body,
                    &right.var,
                    &Term::Var(left.var.clone()),
                    &mut fresh,
                );
                let inside =
                    Formula::Atom(Atom::In(Term::Var(left.var.clone()), right.set.clone()));
                self.same(&inside, &left.body, "membership in the second set")?;
                let outside =
                    Formula::Atom(Atom::In(Term::Var(left.var.clone()), left.set.clone()));
                self.same(&renamed, &outside, "membership in the first set")?;
                let equality = Formula::Atom(Atom::Eq(left.set.clone(), right.set.clone()));
                self.same(statement, &equality, "the equality of the two sets")
            }
        }
    }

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
                    "{rule} takes nothing but a block, and this line names {} fact(s)",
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
        match rule {
            Rule::ImplyIntro => {
                let [block] = blocks else {
                    return Err(refused("imply_intro reads one nested proof".to_owned()));
                };
                let Formula::Imply(antecedent, consequent) = statement else {
                    return Err(refused("imply_intro concludes an implication".to_owned()));
                };
                self.nested(
                    block,
                    frame,
                    Opening {
                        scope: frame.scope.clone(),
                        expectation: Expectation::FromStatement((**antecedent).clone()),
                        cited: None,
                        conclusion: (**consequent).clone(),
                    },
                    next,
                    site,
                )
            }
            Rule::NotIntro => {
                let [block] = blocks else {
                    return Err(refused("not_intro reads one nested proof".to_owned()));
                };
                let Formula::Not(core) = statement else {
                    return Err(refused("not_intro concludes a negation".to_owned()));
                };
                self.nested(
                    block,
                    frame,
                    Opening {
                        scope: frame.scope.clone(),
                        expectation: Expectation::FromStatement((**core).clone()),
                        cited: None,
                        conclusion: Formula::falsum(),
                    },
                    next,
                    site,
                )
            }
            Rule::AllIntro => {
                let [block] = blocks else {
                    return Err(refused("all_intro reads one nested proof".to_owned()));
                };
                let Formula::All(bind) = statement else {
                    return Err(refused("all_intro concludes an `all` statement".to_owned()));
                };
                let set = self.env.normalize_term(&bind.set).map_err(refused)?;
                let element = self.element(&set, &frame.scope, site)?;
                let mut child = frame.scope.clone();
                child.bind(bind.var.clone(), element);
                self.nested(
                    block,
                    frame,
                    Opening {
                        scope: child,
                        expectation: Expectation::Intro {
                            var: bind.var.clone(),
                            set,
                        },
                        cited: None,
                        conclusion: (*bind.body).clone(),
                    },
                    next,
                    site,
                )
            }
            Rule::SomeElim => {
                let [block] = blocks else {
                    return Err(refused("some_elim reads one nested proof".to_owned()));
                };
                self.nested(
                    block,
                    frame,
                    Opening {
                        scope: frame.scope.clone(),
                        expectation: Expectation::Witness,
                        cited: cited.clone(),
                        conclusion: statement.clone(),
                    },
                    next,
                    site,
                )
            }
            Rule::OrElim => {
                let [left, right] = blocks else {
                    return Err(refused("or_elim reads two nested proofs".to_owned()));
                };
                for (block, side) in [(left, Side::Left), (right, Side::Right)] {
                    self.nested(
                        block,
                        frame,
                        Opening {
                            scope: frame.scope.clone(),
                            expectation: Expectation::OrCase { side },
                            cited: cited.clone(),
                            conclusion: statement.clone(),
                        },
                        next,
                        site,
                    )?;
                }
                Ok(())
            }
            other => Err(refused(format!("{other} reads no nested proof"))),
        }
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
            (Expectation::Witness, Some(Formula::Some(bind))) => {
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
            (Expectation::Witness, _) => {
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
            (Expectation::FromStatement(assumed), _, _) => assumed.clone(),
            (Expectation::Intro { var, set }, _, _) => {
                Formula::Atom(Atom::In(Term::Var(var.clone()), set.clone()))
            }
            (Expectation::Witness, Some((name, var, set, body)), _) => {
                let mut fresh = Fresh::default();
                let instance = substitute(body, var, &Term::Var(name.clone()), &mut fresh);
                Formula::And(
                    Formula::Atom(Atom::In(Term::Var(name.clone()), set.clone())).boxed(),
                    instance.boxed(),
                )
            }
            (Expectation::Witness, None, _) => {
                return Err(refused("the block names no witness".to_owned()));
            }
            (Expectation::OrCase { side }, _, Some(Formula::Or(left, right))) => match side {
                Side::Left => (**left).clone(),
                Side::Right => (**right).clone(),
            },
            (Expectation::OrCase { .. }, _, _) => {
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
            mut given,
            mut prove,
            params,
        } = signature;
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
            let mut fresh = Fresh::default();
            let value = match (&argument.value, param) {
                (
                    ast::Value::Formula(Formula::Atom(Atom::Call(bare, args))),
                    ast::Param::Value(_),
                ) if args.is_empty() => ast::Value::Term(Term::Var(bare.clone())),
                (value, _) => value.clone(),
            };
            match (param, &value) {
                (ast::Param::Value(name), ast::Value::Term(term)) => {
                    given = given
                        .iter()
                        .map(|formula| substitute(formula, name, term, &mut fresh))
                        .collect();
                    prove = substitute(&prove, name, term, &mut fresh);
                }
                (ast::Param::Predicate { name, arity }, ast::Value::Formula(body)) => {
                    if *arity != 1 {
                        return Err(refused(format!(
                            "{lemma}: only a one-argument predicate can be instantiated"
                        )));
                    }
                    given = given
                        .iter()
                        .map(|formula| substitute_predicate(formula, name, body, &mut fresh))
                        .collect::<Result<_, _>>()
                        .map_err(refused)?;
                    prove =
                        substitute_predicate(&prove, name, body, &mut fresh).map_err(refused)?;
                }
                _ => return Err(refused(format!("{} has the wrong kind", argument.param))),
            }
        }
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

/// Names a statement cannot mention, used to keep a witness out of the conclusion.
pub fn escapes(formula: &Formula, names: &[String]) -> bool {
    let free = free_vars(formula);
    names.iter().any(|name| free.contains(name))
}

fn declaration_name(declaration: &Decl) -> String {
    match declaration {
        Decl::Def(def) => def.name.clone(),
        Decl::Lemma(lemma) => lemma.name.clone(),
    }
}

/// The other witness of a quantifier: `!(all x in a: F)` is `some x in a: !F` and back.
fn dual_of(formula: &Formula) -> Option<Formula> {
    let negated = |bind: &Bind| Bind {
        var: bind.var.clone(),
        set: bind.set.clone(),
        body: Formula::Not(bind.body.clone()).boxed(),
    };
    match formula {
        Formula::Not(inner) => match inner.as_ref() {
            Formula::All(bind) => Some(Formula::Some(negated(bind))),
            Formula::Some(bind) => Some(Formula::All(negated(bind))),
            _ => None,
        },
        Formula::All(bind) => Some(Formula::Not(Formula::Some(negated(bind)).boxed())),
        Formula::Some(bind) => Some(Formula::Not(Formula::All(negated(bind)).boxed())),
        _ => None,
    }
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
            if env.defines(&bind.var) {
                *found = Some(bind.var.clone());
            }
            walk_term(&bind.set, env, found);
            walk_shadowing(&bind.body, env, found);
        }
    }
}

fn walk_term(term: &Term, env: &Env, found: &mut Option<String>) {
    match term {
        Term::Comprehend(bind) => {
            if env.defines(&bind.var) {
                *found = Some(bind.var.clone());
            }
            walk_term(&bind.set, env, found);
            walk_shadowing(&bind.body, env, found);
        }
        Term::Call(_, args) => {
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
        Term::Var(_) | Term::Int(_) | Term::Ints | Term::Empty => {}
    }
}

/// What a block opens with and where it must end: the two facts the enclosing step fixes.
struct Opening {
    scope: Scope,
    expectation: Expectation,
    cited: Option<Formula>,
    conclusion: Formula,
}

/// Where a block's assumption comes from, and whether its opening line cites a fact.
enum Expectation {
    FromStatement(Formula),
    Intro { var: Name, set: Term },
    Witness,
    OrCase { side: Side },
}

enum Side {
    Left,
    Right,
}

impl Expectation {
    fn rule(&self) -> Rule {
        match self {
            Expectation::FromStatement(_) | Expectation::OrCase { .. } => Rule::Suppose,
            Expectation::Intro { .. } => Rule::Intro,
            Expectation::Witness => Rule::Witness,
        }
    }

    /// Whether the opening line names the fact it eliminates.
    fn cites(&self) -> bool {
        matches!(self, Expectation::Witness | Expectation::OrCase { .. })
    }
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
            let cited = jumps(&lemma.proof, named);
            named.extend(cited);
        }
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
        Term::Int(_) | Term::Ints | Term::Empty => {}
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
