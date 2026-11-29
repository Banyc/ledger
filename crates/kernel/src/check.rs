use ast::{Atom, Bind, Term};
use ast::{Block, Decl, Formula, Justification, Lemma, Opening, Proof, Ref, Rule, Step};

use crate::arith;
use crate::env::{Env, Signature, bind_params, sort_of, well_sorted};
use crate::site::{Refusal, Site};
use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, free_vars, substitute, substitute_predicate};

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

/// Replay every declaration in order. A declaration may cite only what came before it.
pub fn check_file(declarations: &[Decl]) -> Vec<Report> {
    let mut checker = Checker {
        env: Env::default(),
        sorts: Sorts::default(),
    };
    let mut reports = Vec::new();
    for declaration in declarations {
        let (name, kind) = match declaration {
            Decl::Def(def) => (def.name.clone(), Kind::Def),
            Decl::Lemma(lemma) => (lemma.name.clone(), Kind::Lemma),
        };
        let result = checker.declaration(declaration);
        reports.push(Report { name, kind, result });
    }
    reports
}

struct Frame {
    scope: Scope,
    steps: Vec<Formula>,
    outer: Vec<Formula>,
    assumed: Vec<Formula>,
}

impl Frame {
    fn fact(&self, reference: &Ref) -> Result<&Formula, String> {
        match reference {
            Ref::Given(number) => self
                .outer
                .get(*number as usize - 1)
                .ok_or_else(|| format!("given {number} is not in scope")),
            Ref::Assumed(number) => self
                .assumed
                .get(*number as usize - 1)
                .ok_or_else(|| format!("assumption {number} is not in scope")),
            Ref::Step(number) => self
                .steps
                .get(*number as usize - 1)
                .ok_or_else(|| format!("step {number} is not in scope yet")),
        }
    }
}

struct Checker {
    env: Env,
    sorts: Sorts,
}

impl Checker {
    fn declaration(&mut self, declaration: &Decl) -> Result<(), Refusal> {
        let checked = self.check(declaration)?;
        let site = Site {
            unit: checked,
            path: Vec::new(),
        };
        self.env
            .declare(declaration)
            .map_err(|reason| Refusal { site, reason })
    }

    fn check(&mut self, declaration: &Decl) -> Result<String, Refusal> {
        match declaration {
            Decl::Def(def) => {
                let site = Site {
                    unit: def.name.clone(),
                    path: Vec::new(),
                };
                self.env.normalize(&def.body).map_err(|reason| Refusal {
                    site: site.clone(),
                    reason,
                })?;
                let mut scope = Scope::default();
                for param in &def.params {
                    if let ast::Param::Value(name) = param {
                        let sort = self.sorts.fresh();
                        scope.bind(name.clone(), sort);
                    }
                }
                well_sorted(&def.body, &scope, &self.env, &mut self.sorts)
                    .map_err(|reason| Refusal { site, reason })?;
                Ok(declaration_name(declaration))
            }
            Decl::Lemma(lemma) => {
                self.lemma(lemma)?;
                Ok(declaration_name(declaration))
            }
        }
    }

    fn lemma(&mut self, lemma: &Lemma) -> Result<(), Refusal> {
        let site = Site {
            unit: lemma.name.clone(),
            path: Vec::new(),
        };
        let scope = bind_params(lemma, &mut self.sorts);
        let mut outer = Vec::new();
        for given in &lemma.given {
            let formula = self.statement(&given.formula, &scope, &site)?;
            outer.push(formula);
        }
        let goal = self.statement(&lemma.prove, &scope, &site)?;
        let mut frame = Frame {
            scope,
            steps: Vec::new(),
            outer,
            assumed: Vec::new(),
        };
        self.replay(&lemma.proof, &mut frame, &site)?;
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
        let normalized = self.env.normalize(formula).map_err(refused)?;
        well_sorted(&normalized, scope, &self.env, &mut self.sorts).map_err(refused)?;
        Ok(normalized)
    }

    fn replay(&mut self, proof: &Proof, frame: &mut Frame, site: &Site) -> Result<(), Refusal> {
        for step in &proof.steps {
            let here = Site {
                unit: site.unit.clone(),
                path: {
                    let mut path = site.path.clone();
                    path.push(step.number);
                    path
                },
            };
            let count = frame.steps.len() as u32;
            if step.number != count + 1 {
                return Err(Refusal {
                    site: here,
                    reason: format!("step {count} comes before step {}", step.number),
                });
            }
            let statement = self.statement(&step.statement, &frame.scope, &here)?;
            self.justify(step, &statement, frame, &here)?;
            frame.steps.push(statement);
        }
        Ok(())
    }

    fn justify(
        &mut self,
        step: &Step,
        statement: &Formula,
        frame: &Frame,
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
            Justification::Block { rule, refs, blocks } => {
                self.block_rule(*rule, refs, blocks, statement, frame, site)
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
                let fact = frame.fact(atmosphere(0)?)?.clone();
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
                if arith::valid(statement) {
                    Ok(())
                } else {
                    Err(format!(
                        "arith does not decide `{statement}`: the difference must cancel to a constant"
                    ))
                }
            }
            Rule::WellOrdering => {
                let set = terms
                    .first()
                    .ok_or_else(|| "well_ordering needs the set in `[...]`".to_owned())?
                    .clone();
                let empty = Formula::Atom(Atom::Eq(set.clone(), Term::Empty));
                let fact = frame.fact(atmosphere(0)?)?.clone();
                self.same(&Formula::Not(empty.boxed()), &fact, "the set is nonempty")?;
                let bound = "m".to_owned();
                let other = "n".to_owned();
                let least = Formula::All(Bind {
                    var: other.clone(),
                    set: set.clone(),
                    body: Formula::Or(
                        Formula::Atom(Atom::Lt(Term::Var(bound.clone()), Term::Var(other.clone())))
                            .boxed(),
                        Formula::Atom(Atom::Eq(Term::Var(bound.clone()), Term::Var(other))).boxed(),
                    )
                    .boxed(),
                });
                self.same(
                    &Formula::Some(Bind {
                        var: bound,
                        set,
                        body: least.boxed(),
                    }),
                    statement,
                    "the least element",
                )
            }
            Rule::ImplyIntro | Rule::NotIntro | Rule::AllIntro | Rule::SomeElim | Rule::OrElim => {
                Err(format!("{rule} reads a nested proof"))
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
        refs: &[Ref],
        blocks: &[Block],
        statement: &Formula,
        frame: &Frame,
        site: &Site,
    ) -> Result<(), Refusal> {
        let refused = |reason: String| Refusal {
            site: site.clone(),
            reason,
        };
        match rule {
            Rule::ImplyIntro => {
                let [block] = blocks else {
                    return Err(refused("imply_intro reads one nested proof".to_owned()));
                };
                let Opening::Suppose(assumed) = &block.opening else {
                    return Err(refused("imply_intro opens with `suppose`".to_owned()));
                };
                let assumed = self.statement(assumed, &frame.scope, site)?;
                let reached = self.nested(
                    block,
                    frame,
                    frame.scope.clone(),
                    vec![assumed.clone()],
                    site,
                )?;
                self.same(
                    &Formula::Imply(assumed.boxed(), reached.boxed()),
                    statement,
                    "the implication",
                )
                .map_err(refused)
            }
            Rule::NotIntro => {
                let [block] = blocks else {
                    return Err(refused("not_intro reads one nested proof".to_owned()));
                };
                let Opening::Suppose(assumed) = &block.opening else {
                    return Err(refused("not_intro opens with `suppose`".to_owned()));
                };
                let assumed = self.statement(assumed, &frame.scope, site)?;
                let reached = self.nested(
                    block,
                    frame,
                    frame.scope.clone(),
                    vec![assumed.clone()],
                    site,
                )?;
                self.same(
                    &Formula::falsum(),
                    &reached,
                    "false at the end of the block",
                )
                .map_err(refused)?;
                self.same(&Formula::Not(assumed.boxed()), statement, "the negation")
                    .map_err(refused)
            }
            Rule::AllIntro => {
                let [block] = blocks else {
                    return Err(refused("all_intro reads one nested proof".to_owned()));
                };
                let Opening::Intro { var, set } = &block.opening else {
                    return Err(refused(
                        "all_intro opens with `intro <x> in <set>`".to_owned(),
                    ));
                };
                let Formula::All(bind) = statement else {
                    return Err(refused("all_intro concludes an `all` statement".to_owned()));
                };
                if bind.var != *var || bind.set != *set {
                    return Err(refused(format!(
                        "all_intro introduces `{var} in {set}` and states `{bind}`"
                    )));
                }
                let element = self.element(set, &frame.scope, site)?;
                let mut child = frame.scope.clone();
                child.bind(var.clone(), element);
                let membership = Formula::Atom(Atom::In(Term::Var(var.clone()), set.clone()));
                let reached = self.nested(block, frame, child, vec![membership], site)?;
                self.same(&reached, &bind.body, "the body at the introduced variable")
                    .map_err(refused)
            }
            Rule::SomeElim => {
                let [block] = blocks else {
                    return Err(refused("some_elim reads one nested proof".to_owned()));
                };
                let Opening::Witness { var, set, from } = &block.opening else {
                    return Err(refused(
                        "some_elim opens with `witness <x> in <set> from <ref>`".to_owned(),
                    ));
                };
                let reference = refs.first().ok_or_else(|| {
                    refused("some_elim cites the `some` fact in `(...)`".to_owned())
                })?;
                if reference != from {
                    return Err(refused(
                        "some_elim's opening must name the reference it cites".to_owned(),
                    ));
                }
                let Formula::Some(bind) = frame.fact(reference).map_err(refused)?.clone() else {
                    return Err(refused("some_elim needs a `some` fact".to_owned()));
                };
                if bind.var != *var || bind.set != *set {
                    return Err(refused(format!(
                        "some_elim introduces `{var} in {set}` and the fact binds `{bind}`"
                    )));
                }
                let element = self.element(set, &frame.scope, site)?;
                let mut child = frame.scope.clone();
                child.bind(var.clone(), element);
                let reached = self.nested(block, frame, child, vec![(*bind.body).clone()], site)?;
                if escapes(statement, std::slice::from_ref(var)) {
                    return Err(refused(format!(
                        "the goal `{statement}` mentions the witness {var}"
                    )));
                }
                self.same(&reached, statement, "the goal").map_err(refused)
            }
            Rule::OrElim => {
                let [left, right] = blocks else {
                    return Err(refused("or_elim reads two nested proofs".to_owned()));
                };
                let reference = refs
                    .first()
                    .ok_or_else(|| refused("or_elim cites the `||` fact in `(...)`".to_owned()))?;
                let Formula::Or(first, second) = frame.fact(reference).map_err(refused)?.clone()
                else {
                    return Err(refused("or_elim needs a `||` fact".to_owned()));
                };
                for (block, side) in [(left, first), (right, second)] {
                    let Opening::Suppose(assumed) = &block.opening else {
                        return Err(refused(
                            "each or_elim block opens with `suppose`".to_owned(),
                        ));
                    };
                    let assumed = self.statement(assumed, &frame.scope, site)?;
                    self.same(&assumed, &side, "the case's assumption")
                        .map_err(refused)?;
                    let reached =
                        self.nested(block, frame, frame.scope.clone(), vec![assumed], site)?;
                    self.same(&reached, statement, "the goal in this case")
                        .map_err(refused)?;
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

    /// Replay a block and return what its last step reached.
    fn nested(
        &mut self,
        block: &Block,
        frame: &Frame,
        scope: Scope,
        extra: Vec<Formula>,
        site: &Site,
    ) -> Result<Formula, Refusal> {
        let mut outer = frame.outer.clone();
        outer.extend(frame.steps.clone());
        let mut assumed = extra;
        assumed.extend(frame.assumed.clone());
        let mut child = Frame {
            scope,
            steps: Vec::new(),
            outer,
            assumed,
        };
        self.replay(&block.proof, &mut child, site)?;
        child.steps.last().cloned().ok_or_else(|| Refusal {
            site: site.clone(),
            reason: "the nested proof has no steps".to_owned(),
        })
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
            match (param, &argument.value) {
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
