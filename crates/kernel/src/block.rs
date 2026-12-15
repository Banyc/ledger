//! The block contract: what a nested proof opens with, where it must end, and the scope its steps
//! see. Both backends read it, and neither derives a block's bind on its own, because a scope
//! derived twice would fix the sorts a certificate emits — the one mistake a kernel cannot catch.

use std::collections::BTreeMap;

use ast::{Atom, Formula, Name, Ref, Rule, Term};

use crate::env::Env;
use crate::sort::{Scope, Sort, Sorts};
use crate::subst::{Fresh, free_vars, substitute};

/// Where a block's assumption comes from, and whether its opening line cites a fact.
pub enum Expectation {
    FromStatement(Formula),
    Intro { var: Name, set: Term },
    Witness,
    OrCase { side: Side },
}

#[derive(Clone, Copy)]
pub enum Side {
    Left,
    Right,
}

/// What each nested proof of a block rule must open with, in the order they appear.
pub fn expectations(rule: Rule, statement: &Formula) -> Result<Vec<Expectation>, String> {
    Ok(match rule {
        Rule::ImplyIntro => {
            let Formula::Imply(antecedent, _) = statement else {
                return Err("imply_intro concludes an implication".to_owned());
            };
            vec![Expectation::FromStatement((**antecedent).clone())]
        }
        Rule::NotIntro => {
            let Formula::Not(core) = statement else {
                return Err("not_intro concludes a negation".to_owned());
            };
            vec![Expectation::FromStatement((**core).clone())]
        }
        Rule::AllIntro => {
            let Formula::All(bind) = statement else {
                return Err("all_intro concludes an `all` statement".to_owned());
            };
            vec![Expectation::Intro {
                var: bind.var.clone(),
                set: bind.set.clone(),
            }]
        }
        Rule::SomeElim => vec![Expectation::Witness],
        Rule::OrElim => vec![
            Expectation::OrCase { side: Side::Left },
            Expectation::OrCase { side: Side::Right },
        ],
        other => return Err(format!("{other} reads no nested proof")),
    })
}

/// What the block must end at.
pub fn conclusion(rule: Rule, statement: &Formula) -> Result<Formula, String> {
    Ok(match rule {
        Rule::ImplyIntro => {
            let Formula::Imply(_, consequent) = statement else {
                return Err("imply_intro concludes an implication".to_owned());
            };
            (**consequent).clone()
        }
        Rule::NotIntro => Formula::falsum(),
        Rule::AllIntro => {
            let Formula::All(bind) = statement else {
                return Err("all_intro concludes an `all` statement".to_owned());
            };
            (*bind.body).clone()
        }
        Rule::SomeElim | Rule::OrElim => statement.clone(),
        other => return Err(format!("{other} reads no nested proof")),
    })
}

impl Expectation {
    /// The rule that states this assumption.
    pub fn rule(&self) -> Rule {
        match self {
            Expectation::FromStatement(_) | Expectation::OrCase { .. } => Rule::Suppose,
            Expectation::Intro { .. } => Rule::Intro,
            Expectation::Witness => Rule::Witness,
        }
    }

    /// Whether the opening line names the fact it eliminates.
    pub fn cites(&self) -> bool {
        matches!(self, Expectation::Witness | Expectation::OrCase { .. })
    }
}

/// What a block opens with: the scope its steps see, and the fact its first line must state.
pub struct Opened {
    pub scope: Scope,
    pub assumption: Formula,
}

/// Derive what a block opens with, and bind its variable: the two arms of the replay that bind —
/// `Intro` at `element(set)` and `Witness` at `element(bind.set)` after `witness_name` — in one
/// place, so a second backend cannot derive a different scope.
pub fn open(
    expectation: &Expectation,
    cited: Option<&Formula>,
    conclusion: &Formula,
    opening: &Formula,
    scope: &Scope,
    env: &Env,
    sorts: &mut Sorts,
) -> Result<Opened, String> {
    let mut scope = scope.clone();
    let assumption = match expectation {
        Expectation::FromStatement(assumed) => assumed.clone(),
        Expectation::Intro { var, set } => {
            if let Some(reason) = claimed(env, var) {
                return Err(reason);
            }
            let set = env.normalize_term(set)?;
            let element = element(&set, &scope, env, sorts)?;
            scope.bind(var.clone(), element);
            Formula::Atom(Atom::In(Term::Var(var.clone()), set))
        }
        Expectation::Witness => {
            let Some(Formula::Some(bind)) = cited else {
                return Err("`witness` names a `some` fact, and this one is not".to_owned());
            };
            let name = witness_name(opening, &scope, env)?;
            if let Some(reason) = claimed(env, &name) {
                return Err(reason);
            }
            let element = element(&bind.set, &scope, env, sorts)?;
            scope.bind(name.clone(), element);
            if escapes(conclusion, std::slice::from_ref(&name)) {
                return Err(format!(
                    "the block concludes `{conclusion}`, which mentions the witness {name}"
                ));
            }
            let mut fresh = Fresh::default();
            let instance = substitute(&bind.body, &bind.var, &Term::Var(name.clone()), &mut fresh);
            Formula::And(
                Formula::Atom(Atom::In(Term::Var(name), bind.set.clone())).boxed(),
                instance.boxed(),
            )
        }
        Expectation::OrCase { side } => match cited {
            Some(Formula::Or(left, right)) => match side {
                Side::Left => (**left).clone(),
                Side::Right => (**right).clone(),
            },
            _ => {
                return Err("an `or_elim` branch names a `||` fact, and this one is not".to_owned());
            }
        },
    };
    Ok(Opened { scope, assumption })
}

/// The one name in the opening statement that the block introduces. A lemma's predicate parameter is
/// no value, so a statement that names one names no variable for a witness.
pub fn witness_name(statement: &Formula, scope: &Scope, env: &Env) -> Result<Name, String> {
    let named: Vec<Name> = free_vars(statement)
        .into_iter()
        .filter(|name| {
            scope.sort(name).is_none()
                && !env.declares(name)
                && env.parameter(name).is_none()
                && !env.is_symbol(name)
        })
        .collect();
    match named.as_slice() {
        [one] => Ok(one.clone()),
        _ => Err(format!(
            "`{statement}` must name exactly one fresh variable, and names {}",
            named.len()
        )),
    }
}

/// Names a statement cannot mention, used to keep a witness out of the conclusion.
pub fn escapes(formula: &Formula, names: &[String]) -> bool {
    let free = free_vars(formula);
    names.iter().any(|name| free.contains(name))
}

/// Why a declaration already owns a name, so a binder may not claim it.
pub fn claimed(env: &Env, name: &str) -> Option<String> {
    if env.defines(name) {
        return Some(format!(
            "{name} names a definition and cannot also be bound"
        ));
    }
    // A declared sort and its constructors are declarations too, and a binder of either would shadow
    // the sort a term is read at. A carrier is one of those, and its own reason says so.
    if env.is_carrier(name) {
        return Some(format!(
            "{name} is a declared carrier, and cannot also be bound"
        ));
    }
    if env.declares(name) {
        return Some(format!(
            "{name} names a declaration and cannot also be bound"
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

/// The element sort of a set term, for the variable a block binds.
fn element(set: &Term, scope: &Scope, env: &Env, sorts: &mut Sorts) -> Result<Sort, String> {
    let sort = crate::env::sort_of(set, scope, env, sorts, &mut crate::env::Quiet)?;
    sorts.as_set(&sort)
}

/// A statement a block can cite: what it states, how deep the scope was when it was stated, so a
/// citation under a binding that has taken one of its names is refused rather than read as a different
// variable, and the statement as the line wrote it, which a rule that reads a declaration reads.
#[derive(Clone)]
struct Stated {
    at: usize,
    formula: Formula,
    written: Formula,
}

/// A block's frame: the scope its statements are sorted in, every statement it has stated, the
/// step-number map, and `assumed`, the hypotheses its definitional equations are read under.
pub struct Frame {
    pub scope: Scope,
    steps: Vec<Formula>,
    assumed: Vec<Formula>,
    visible: BTreeMap<u32, Stated>,
}

impl Frame {
    /// A block's frame over the premises its declaration binds: each one as the elaboration writes it
    /// and as the line writes it.
    pub fn new(scope: Scope, visible: BTreeMap<u32, (Formula, Formula)>) -> Frame {
        let mut frame = Frame {
            scope,
            steps: Vec::new(),
            assumed: visible
                .values()
                .map(|(formula, _)| formula.clone())
                .collect(),
            visible: BTreeMap::new(),
        };
        for (number, (formula, written)) in visible {
            frame.see(number, formula, written);
        }
        frame
    }

    /// The statement a reference names, or why it names none, or why naming it here would read another
    /// variable: a name the statement left free, which a block has bound again since, denotes there what
    /// the citation cannot mean.
    pub fn fact(&self, reference: &Ref) -> Result<&Formula, String> {
        let number = match reference {
            Ref::Given(number) | Ref::Step(number) => number,
        };
        let stated = self
            .visible
            .get(number)
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        for name in free_vars(&stated.formula) {
            if self.scope.bound_at(&name).is_some_and(|at| at > stated.at) {
                return Err(format!(
                    "step {number} states `{}`, and the block that cites it binds {name} again",
                    stated.formula
                ));
            }
        }
        Ok(&stated.formula)
    }

    /// The statement the reference names as its own line wrote it: the form a rule that reads a
    /// declaration reads, since the elaboration has unfolded every constructor into what it means.
    pub fn written(&self, reference: &Ref) -> Result<&Formula, String> {
        let number = match reference {
            Ref::Given(number) | Ref::Step(number) => number,
        };
        let stated = self
            .visible
            .get(number)
            .ok_or_else(|| format!("step {number} is not in scope"))?;
        Ok(&stated.written)
    }

    /// The step numbers the frame holds, so an emitted step can name the hypotheses in scope.
    pub fn numbers(&self) -> Vec<u32> {
        self.visible.keys().copied().collect()
    }

    /// Record that a step states this, so a later step may cite it by number.
    pub fn see(&mut self, number: u32, statement: Formula, written: Formula) {
        let at = self.scope.depth();
        self.visible.insert(
            number,
            Stated {
                at,
                formula: statement,
                written,
            },
        );
    }

    /// Record that the block assumes this statement: a clause whose guard is a formula is decided by
    /// the hypotheses in force, and a block's opening line is one of them.
    pub fn supposes(&mut self, statement: Formula) {
        self.assumed.push(statement);
    }

    /// The hypotheses in force: the premises the declaration binds and the assumptions of the
    /// blocks around this step. A clause whose guard is a formula is decided by these, and a derived
    /// step's statement is no hypothesis, so a step that states an equation keeps its two sides.
    pub fn assumed(&self) -> &[Formula] {
        &self.assumed
    }

    /// Record that the block has reached this statement.
    pub fn hold(&mut self, statement: Formula) {
        self.steps.push(statement);
    }

    /// The statement the block has reached last, which is what it concludes if nothing follows.
    pub fn reached(&self) -> Option<&Formula> {
        self.steps.last()
    }

    /// A nested block's frame: its own scope, its opening line already stated, and every fact its
    /// enclosing frame held.
    pub fn branch(&self, scope: Scope, number: u32, opening: Formula, written: Formula) -> Frame {
        let mut assumed = self.assumed.clone();
        assumed.push(opening.clone());
        let mut frame = Frame {
            scope,
            steps: vec![opening.clone()],
            assumed,
            visible: self.visible.clone(),
        };
        frame.see(number, opening, written);
        frame
    }

    /// The scope a nested block's opening binds into, before `open` binds anything.
    pub fn outer(&self) -> &Scope {
        &self.scope
    }

    /// A nested block's frame, before its opening line is elaborated: its own scope, and every fact
    /// its enclosing frame held.
    pub fn fork(&self, scope: Scope) -> Frame {
        Frame {
            scope,
            steps: Vec::new(),
            assumed: self.assumed.clone(),
            visible: self.visible.clone(),
        }
    }
}
