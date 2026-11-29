//! The rules that read a nested proof: what its opening line must state, and which rule states it.

use ast::{Formula, Name, Rule, Term};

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
