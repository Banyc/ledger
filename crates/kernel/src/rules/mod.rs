//! One function per rule: each reads premises and terms the replay has already unfolded, and nothing
//! else, so what a rule cannot see it cannot depend on.

mod arithmetic;
mod connectives;
mod equality;
mod order;
mod quantifiers;
mod sequence;
mod sets;
mod structure;

use ast::{Argument, Formula, Rule, Term, Value};

/// The statements a rule reads, in the order its citation names them, the terms it carries, and the
/// schema arguments it supplies.
pub struct Facts<'a> {
    rule: Rule,
    refs: &'a [Formula],
    terms: &'a [Term],
    arguments: &'a [Argument],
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

    pub fn premises(&self) -> &[Formula] {
        self.refs
    }

    /// The statement the one schema parameter `name` is supplied, which must be a formula.
    pub fn predicate(&self, name: &str) -> Result<&Formula, String> {
        let [argument] = self.arguments else {
            return Err(format!(
                "{} takes one argument, and this line supplies {}",
                self.rule,
                self.arguments.len()
            ));
        };
        if argument.param != name {
            return Err(format!(
                "{} has no parameter {}, and this line supplies {}",
                self.rule, name, argument.param
            ));
        }
        let Value::Formula(formula) = &argument.value else {
            return Err(format!("{} takes a statement for {name}", self.rule));
        };
        Ok(formula)
    }
}

/// The refusal for a rule that reads no schema argument, which is every rule but `seq_induction`.
pub fn arguments_refused(rule: Rule, count: usize) -> String {
    format!("{rule} takes no schema argument, and this line supplies {count}")
}

/// Whether the statement follows from the premises, under the named rule.
pub fn check(
    rule: Rule,
    refs: &[Formula],
    terms: &[Term],
    arguments: &[Argument],
    statement: &Formula,
) -> Result<(), String> {
    let facts = Facts {
        rule,
        refs,
        terms,
        arguments,
    };
    if !arguments.is_empty() && !rule.takes_arguments() {
        return Err(arguments_refused(rule, arguments.len()));
    }
    match rule {
        Rule::Hypothesis => structure::hypothesis(&facts, statement),
        Rule::Duality => structure::duality(&facts, statement),
        Rule::Classical => structure::classical(&facts, statement),
        Rule::ExFalso => structure::ex_falso(&facts, statement),
        Rule::ModusPonens => connectives::modus_ponens(&facts, statement),
        Rule::AndIntro => connectives::and_intro(&facts, statement),
        Rule::AndElimL => connectives::and_elim_l(&facts, statement),
        Rule::AndElimR => connectives::and_elim_r(&facts, statement),
        Rule::OrIntroL => connectives::or_intro_l(&facts, statement),
        Rule::OrIntroR => connectives::or_intro_r(&facts, statement),
        Rule::NotElim => connectives::not_elim(&facts, statement),
        Rule::AllElim => quantifiers::all_elim(&facts, statement),
        Rule::SomeIntro => quantifiers::some_intro(&facts, statement),
        Rule::EqRefl => equality::eq_refl(&facts, statement),
        Rule::EqSubst => equality::eq_subst(&facts, statement),
        Rule::SetExt => equality::set_ext(&facts, statement),
        Rule::ComprehendIn => sets::comprehend_in(&facts, statement),
        Rule::ComprehendOut => sets::comprehend_out(&facts, statement),
        Rule::EmptyElim => sets::empty_elim(&facts, statement),
        Rule::ZIn => sets::z_in(&facts, statement),
        Rule::Arith => arithmetic::arith(&facts, statement),
        Rule::RatArith => arithmetic::rat_arith(&facts, statement),
        Rule::Ring => arithmetic::ring(&facts, statement),
        Rule::WellOrdering => order::well_ordering(&facts, statement),
        Rule::SeqInduction => sequence::seq_induction(&facts, statement),
        Rule::ImplyIntro | Rule::NotIntro | Rule::AllIntro | Rule::SomeElim | Rule::OrElim => {
            Err(format!("{rule} reads a nested proof"))
        }
        Rule::Suppose | Rule::Intro | Rule::Witness => {
            Err(format!("{rule} opens a block, and no block is here"))
        }
    }
}

/// The one message shape: what the rule built, and what the step says. A rule builds its instance
/// by substitution, and the replay normalizes the statement before the rule reads it, so both sides
/// are reduced by the sequence laws here rather than compared as terms.
pub fn same(left: &Formula, right: &Formula, what: &str) -> Result<(), String> {
    let left = crate::reduce::formula(left);
    let right = crate::reduce::formula(right);
    if left == right {
        return Ok(());
    }
    Err(format!("{what} is `{left}`, and the step says `{right}`"))
}
