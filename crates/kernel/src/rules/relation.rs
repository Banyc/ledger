//! `relation_induction`: the elimination form of an inductively defined relation. The conclusion
//! states the motive at the relation's own tuple and one given per clause states that clause with
//! each recursive premise replaced by the motive, which is the recursor Lean checks as `rec`.

use ast::{Atom, Formula, Term};

use super::{Facts, same, same_term};

pub fn relation_induction(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    let written = facts.stated()?;
    let mut held = written;
    let mut columns: Vec<Term> = Vec::new();
    let mut sets: Vec<Term> = Vec::new();
    while let Formula::All(bind) = held {
        columns.push(Term::Var(bind.var.clone()));
        sets.push(bind.set.clone());
        held = &bind.body;
    }
    let Formula::Imply(premise, motive) = held else {
        return Err(format!(
            "relation_induction concludes `<relation>(…) => P` under one `all` per column, and this \
             line concludes `{written}`"
        ));
    };
    let Formula::Atom(Atom::Call(name, args)) = premise.as_ref() else {
        return Err(format!(
            "relation_induction eliminates a relation, and `{premise}` is no application of one"
        ));
    };
    let Some(shape) = facts.relation(name) else {
        return Err(format!(
            "{name} is no declared relation, so `{premise}` is no statement a principle eliminates"
        ));
    };
    let Some(clauses) = facts.relation_clauses(name) else {
        return Err(format!("{name} declares no clause"));
    };
    let (predicates, sorts) = (shape.predicates, shape.columns);
    if columns.len() != sorts.len() {
        return Err(format!(
            "{name} states {} column(s), so relation_induction concludes under {} `all`(s), and this \
             line concludes under {}",
            sorts.len(),
            sorts.len(),
            columns.len()
        ));
    }
    if args.len() != predicates.len() + sorts.len() {
        return Err(format!(
            "{name} takes {} argument(s), and `{premise}` supplies {}",
            predicates.len() + sorts.len(),
            args.len()
        ));
    }
    let premises = facts.premises();
    if premises.len() != clauses {
        return Err(format!(
            "{name} declares {clauses} clause(s), so its elimination reads one given each, and this \
             line cites {}",
            premises.len()
        ));
    }
    // The premise's columns are the conclusion's own variables, in the order the `all`s bind them:
    // the motive is stated at exactly the tuple the relation is eliminated at.
    for (index, (column, (_, sort))) in columns.iter().zip(sorts).enumerate() {
        let argument = &args[predicates.len() + index];
        if *argument != *column {
            return Err(format!(
                "{name} is eliminated at `{premise}`, and its column {index} is `{argument}` where \
                 the conclusion binds `{column}`"
            ));
        }
        let set = ast::sort::constant(sort);
        same_term(
            facts,
            &set,
            &sets[index],
            &format!("{name}'s column {}", index + 1),
        )?;
    }
    for (index, premise) in premises.iter().enumerate() {
        let expected = facts.relation_step(name, index, motive, &columns)?;
        same(
            facts,
            &expected,
            premise,
            &format!("the given for {name}'s clause {index}"),
        )?;
    }
    Ok(())
}
