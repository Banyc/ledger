//! `relation_induction` eliminates a declared relation's least fixed point, and
//! `well_founded_induction` is the dual of a recursion that descends on a stated one: each reads a
//! declaration the kernel checked, and nothing Lean does not.

use ast::{Atom, Bind, Formula, SortName, Term};

use super::{Facts, same, same_term};

/// `well_founded_induction`: induction on a stated well-founded relation. `R` and `W` are the names a
/// recursion's `decreasing R well-founded by W` cites, read by the same check, and the emitted proof
/// is Lean's `WellFounded.induction` at the bridge that same check produces.
pub fn well_founded_induction(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let names = facts.names()?;
    let wanted = |param: &str| {
        names.get(param).cloned().ok_or_else(|| {
            format!(
                "well_founded_induction reads the relation and its well-foundedness from `R` and \
                 `W`, and this line supplies no `{param}`"
            )
        })
    };
    let relation = wanted("R")?;
    let well_founded = wanted("W")?;
    if names.len() != 2 {
        return Err(format!(
            "well_founded_induction takes `R` and `W`, and this line supplies {} argument(s)",
            names.len()
        ));
    }
    let subject = format!("well_founded_induction on `{relation}` citing `{well_founded}`");
    let sort = crate::function::check_well_founded(
        &subject,
        &relation,
        &well_founded,
        facts.environment(),
    )?;
    let Formula::All(bind) = statement else {
        return Err(format!(
            "well_founded_induction concludes `all x in S: P(x)` over `{relation}`'s carrier, and \
             this line concludes `{statement}`"
        ));
    };
    let carrier = crate::function::sort_set(&sort);
    same_term(
        facts,
        &carrier,
        &bind.set,
        &format!("`{relation}`'s carrier"),
    )?;
    let premises = facts.premises();
    let [step] = premises else {
        return Err(format!(
            "well_founded_induction reads the induction step, and this line cites {} premise(s)",
            premises.len()
        ));
    };
    let below = format!("{}#wf", bind.var);
    let at_below = crate::subst::substitute(
        &bind.body,
        &bind.var,
        &Term::Var(below.clone()),
        &mut crate::subst::Fresh::default(),
    );
    let expected = Formula::All(Bind {
        var: bind.var.clone(),
        set: bind.set.clone(),
        body: Formula::Imply(
            Formula::All(Bind {
                var: below.clone(),
                set: bind.set.clone(),
                body: Formula::Imply(
                    Formula::Atom(Atom::Call(
                        relation.clone(),
                        vec![Term::Var(below), Term::Var(bind.var.clone())],
                    ))
                    .boxed(),
                    at_below.boxed(),
                )
                .boxed(),
            })
            .boxed(),
            bind.body.clone(),
        )
        .boxed(),
    });
    same(facts, &expected, step, "the induction step")
}

/// `relation_induction`: the elimination of a declared relation, one given per clause.
pub fn relation_induction(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    let written = facts.stated()?;
    let mut held = written;
    let mut columns: Vec<Term> = Vec::new();
    let mut sets: Vec<Term> = Vec::new();
    let mut bound_columns: Vec<(ast::Name, Term)> = Vec::new();
    while let Formula::All(bind) = held {
        columns.push(Term::Var(bind.var.clone()));
        sets.push(bind.set.clone());
        bound_columns.push((bind.var.clone(), bind.set.clone()));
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
    // The motive is stated at the tuple the `all`s bind, and the declaration's columns are read at
    // the sorts those binders are found at.
    let written: Vec<SortName> = sorts.iter().map(|(_, sort)| sort.clone()).collect();
    let scope = facts.bind_columns(&bound_columns)?;
    let instantiation = facts
        .instantiation(&written, &sets, shape.parameters, &scope)
        .map_err(|reason| {
            format!("{name}'s elimination is not at one instantiation of the declaration: {reason}")
        })?;
    for (index, (column, set)) in columns.iter().zip(&sets).enumerate() {
        let argument = &args[predicates.len() + index];
        if *argument != *column {
            return Err(format!(
                "{name} is eliminated at `{premise}`, and its column {index} is `{argument}` where \
                 the conclusion binds `{column}`"
            ));
        }
        same_term(
            facts,
            &ast::sort::constant(&instantiation.name(&written[index])),
            set,
            &format!("{name}'s column {}", index + 1),
        )?;
    }
    for (index, premise) in premises.iter().enumerate() {
        let expected = facts.relation_step(name, index, motive, &columns, &instantiation)?;
        same(
            facts,
            &expected,
            premise,
            &format!("the given for {name}'s clause {index}"),
        )?;
    }
    Ok(())
}
