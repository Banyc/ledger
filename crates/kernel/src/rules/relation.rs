//! `relation_induction` eliminates a declared relation's least fixed point, and
//! `well_founded_induction` is the dual of a recursion that descends on a stated one: each reads a
//! declaration the kernel checked, and nothing Lean does not.

use ast::{Atom, Bind, Formula, Name, SortName, Term};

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

/// `relation_induction`: the elimination of a declared relation or mutual block, one given per
/// clause.
pub fn relation_induction(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    let written = facts.stated()?;
    let mut conjuncts = Vec::new();
    split_conjuncts(written, &mut conjuncts);
    if conjuncts.len() == 1 {
        let parsed = parse_conjunct(facts, written, conjuncts[0])?;
        let block = facts
            .relation_block(&parsed.relation)
            .ok_or_else(|| format!("{} is no declared relation", parsed.relation))?
            .to_vec();
        if block.len() != 1 {
            return Err(format!(
                "{} belongs to a mutual block, so relation_induction concludes a conjunction of one \
                 implication per block relation, and this line concludes `{written}`",
                parsed.relation
            ));
        }
        return check_elimination(facts, &block, vec![parsed]);
    }
    let mut parsed = Vec::with_capacity(conjuncts.len());
    for conjunct in &conjuncts {
        parsed.push(parse_conjunct(facts, written, conjunct)?);
    }
    let first = &parsed[0].relation;
    let block = facts
        .relation_block(first)
        .ok_or_else(|| format!("{first} is no declared relation"))?
        .to_vec();
    if block.len() <= 1 {
        return Err(format!(
            "relation_induction concludes `<relation>(…) => P` under one `all` per column, and this \
             line concludes `{written}`"
        ));
    }
    check_elimination(facts, &block, parsed)
}

struct Conjunct {
    relation: Name,
    columns: Vec<Term>,
    motive: Formula,
    instantiation: crate::scheme::Instantiation,
}

fn split_conjuncts<'a>(formula: &'a Formula, out: &mut Vec<&'a Formula>) {
    match formula {
        Formula::And(left, right) => {
            split_conjuncts(left, out);
            split_conjuncts(right, out);
        }
        other => out.push(other),
    }
}

fn parse_conjunct(
    facts: &Facts<'_>,
    written: &Formula,
    formula: &Formula,
) -> Result<Conjunct, String> {
    let mut held = formula;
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
    let Some(_shape) = facts.relation(name) else {
        return Err(format!(
            "{name} is no declared relation, so `{premise}` is no statement a principle eliminates"
        ));
    };
    let Some(clauses) = facts.relation_clauses(name) else {
        return Err(format!("{name} declares no clause"));
    };
    let _ = clauses;
    let (predicates, sorts) = {
        let shape = facts.relation(name).expect("the relation shape was read");
        (shape.predicates.len(), shape.columns.to_vec())
    };
    if columns.len() != sorts.len() {
        return Err(format!(
            "{name} states {} column(s), so relation_induction concludes under {} `all`(s), and this \
             line concludes under {}",
            sorts.len(),
            sorts.len(),
            columns.len()
        ));
    }
    if args.len() != predicates + sorts.len() {
        return Err(format!(
            "{name} takes {} argument(s), and `{premise}` supplies {}",
            predicates + sorts.len(),
            args.len()
        ));
    }
    let column_sorts: Vec<SortName> = sorts.iter().map(|(_, sort)| sort.clone()).collect();
    let scope = facts.bind_columns(&bound_columns)?;
    let (parameters, instantiation) = {
        let shape = facts.relation(name).expect("the relation shape was read");
        let instantiation = facts
            .instantiation(&column_sorts, &sets, shape.parameters, &scope)
            .map_err(|reason| {
                format!(
                    "{name}'s elimination is not at one instantiation of the declaration: {reason}"
                )
            })?;
        (shape.parameters.to_vec(), instantiation)
    };
    let _ = parameters;
    for (index, (column, set)) in columns.iter().zip(&sets).enumerate() {
        let argument = &args[predicates + index];
        if *argument != *column {
            return Err(format!(
                "{name} is eliminated at `{premise}`, and its column {index} is `{argument}` where \
                 the conclusion binds `{column}`"
            ));
        }
        same_term(
            facts,
            &ast::sort::constant(&instantiation.name(&column_sorts[index])),
            set,
            &format!("{name}'s column {}", index + 1),
        )?;
    }
    Ok(Conjunct {
        relation: name.clone(),
        columns,
        motive: motive.as_ref().clone(),
        instantiation,
    })
}

fn check_elimination(
    facts: &Facts<'_>,
    block: &[Name],
    parsed: Vec<Conjunct>,
) -> Result<(), String> {
    let mut by_name: std::collections::BTreeMap<Name, Conjunct> = std::collections::BTreeMap::new();
    for conjunct in parsed {
        let relation = conjunct.relation.clone();
        if by_name.contains_key(&relation) {
            return Err(format!(
                "relation_induction writes the elimination for {relation} twice"
            ));
        }
        by_name.insert(relation, conjunct);
    }
    for relation in block {
        if !by_name.contains_key(relation) {
            return Err(format!(
                "relation_induction on a mutual block states an elimination for every relation, and \
                 {relation} has none"
            ));
        }
    }
    if by_name.len() != block.len() {
        let extra: Vec<&String> = by_name
            .keys()
            .filter(|name| !block.contains(name))
            .collect();
        return Err(format!(
            "relation_induction eliminates one mutual block, and `{}` is outside it",
            extra
                .first()
                .map(|name| name.as_str())
                .unwrap_or("a relation")
        ));
    }
    let signatures: Vec<(Name, Vec<(Name, usize)>)> = block
        .iter()
        .map(|name| {
            let held = facts
                .relation(name)
                .map(|shape| shape.predicates.to_vec())
                .unwrap_or_default();
            (name.clone(), held)
        })
        .collect();
    if let Some((first, first_list)) = signatures.first()
        && let Some((other, _)) = signatures
            .iter()
            .skip(1)
            .find(|(_, list)| list != first_list)
    {
        return Err(format!(
            "{first} and {other} state different relation parameter lists, and relation_induction \
             eliminates a block whose relations state one relation parameter list"
        ));
    }
    let premises = facts.premises();
    let total: usize = block
        .iter()
        .map(|name| facts.relation_clauses(name).unwrap_or(0))
        .sum();
    if premises.len() != total {
        let names = block.join(", ");
        return Err(format!(
            "{names} declare {total} clause(s), so relation_induction reads one given each, and \
             this line cites {}",
            premises.len()
        ));
    }
    let motives: std::collections::BTreeMap<Name, crate::relation::StepMotive> = by_name
        .into_iter()
        .map(|(name, conjunct)| {
            (
                name,
                crate::relation::StepMotive {
                    formula: conjunct.motive,
                    columns: conjunct.columns,
                    instantiation: conjunct.instantiation,
                },
            )
        })
        .collect();
    let mut offset = 0;
    for relation in block {
        let count = facts.relation_clauses(relation).unwrap_or(0);
        for index in 0..count {
            let expected = facts.relation_step(relation, index, &motives)?;
            same(
                facts,
                &expected,
                &premises[offset],
                &format!("the given for {relation}'s clause {index}"),
            )?;
            offset += 1;
        }
    }
    Ok(())
}
