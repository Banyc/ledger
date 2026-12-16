//! A quotient of a declared sort by an equivalence relation: the sort `Q`, the class map
//! `q : X -> Q` with its law `q(a) = q(b) <=> R(a, b)`, and the representative `rep : Q -> X` with
//! `q(rep(c)) = c`. The three equivalence obligations are checked against proved lemmas.

use ast::{Atom, Bind, Formula, Name, Param, Relation, SortName, Term};

/// The quotient a replay accepted: its sort, base sort, relation, class map and representative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientInfo {
    pub name: Name,
    pub base: Name,
    pub relation: Name,
    pub map: Name,
}

impl QuotientInfo {
    /// The one generated law fact, stating both directions of the class map's equality.
    pub fn law_name(&self) -> Name {
        format!("{}_q_eq", self.name)
    }

    /// The representative's name: the class map's inverse, chosen once per class.
    pub fn rep_name(&self) -> Name {
        format!("{}_rep", self.name)
    }

    /// The one generated law fact of the representative, `q(rep(c)) = c`: the representative lies in
    /// the class it names.
    pub fn rep_law_name(&self) -> Name {
        format!("{}_rep_eq", self.name)
    }

    /// The sort the class map returns.
    pub fn sort(&self) -> SortName {
        SortName::Opaque(self.name.clone())
    }

    /// The sort of the base elements.
    pub fn base_sort(&self) -> SortName {
        SortName::Opaque(self.base.clone())
    }

    /// The law fact's statement: `(q(a) = q(b) => R(a, b)) && (R(a, b) => q(a) = q(b))`.
    pub fn law_formula(&self) -> Formula {
        let a = Term::Var("a".to_owned());
        let b = Term::Var("b".to_owned());
        let map = |x: Term| Term::Call(self.map.clone(), vec![x]);
        let relation =
            |x: Term, y: Term| Formula::Atom(Atom::Call(self.relation.clone(), vec![x, y]));
        let equal = Formula::Atom(Atom::Eq(map(a.clone()), map(b.clone())));
        let related = relation(a, b);
        Formula::And(
            Formula::Imply(equal.clone().boxed(), related.clone().boxed()).boxed(),
            Formula::Imply(related.boxed(), equal.boxed()).boxed(),
        )
    }

    /// The representative law's statement: `q(rep(c)) = c`.
    pub fn rep_formula(&self) -> Formula {
        let c = Term::Var("c".to_owned());
        let representative = Term::Call(self.rep_name(), vec![c.clone()]);
        Formula::Atom(Atom::Eq(
            Term::Call(self.map.clone(), vec![representative]),
            c,
        ))
    }

    /// The representative law's one value parameter: a class.
    pub fn rep_params(&self) -> Vec<Param> {
        vec![Param::Value {
            name: "c".to_owned(),
            sort: Some(self.sort()),
        }]
    }

    /// The law fact's two value parameters.
    pub fn law_params(&self) -> Vec<Param> {
        vec![
            Param::Value {
                name: "a".to_owned(),
                sort: Some(self.base_sort()),
            },
            Param::Value {
                name: "b".to_owned(),
                sort: Some(self.base_sort()),
            },
        ]
    }
}

/// The sort set constant a quantifier over a declared sort ranges over.
fn base_set(base: &str) -> Term {
    Term::Var(base.to_owned())
}

/// The canonical formula of one equivalence obligation, in terms of the relation and base sort.
pub fn obligation(kind: &str, base: &str, relation: &str) -> Formula {
    let call = |a: &str, b: &str| {
        Formula::Atom(Atom::Call(
            relation.to_owned(),
            vec![Term::Var(a.to_owned()), Term::Var(b.to_owned())],
        ))
    };
    let all = |var: &str, body: Formula| {
        Formula::All(Bind {
            var: var.to_owned(),
            set: base_set(base),
            body: body.boxed(),
        })
    };
    match kind {
        "refl" => all("a", call("a", "a")),
        "symm" => all(
            "a",
            all(
                "b",
                Formula::Imply(call("a", "b").boxed(), call("b", "a").boxed()),
            ),
        ),
        _ => all(
            "a",
            all(
                "b",
                all(
                    "c",
                    Formula::Imply(
                        Formula::And(call("a", "b").boxed(), call("b", "c").boxed()).boxed(),
                        call("a", "c").boxed(),
                    ),
                ),
            ),
        ),
    }
}

/// Whether a declared relation has exactly two value columns, both at the declared sort `base`.
pub fn relation_on(relation: &Relation, base: &str) -> Result<(), String> {
    let columns = relation.columns();
    if columns.len() != 2 {
        return Err(format!(
            "{} states {} column(s), and a quotient relation is a relation of two columns",
            relation.name,
            columns.len()
        ));
    }
    for (index, (column, sort)) in columns.iter().enumerate() {
        let wanted = SortName::Opaque(base.to_owned());
        match sort {
            Some(sort) if *sort == &wanted => {}
            Some(sort) => {
                return Err(format!(
                    "{}'s column {column} is {sort}, and a quotient relation's column {} is written at {base}",
                    relation.name,
                    index + 1
                ));
            }
            None => {
                return Err(format!(
                    "{}'s column {column} has no sort, and a quotient relation's columns are written at {base}",
                    relation.name
                ));
            }
        }
    }
    Ok(())
}
