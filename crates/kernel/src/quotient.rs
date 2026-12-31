//! A quotient of a declared sort by an equivalence relation: the sort `Q`, the class map
//! `q : X -> Q` with its law `q(a) = q(b) <=> R(a, b)`, and the representative `rep : Q -> X` with
//! `q(rep(c)) = c`. The three equivalence obligations are checked against proved lemmas.

use ast::{Atom, Bind, Formula, IndexParam, Name, Param, Relation, SortName, Term};

/// The quotient a replay accepted: its sort, base sort, relation, class map and representative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientInfo {
    pub name: Name,
    pub params: Vec<Name>,
    pub value_params: Vec<IndexParam>,
    pub base: SortName,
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

    /// The generated fact that the representative is canonical, stated by the quotient whose
    /// declaration supplies a canonical form.
    pub fn rep_canon_name(&self) -> Name {
        format!("{}_rep_canon", self.name)
    }

    /// The generated fact that the canonical representative of a canonical element is that element.
    pub fn canon_rep_name(&self) -> Name {
        format!("{}_canon_rep", self.name)
    }

    /// The sort the class map returns.
    pub fn sort(&self) -> SortName {
        let arguments: Vec<SortName> = self
            .params
            .iter()
            .map(|param| SortName::Opaque(param.clone()))
            .collect();
        if self.value_params.is_empty() {
            if self.params.is_empty() {
                SortName::Opaque(self.name.clone())
            } else {
                SortName::Applied(self.name.clone(), arguments)
            }
        } else {
            SortName::Indexed(
                self.name.clone(),
                arguments,
                self.value_params
                    .iter()
                    .map(|parameter| Term::Var(parameter.name.clone()))
                    .collect(),
            )
        }
    }

    fn relation_arguments(&self, first: Term, second: Term) -> Vec<Term> {
        let mut arguments: Vec<Term> = self
            .value_params
            .iter()
            .map(|parameter| Term::Var(parameter.name.clone()))
            .collect();
        arguments.push(first);
        arguments.push(second);
        arguments
    }

    /// The sort of the base elements.
    pub fn base_sort(&self) -> SortName {
        self.base.clone()
    }

    /// The law fact's statement: `(q(a) = q(b) => R(a, b)) && (R(a, b) => q(a) = q(b))`.
    pub fn law_formula(&self) -> Formula {
        let a = Term::Var("a".to_owned());
        let b = Term::Var("b".to_owned());
        let map = |x: Term| Term::Call(self.map.clone(), vec![x]);
        let relation = |x: Term, y: Term| {
            Formula::Atom(Atom::Call(
                self.relation.clone(),
                self.relation_arguments(x, y),
            ))
        };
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

    /// The canonical representative's law's statement: `P(Q_rep(c))`, that the representative the
    /// declaration names is canonical.
    pub fn rep_canon_formula(&self, canon: &CanonInfo) -> Formula {
        canon.at(Term::Call(self.rep_name(), vec![Term::Var("c".to_owned())]))
    }

    /// The canonical representative's one value parameter: a class.
    pub fn rep_canon_params(&self) -> Vec<Param> {
        self.rep_params()
    }

    /// The normal-form law's statement: `P(a) => Q_rep(q(a)) = a`, that the representative of a
    /// canonical element is that element.
    pub fn canon_rep_formula(&self, canon: &CanonInfo) -> Formula {
        let a = Term::Var("a".to_owned());
        Formula::Imply(
            canon.at(a.clone()).boxed(),
            Formula::Atom(Atom::Eq(
                Term::Call(self.rep_name(), vec![Term::Call(self.map.clone(), vec![a])]),
                Term::Var("a".to_owned()),
            ))
            .boxed(),
        )
    }

    /// The normal-form law's one value parameter: a base element.
    pub fn canon_rep_params(&self) -> Vec<Param> {
        vec![Param::Value {
            name: "a".to_owned(),
            sort: Some(self.base_sort()),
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
fn base_set(base: &SortName) -> Term {
    ast::sort::constant(base)
}

/// The canonical-form obligation a quotient supplies: the predicate, a definition read at
/// [`CANON_HOLE`] and unfolded, and the two lemmas that discharge its laws.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonInfo {
    pub predicate: Name,
    pub exists: Name,
    pub unique: Name,
    pub value_params: Vec<Name>,
}

/// The variable a canonical-form predicate is read at: the one place the declaration's definition is
/// applied to a variable instead of to a term.
pub const CANON_HOLE: &str = "x";

impl CanonInfo {
    fn arguments(&self, term: Term) -> Vec<Term> {
        let mut arguments: Vec<Term> = self
            .value_params
            .iter()
            .map(|parameter| Term::Var(parameter.clone()))
            .collect();
        arguments.push(term);
        arguments
    }

    /// The predicate at the hole: `P(x)`, which the kernel unfolds to the definition's body.
    pub fn at_hole(&self) -> Formula {
        Formula::Atom(Atom::Call(
            self.predicate.clone(),
            self.arguments(Term::Var(CANON_HOLE.to_owned())),
        ))
    }

    /// The predicate at a term: what a fact states of a base element.
    pub fn at(&self, term: Term) -> Formula {
        Formula::Atom(Atom::Call(self.predicate.clone(), self.arguments(term)))
    }
}

/// The canonical formula of one equivalence obligation, in terms of the relation and base sort.
pub fn obligation(
    kind: &str,
    base: &SortName,
    value_params: &[IndexParam],
    relation: &str,
) -> Formula {
    let call = |a: &str, b: &str| {
        let mut arguments: Vec<Term> = value_params
            .iter()
            .map(|parameter| Term::Var(parameter.name.clone()))
            .collect();
        arguments.push(Term::Var(a.to_owned()));
        arguments.push(Term::Var(b.to_owned()));
        Formula::Atom(Atom::Call(relation.to_owned(), arguments))
    };
    let all = |var: &str, body: Formula| {
        Formula::All(Bind {
            var: var.to_owned(),
            set: base_set(base),
            body: body.boxed(),
        })
    };
    let body = match kind {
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
    };
    value_params.iter().rev().fold(body, |body, parameter| {
        Formula::All(Bind {
            var: parameter.name.clone(),
            set: base_set(&parameter.sort),
            body: body.boxed(),
        })
    })
}

/// The canonical formula of one canonical-form obligation, in terms of the relation, the base sort
/// and the predicate: the existence, that every base element is related to a canonical one, and the
/// uniqueness, that two related canonical elements are one.
pub fn canon_obligation(
    kind: &str,
    base: &SortName,
    value_params: &[IndexParam],
    relation: &str,
    canon: &CanonInfo,
) -> Formula {
    let related = |a: &str, b: &str| {
        let mut arguments: Vec<Term> = value_params
            .iter()
            .map(|parameter| Term::Var(parameter.name.clone()))
            .collect();
        arguments.push(Term::Var(a.to_owned()));
        arguments.push(Term::Var(b.to_owned()));
        Formula::Atom(Atom::Call(relation.to_owned(), arguments))
    };
    let canonical = |name: &str| canon.at(Term::Var(name.to_owned()));
    let all = |var: &str, body: Formula| {
        Formula::All(Bind {
            var: var.to_owned(),
            set: base_set(base),
            body: body.boxed(),
        })
    };
    let some = |var: &str, body: Formula| {
        Formula::Some(Bind {
            var: var.to_owned(),
            set: base_set(base),
            body: body.boxed(),
        })
    };
    let body = match kind {
        "canon_exists" => all(
            "a",
            some(
                "b",
                Formula::And(canonical("b").boxed(), related("a", "b").boxed()),
            ),
        ),
        _ => all(
            "a",
            all(
                "b",
                Formula::Imply(
                    Formula::And(
                        Formula::And(canonical("a").boxed(), canonical("b").boxed()).boxed(),
                        related("a", "b").boxed(),
                    )
                    .boxed(),
                    Formula::Atom(Atom::Eq(
                        Term::Var("a".to_owned()),
                        Term::Var("b".to_owned()),
                    ))
                    .boxed(),
                ),
            ),
        ),
    };
    value_params.iter().rev().fold(body, |body, parameter| {
        Formula::All(Bind {
            var: parameter.name.clone(),
            set: base_set(&parameter.sort),
            body: body.boxed(),
        })
    })
}

/// Whether a declared relation has exactly two value columns, both at the declared sort `base`.
pub fn relation_on(relation: &Relation, base: &SortName) -> Result<(), String> {
    let columns = relation.columns();
    if columns.len() != 2 {
        return Err(format!(
            "{} states {} column(s), and a quotient relation is a relation of two columns",
            relation.name,
            columns.len()
        ));
    }
    for (index, (column, sort)) in columns.iter().enumerate() {
        match sort {
            Some(sort) if *sort == base => {}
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
