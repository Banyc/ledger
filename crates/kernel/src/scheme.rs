//! A declaration's sort scheme: the parameters its sorts mention, and the sorts a use supplies. A
//! citation that leaves one undetermined is refused, never defaulted.
use std::collections::BTreeMap;

use ast::{
    Atom, Bind, FBind, FoldBind, Formula, FormulaLet, MatchArm, Name, SortName, TBind, Term,
    TermLet,
};

use crate::env::sort_name_of;
use crate::sort::Sort;

/// The sorts one citation fixed for a declaration's parameters: the reading every statement the
/// declaration states is taken at. A declaration that binds no parameter is read as it was written,
/// so `read` on a default instantiation is the identity.
#[derive(Default, Clone)]
pub struct Instantiation {
    parameters: Vec<Name>,
    bound: BTreeMap<Name, Sort>,
    declared: BTreeMap<Name, Vec<Name>>,
}

impl Instantiation {
    pub fn new(
        parameters: Vec<Name>,
        bound: BTreeMap<Name, Sort>,
        declared: BTreeMap<Name, Vec<Name>>,
    ) -> Instantiation {
        Instantiation {
            parameters,
            bound,
            declared,
        }
    }

    /// The statement read at the instantiation.
    pub fn formula(&self, formula: &Formula) -> Formula {
        read_formula(formula, &self.parameters, &self.bound, &self.declared)
    }

    /// A written sort read at the instantiation: `Set(A)` at `A := Set Int` is `Set (Set Int)`.
    pub fn name(&self, name: &SortName) -> SortName {
        substituted_name(name, &self.parameters, &self.bound, &self.declared)
    }
}

/// A written sort with every scheme parameter replaced: `Seq(A)` at `A := Int` is `Seq Int`.
fn substituted_name(
    name: &SortName,
    parameters: &[Name],
    bound: &BTreeMap<Name, Sort>,
    declared: &BTreeMap<Name, Vec<Name>>,
) -> SortName {
    match name {
        SortName::Opaque(held) if parameters.contains(held) => bound
            .get(held)
            .and_then(|sort| {
                let lookup = |name: &str| declared.get(name).map(Vec::as_slice);
                sort_name_of(sort, &lookup)
            })
            .unwrap_or_else(|| name.clone()),
        SortName::Set(inner) => SortName::Set(Box::new(substituted_name(
            inner, parameters, bound, declared,
        ))),
        SortName::Seq(inner) => SortName::Seq(Box::new(substituted_name(
            inner, parameters, bound, declared,
        ))),
        SortName::Product(left, right) => SortName::Product(
            Box::new(substituted_name(left, parameters, bound, declared)),
            Box::new(substituted_name(right, parameters, bound, declared)),
        ),
        SortName::Applied(head, arguments) => SortName::Applied(
            head.clone(),
            arguments
                .iter()
                .map(|argument| substituted_name(argument, parameters, bound, declared))
                .collect(),
        ),
        SortName::Indexed(head, arguments, terms) => SortName::Indexed(
            head.clone(),
            arguments
                .iter()
                .map(|argument| substituted_name(argument, parameters, bound, declared))
                .collect(),
            terms.clone(),
        ),
        _ => name.clone(),
    }
}

/// The set constant of the sort a scheme parameter is instantiated at: `A` at `Set Int` is the set
/// of sets of integers, which is what `x in A` reads as at that instantiation.
fn substituted_constant(
    name: &Name,
    parameters: &[Name],
    bound: &BTreeMap<Name, Sort>,
    declared: &BTreeMap<Name, Vec<Name>>,
) -> Option<Term> {
    if !parameters.contains(name) {
        return None;
    }
    let lookup = |held: &str| declared.get(held).map(Vec::as_slice);
    let sort = sort_name_of(bound.get(name)?, &lookup)?;
    Some(ast::sort::constant(&sort))
}

/// Whether a term writes a sort a scheme parameter stands in, so the walk has work to do.
pub fn mentions_sort(term: &Term, parameters: &[Name]) -> bool {
    match term {
        Term::Opaque(name) | Term::Var(name) => parameters.contains(name),
        Term::Seq(_) => true,
        _ => false,
    }
}

/// A term with every scheme parameter replaced by the sort the use supplied: `A` becomes that sort's
/// set constant, and `Seq(A)` the sequence at the argument written there.
pub fn read_term(
    term: &Term,
    parameters: &[Name],
    bound: &BTreeMap<Name, Sort>,
    declared: &BTreeMap<Name, Vec<Name>>,
) -> Term {
    if parameters.is_empty() {
        return term.clone();
    }
    match term {
        // A carrier's set is written as its name, which is the one term a parameter stands in.
        Term::Opaque(name) | Term::Var(name) if parameters.contains(name) => {
            substituted_constant(name, parameters, bound, declared).unwrap_or_else(|| term.clone())
        }
        Term::Opaque(_) | Term::Var(_) => term.clone(),
        Term::Seq(sort) => Term::Seq(Box::new(substituted_name(
            sort, parameters, bound, declared,
        ))),
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Empty
        | Term::Nil
        | Term::Absurd => term.clone(),
        Term::Call(name, args) => Term::Call(name.clone(), many(args, parameters, bound, declared)),
        Term::Apply(name, args) => {
            Term::Apply(name.clone(), many(args, parameters, bound, declared))
        }
        Term::Add(a, b) => Term::Add(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Mul(a, b) => Term::Mul(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Sub(a, b) => Term::Sub(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Union(a, b) => Term::Union(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Inter(a, b) => Term::Inter(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Power(inner) => Term::Power(inner.boxed_at(parameters, bound, declared)),
        Term::Universe(inner) => Term::Universe(inner.boxed_at(parameters, bound, declared)),
        Term::SUnion(inner) => Term::SUnion(inner.boxed_at(parameters, bound, declared)),
        Term::PairSet(a, b) => Term::PairSet(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Pair(a, b) => Term::Pair(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Product(inner) => Term::Product(inner.boxed_at(parameters, bound, declared)),
        Term::Length(inner) => Term::Length(inner.boxed_at(parameters, bound, declared)),
        Term::Cons(a, b) => Term::Cons(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Nth(a, b, fallback) => Term::Nth(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
            fallback.boxed_at(parameters, bound, declared),
        ),
        Term::Append(a, b) => Term::Append(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Repeat(a, b) => Term::Repeat(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
        ),
        Term::Gfold(a, b, c, d) => Term::Gfold(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
            c.boxed_at(parameters, bound, declared),
            d.boxed_at(parameters, bound, declared),
        ),
        Term::Powers(a, b, c, d, e) => Term::Powers(
            a.boxed_at(parameters, bound, declared),
            b.boxed_at(parameters, bound, declared),
            c.boxed_at(parameters, bound, declared),
            d.boxed_at(parameters, bound, declared),
            e.boxed_at(parameters, bound, declared),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(Bind {
            var: bind.var.clone(),
            set: read_term(&bind.set, parameters, bound, declared),
            body: read_formula(&bind.body, parameters, bound, declared).boxed(),
        })),
        Term::OfFn(count, index) => Term::OfFn(
            count.boxed_at(parameters, bound, declared),
            Box::new(TBind {
                var: index.var.clone(),
                body: read_term(&index.body, parameters, bound, declared).boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            sequence.boxed_at(parameters, bound, declared),
            Box::new(FBind {
                var: entry.var.clone(),
                body: read_formula(&entry.body, parameters, bound, declared).boxed(),
            }),
        ),
        Term::The(described, fallback) => Term::The(
            Box::new(FBind {
                var: described.var.clone(),
                body: read_formula(&described.body, parameters, bound, declared).boxed(),
            }),
            fallback.boxed_at(parameters, bound, declared),
        ),
        Term::Cond(condition, first, second) => Term::Cond(
            read_formula(condition, parameters, bound, declared).boxed(),
            first.boxed_at(parameters, bound, declared),
            second.boxed_at(parameters, bound, declared),
        ),
        Term::Fold(sequence, identity, bind) => Term::Fold(
            sequence.boxed_at(parameters, bound, declared),
            identity.boxed_at(parameters, bound, declared),
            Box::new(FoldBind {
                entry: bind.entry.clone(),
                acc: bind.acc.clone(),
                body: read_term(&bind.body, parameters, bound, declared).boxed(),
            }),
        ),
        Term::Match(scrutinee, arms) => Term::Match(
            scrutinee.boxed_at(parameters, bound, declared),
            arms.iter()
                .map(|arm| MatchArm {
                    constructor: arm.constructor.clone(),
                    patterns: arm.patterns.clone(),
                    binders: arm.binders.clone(),
                    term: read_term(&arm.term, parameters, bound, declared).boxed(),
                })
                .collect(),
        ),
        Term::Let(bind) => Term::Let(Box::new(TermLet {
            pattern: bind.pattern.clone(),
            value: read_term(&bind.value, parameters, bound, declared).boxed(),
            body: read_term(&bind.body, parameters, bound, declared).boxed(),
        })),
    }
}

/// A statement with every scheme parameter replaced, so the statement a citation reads is the one
/// stated at the sorts it supplied.
pub fn read_formula(
    formula: &Formula,
    parameters: &[Name],
    bound: &BTreeMap<Name, Sort>,
    declared: &BTreeMap<Name, Vec<Name>>,
) -> Formula {
    if parameters.is_empty() {
        return formula.clone();
    }
    match formula {
        Formula::Atom(atom) => Formula::Atom(match atom {
            Atom::Eq(a, b) => Atom::Eq(
                read_term(a, parameters, bound, declared),
                read_term(b, parameters, bound, declared),
            ),
            Atom::Lt(a, b) => Atom::Lt(
                read_term(a, parameters, bound, declared),
                read_term(b, parameters, bound, declared),
            ),
            Atom::In(a, b) => Atom::In(
                read_term(a, parameters, bound, declared),
                read_term(b, parameters, bound, declared),
            ),
            Atom::Call(name, args) => {
                Atom::Call(name.clone(), many(args, parameters, bound, declared))
            }
            Atom::Falsum => Atom::Falsum,
        }),
        Formula::Not(inner) => {
            Formula::Not(read_formula(inner, parameters, bound, declared).boxed())
        }
        Formula::And(a, b) => Formula::And(
            read_formula(a, parameters, bound, declared).boxed(),
            read_formula(b, parameters, bound, declared).boxed(),
        ),
        Formula::Or(a, b) => Formula::Or(
            read_formula(a, parameters, bound, declared).boxed(),
            read_formula(b, parameters, bound, declared).boxed(),
        ),
        Formula::Imply(a, b) => Formula::Imply(
            read_formula(a, parameters, bound, declared).boxed(),
            read_formula(b, parameters, bound, declared).boxed(),
        ),
        Formula::All(bind) | Formula::Some(bind) => {
            let bound_up = Bind {
                var: bind.var.clone(),
                set: read_term(&bind.set, parameters, bound, declared),
                body: read_formula(&bind.body, parameters, bound, declared).boxed(),
            };
            match formula {
                Formula::All(_) => Formula::All(bound_up),
                _ => Formula::Some(bound_up),
            }
        }
        Formula::Let(bind) => Formula::Let(Box::new(FormulaLet {
            pattern: bind.pattern.clone(),
            value: read_term(&bind.value, parameters, bound, declared).boxed(),
            body: read_formula(&bind.body, parameters, bound, declared).boxed(),
        })),
    }
}

fn many(
    args: &[Term],
    parameters: &[Name],
    bound: &BTreeMap<Name, Sort>,
    declared: &BTreeMap<Name, Vec<Name>>,
) -> Vec<Term> {
    args.iter()
        .map(|arg| read_term(arg, parameters, bound, declared))
        .collect()
}

/// A term's own `boxed` reading at a scheme, so the walk reads as the constructors do.
trait BoxedAt {
    fn boxed_at(
        &self,
        parameters: &[Name],
        bound: &BTreeMap<Name, Sort>,
        declared: &BTreeMap<Name, Vec<Name>>,
    ) -> Box<Term>;
}

impl BoxedAt for Term {
    fn boxed_at(
        &self,
        parameters: &[Name],
        bound: &BTreeMap<Name, Sort>,
        declared: &BTreeMap<Name, Vec<Name>>,
    ) -> Box<Term> {
        read_term(self, parameters, bound, declared).boxed()
    }
}
