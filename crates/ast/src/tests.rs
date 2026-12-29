//! `rename`, exercised as data: a term carries variables, and a comprehension is a binder.

use crate::Name;
use crate::formula::{Atom, Bind, Formula};
use crate::term::Term;

fn name(text: &str) -> Name {
    text.to_owned()
}

fn var(text: &str) -> Term {
    Term::Var(name(text))
}

fn eq(left: Term, right: Term) -> Formula {
    Formula::Atom(Atom::Eq(left, right))
}

fn all(variable: &str, set: Term, body: Formula) -> Formula {
    Formula::All(bind(variable, set, body))
}

fn some(variable: &str, set: Term, body: Formula) -> Formula {
    Formula::Some(bind(variable, set, body))
}

/// The term `{variable in Z: body}`.
fn comprehension(variable: &str, body: Formula) -> Term {
    Term::Comprehend(Box::new(bind(variable, Term::Ints, body)))
}

fn bind(variable: &str, set: Term, body: Formula) -> Bind {
    Bind {
        var: name(variable),
        set,
        body: body.boxed(),
    }
}

/// The sequence term built over `variable`, so a rename can be checked to reach every operand.
fn sequence_over(variable: &str) -> Term {
    let element = var(variable);
    Term::Append(
        Term::Product(
            Term::Length(Term::Cons(element.clone().boxed(), Term::Nil.boxed()).boxed()).boxed(),
        )
        .boxed(),
        Term::Nth(
            Term::Cons(element.clone().boxed(), Term::Nil.boxed()).boxed(),
            element.clone().boxed(),
            element.boxed(),
        )
        .boxed(),
    )
}

#[test]
fn a_rename_reaches_a_sequence_term_elementwise() {
    assert_eq!(
        sequence_over("x").rename("x", &name("y")),
        sequence_over("y")
    );
}

#[test]
fn a_rename_reaches_a_terms_variable() {
    let statement = Formula::Atom(Atom::Call(
        name("P"),
        vec![
            var("x"),
            Term::Call(name("f"), vec![var("x"), Term::Int(1)]),
        ],
    ));
    let renamed = statement.rename("x", &name("y"));
    assert_eq!(
        renamed,
        Formula::Atom(Atom::Call(
            name("P"),
            vec![
                var("y"),
                Term::Call(name("f"), vec![var("y"), Term::Int(1)])
            ],
        ))
    );
}

#[test]
fn a_binder_named_the_old_name_shadows_the_rename() {
    let statement = all("x", Term::Ints, eq(var("x"), Term::Int(0)));
    assert_eq!(statement.clone().rename("x", &name("y")), statement);
}

#[test]
fn a_comprehension_binder_named_the_old_name_shadows_the_rename() {
    let statement = eq(var("x"), comprehension("x", eq(var("x"), Term::Int(0))));
    let expected = eq(var("y"), comprehension("x", eq(var("x"), Term::Int(0))));
    assert_eq!(statement.rename("x", &name("y")), expected);
}

#[test]
fn a_comprehension_binder_named_the_new_name_does_not_capture_the_rename() {
    let statement = eq(comprehension("y", eq(var("x"), Term::Int(0))), Term::Int(1));
    assert_eq!(statement.clone().rename("x", &name("y")), statement);
}

#[test]
fn a_rename_reaches_a_comprehensions_body() {
    let statement = eq(Term::Empty, comprehension("z", eq(var("x"), var("z"))));
    let expected = eq(Term::Empty, comprehension("z", eq(var("y"), var("z"))));
    assert_eq!(statement.rename("x", &name("y")), expected);
}

#[test]
fn a_binders_set_is_outside_the_binder() {
    let set = comprehension("z", eq(var("x"), var("z")));
    let moved = comprehension("z", eq(var("y"), var("z")));
    let unshadowed = all("w", set.clone(), eq(var("w"), Term::Int(0)));
    let expected = all("w", moved.clone(), eq(var("w"), Term::Int(0)));
    assert_eq!(unshadowed.rename("x", &name("y")), expected);
    let shadowed = all("x", set, eq(var("x"), Term::Int(0)));
    let expected = all("x", moved, eq(var("x"), Term::Int(0)));
    assert_eq!(shadowed.rename("x", &name("y")), expected);
}

#[test]
fn a_rename_reaches_every_term_operand() {
    let shape = |variable: &str| {
        let held = || var(variable);
        let powered = || Term::Power(held().boxed());
        Term::Sub(
            Term::Union(
                held().boxed(),
                Term::Inter(held().boxed(), powered().boxed()).boxed(),
            )
            .boxed(),
            Term::Mul(
                Term::Add(held().boxed(), powered().boxed()).boxed(),
                held().boxed(),
            )
            .boxed(),
        )
    };
    let statement = eq(Term::Call(name("f"), vec![var("x")]), shape("x"));
    let expected = eq(Term::Call(name("f"), vec![var("y")]), shape("y"));
    assert_eq!(statement.rename("x", &name("y")), expected);
}

#[test]
fn a_rename_reaches_every_formula_operand() {
    let less =
        |variable: &str| Formula::Atom(Atom::Lt(var(variable), Term::Power(var(variable).boxed())));
    let member =
        |variable: &str| Formula::Atom(Atom::In(var(variable), Term::Power(var(variable).boxed())));
    let shape = |variable: &str| {
        Formula::Imply(
            Formula::Not(less(variable).boxed()).boxed(),
            Formula::Or(
                Formula::And(
                    member(variable).boxed(),
                    eq(var(variable), Term::Power(var(variable).boxed())).boxed(),
                )
                .boxed(),
                some("z", Term::Ints, eq(var(variable), var("z"))).boxed(),
            )
            .boxed(),
        )
    };
    assert_eq!(shape("x").rename("x", &name("y")), shape("y"));
}
