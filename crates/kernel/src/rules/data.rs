//! The three rules a declared inductive sort is decided by: each reads the declaration a `data` line
//! wrote, and each reads the citation as the line wrote it. `docs/shape.md` §2.4 state what they
//! trust.

use ast::{Atom, Bind, Data, Formula, Name, Term};

use super::{Facts, same};
use crate::datatype::{constructor_term, field_set};
use crate::subst::{Fresh, Holes, at_site, free_vars, predicate_holes};

/// A written term as a constructor application: the term's name and the fields it is applied to. A
/// constructor of no fields is the name alone, which the surface writes as a bare variable.
fn application<'a>(facts: &Facts<'_>, term: &'a Term) -> Result<(&'a str, &'a [Term]), String> {
    let (name, fields) = match term {
        Term::Call(name, fields) => (name.as_str(), fields.as_slice()),
        Term::Var(name) => (name.as_str(), &[] as &[Term]),
        other => {
            return Err(format!(
                "`{other}` is no constructor application, and a declared sort's constructors are \
                 the only terms an equality decides of itself"
            ));
        }
    };
    if facts.constructor(name).is_none() {
        return Err(format!(
            "{name} is no declared constructor, so `{term}` is no constructor application"
        ));
    }
    Ok((name, fields))
}

/// The written premise's two sides as constructor applications.
struct Pairing<'a> {
    before: &'a str,
    before_fields: &'a [Term],
    after: &'a str,
    after_fields: &'a [Term],
}

/// The premise as a pairing, or the refusal naming what the rule reads.
fn equation<'a>(facts: &Facts<'_>, premise: &'a Formula) -> Result<Pairing<'a>, String> {
    let Formula::Atom(Atom::Eq(left, right)) = premise else {
        return Err(format!(
            "the premise is an equality of two constructor applications, and this line cites \
             `{premise}`"
        ));
    };
    let (before, before_fields) = application(facts, left)?;
    let (after, after_fields) = application(facts, right)?;
    Ok(Pairing {
        before,
        before_fields,
        after,
        after_fields,
    })
}

/// The declaration two applications belong to and the two clauses, refusing applications of two
/// declared sorts.
fn constructors<'a>(
    facts: &'a Facts<'_>,
    before: &str,
    after: &str,
) -> Result<(&'a Data, usize, usize), String> {
    let (left, left_index) = facts
        .constructor(before)
        .ok_or_else(|| format!("{before} is no declared constructor"))?;
    let (right, right_index) = facts
        .constructor(after)
        .ok_or_else(|| format!("{after} is no declared constructor"))?;
    if left.name != right.name {
        return Err(format!(
            "{before} constructs {} and {after} constructs {}, and two declared sorts hold no \
             common term",
            left.name, right.name
        ));
    }
    Ok((left, left_index, right_index))
}

/// A clause's fields, refusing an application that does not carry them all: `Tree_node(a, b)` is no
/// term of the sort, since the declaration writes three fields for that constructor.
fn fields_of<'a>(
    data: &Data,
    index: usize,
    fields: &'a [Term],
    name: &str,
) -> Result<&'a [Term], String> {
    let declared = &data.constructors[index];
    if fields.len() != declared.fields.len() {
        return Err(format!(
            "{name} carries {} field(s), and this application supplies {}",
            declared.fields.len(),
            fields.len()
        ));
    }
    Ok(fields)
}

/// `c(t…) = c(u…)` yields `t₀ = u₀ && … && tₙ = uₙ`. A constructor is its fields, so two
/// applications of one constructor are one term exactly where every field is: the conclusion is what
/// the premise states, and the rule assumes no lemma about the sort.
pub fn data_inj(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premise = facts.written_reference(0)?;
    let pairing = equation(facts, premise)?;
    let Pairing {
        before,
        before_fields,
        after,
        after_fields,
    } = pairing;
    let (data, left, right) = constructors(facts, before, after)?;
    if left != right {
        return Err(format!(
            "{before} and {after} are two constructors of {}, and `data_disjoint` is the rule that \
             reads two",
            data.name
        ));
    }
    let before_fields = fields_of(data, left, before_fields, before)?;
    let after_fields = fields_of(data, right, after_fields, after)?;
    let mut halves = before_fields
        .iter()
        .zip(after_fields)
        .map(|(left, right)| Formula::Atom(Atom::Eq(left.clone(), right.clone())));
    let Some(first) = halves.next() else {
        return Err(format!(
            "{before} carries no field, so two applications of it are one term and this equality \
             concludes nothing"
        ));
    };
    let fields = halves.fold(first, |held, half| Formula::And(held.boxed(), half.boxed()));
    same(facts, &fields, statement, "the constructor's fields")
}

/// `c(t…) = d(u…)` for two constructors yields `false`. Two constructors are two terms, so an
/// equality of them states nothing that holds, and the rule reads the declaration rather than an
/// address arithmetic.
pub fn data_disjoint(facts: &Facts<'_>, statement: &Formula) -> Result<(), String> {
    let premise = facts.written_reference(0)?;
    let pairing = equation(facts, premise)?;
    let Pairing {
        before,
        before_fields,
        after,
        after_fields,
    } = pairing;
    let (data, left, right) = constructors(facts, before, after)?;
    if left == right {
        return Err(format!(
            "{before} and {after} are one constructor of {}, and `data_inj` is the rule that reads \
             one",
            data.name
        ));
    }
    fields_of(data, left, before_fields, before)?;
    fields_of(data, right, after_fields, after)?;
    same(facts, &Formula::falsum(), statement, "false")
}

/// One clause's given: a binder per field in the declaration's order, a premise per recursive field,
/// then `P` at the constructor applied to them. The binders are the fields' sorts, so a recursive
/// field ranges over the sort itself and a parameter's field over the parameter.
fn given(
    data: &Data,
    index: usize,
    names: &[Name],
    body: &Formula,
    holes: &Holes,
) -> Result<Formula, String> {
    let constructor = &data.constructors[index];
    let applied: Vec<Term> = names.iter().cloned().map(Term::Var).collect();
    let mut stated = at_site("P", body, holes, &[constructor_term(data, index, applied)])?;
    for (position, field) in constructor.fields.iter().enumerate().rev() {
        if field.recurs(data) {
            let assumed = at_site("P", body, holes, &[Term::Var(names[position].clone())])?;
            stated = Formula::Imply(assumed.boxed(), stated.boxed());
        }
    }
    for (field, name) in constructor.fields.iter().zip(names).rev() {
        stated = Formula::All(Bind {
            var: name.clone(),
            set: field_set(field),
            body: stated.boxed(),
        });
    }
    Ok(stated)
}

/// The `P/1` argument's one hole, read once per citation.
fn holes<'a>(facts: &'a Facts<'a>) -> Result<Holes, String> {
    predicate_holes(
        "P",
        1,
        facts.predicate("P")?,
        &facts.bound(),
        &|name| facts.defines(name),
        &facts.holes("P"),
    )?
    .ok_or_else(|| {
        "the argument for P must have one free variable the scope does not bind, and this one is a \
         statement"
            .to_owned()
    })
}

/// `X_induction(P/1)`: one given per constructor, each `P` at the constructor under its own field
/// binders and its recursive fields' `P`s assumed, yields `all u in X: P(u)`. A declared inductive
/// sort is its initial algebra, and a parameter is the set its elements belong to.
pub fn data_induction(facts: &Facts<'_>, _statement: &Formula) -> Result<(), String> {
    let written = facts.stated()?;
    let Formula::All(bind) = written else {
        return Err(format!(
            "data_induction concludes `all u in X: P(u)` for a declared sort X, and this line \
             concludes `{written}`"
        ));
    };
    let set = facts.normalize_term(&bind.set)?;
    let Some(name) = crate::datatype::Datatypes::named(&set) else {
        return Err(format!(
            "data_induction concludes over a declared sort, and `{}` names none",
            bind.set
        ));
    };
    let Some(data) = facts.datatype(name) else {
        return Err(format!(
            "{name} is no declared inductive sort, so `all {} in {name}: …` is no principle's \
             conclusion",
            bind.var
        ));
    };
    let premises = facts.premises();
    if premises.len() != data.constructors.len() {
        return Err(format!(
            "{name} declares {} constructor(s), so its principle reads one given each, and this \
             line cites {}",
            data.constructors.len(),
            premises.len()
        ));
    }
    let body = facts.predicate("P")?.clone();
    let holes = holes(facts)?;
    let mut fresh = Fresh::default();
    fresh.seed(free_vars(&body));
    fresh.seed(free_vars(written));
    for premise in premises {
        fresh.seed(free_vars(premise));
    }
    for (index, constructor) in data.constructors.iter().enumerate() {
        let names: Vec<Name> = (0..constructor.fields.len())
            .map(|position| fresh.next(&format!("f{position}")))
            .collect();
        let expected = given(data, index, &names, &body, &holes)?;
        same(
            facts,
            &expected,
            &premises[index],
            &format!("the given for {}", data.term_name(constructor)),
        )?;
    }
    let at = at_site("P", &body, &holes, &[Term::Var(bind.var.clone())])?;
    same(facts, &at, &bind.body, "the conclusion")
}

#[cfg(test)]
mod tests {
    use ast::{Argument, Decl, Formula, Rule, Term, Value};

    use crate::env::Env;
    use crate::rules::{Facts, check};
    use crate::sort::{Scope, Sorts};

    /// A declaration's text, parsed: a declared sort of three fields, one of no field, and the
    /// carrier the sort name is a set constant of. The constructors are symbols here, which is what
    /// the elaboration makes of a constructor term; a declared sort's are its constructors.
    const TRI: &str = "\
opaque Tri : Type

symbol Tri_a : Tri

symbol Tri_b : Tri -> Tri -> Tri -> Tri

data Tri = a | b(Tri, Tri, Tri)
";

    fn env(text: &str) -> Env {
        let declarations = parse::parse_file(text).expect("the test text parses");
        let mut env = Env::default();
        let refused: Vec<Option<String>> = crate::check::gate(&declarations, &mut env);
        assert!(refused.iter().all(Option::is_none), "{refused:?}");
        for declaration in &declarations {
            if let Decl::Data(data) = declaration {
                env.declare_datatype(data).expect("the sort is declared");
            }
        }
        env
    }

    fn formula(text: &str) -> Formula {
        let text = format!("lemma L:\n  prove: {text}\n  proof:\n");
        let mut declarations = parse::parse_file(&text).expect("the test formula parses");
        match declarations.pop() {
            Some(Decl::Lemma(lemma)) => lemma.prove,
            _ => unreachable!("the text writes a lemma"),
        }
    }

    /// The rule's check on the citation as written: the premises and the statement before anything
    /// elaborates them, which is the form the three rules read.
    fn proves(env: &Env, rule: Rule, premises: &[&str], statement: &str) -> Result<(), String> {
        let written: Vec<Formula> = premises.iter().map(|text| formula(text)).collect();
        let statement = formula(statement);
        let (scope, sorts) = (Scope::default(), Sorts::default());
        let facts =
            Facts::new(rule, &written, &[], &[], env, &scope, &sorts).written(&written, &statement);
        check(&facts, &statement)
    }

    /// The same, with the `P` the principle is instantiated at: a citation that supplies one formula
    /// and no hole name, so the hole is the free variable the statement has.
    fn derives(
        env: &Env,
        premises: &[&str],
        predicate: &str,
        statement: &str,
    ) -> Result<(), String> {
        let written: Vec<Formula> = premises.iter().map(|text| formula(text)).collect();
        let statement = formula(statement);
        let arguments = [Argument {
            param: "P".to_owned(),
            value: Value::Formula(formula(predicate)),
        }];
        let (scope, sorts) = (Scope::default(), Sorts::default());
        let facts = Facts::new(
            Rule::DataInduction,
            &written,
            &[],
            &arguments,
            env,
            &scope,
            &sorts,
        )
        .written(&written, &statement);
        check(&facts, &statement)
    }

    /// Three applications of one three-field constructor are one term exactly where all three fields
    /// are, so `data_inj` yields the conjunction and refuses a conclusion that drops one.
    #[test]
    fn a_three_field_constructor_is_injective() {
        let env = env(TRI);
        let all = "a = d && b = e && c = f";
        proves(
            &env,
            Rule::DataInj,
            &["Tri_b(a, b, c) = Tri_b(d, e, f)"],
            all,
        )
        .expect("three fields are three equalities");
        let dropped = proves(
            &env,
            Rule::DataInj,
            &["Tri_b(a, b, c) = Tri_b(d, e, f)"],
            "a = d && b = e",
        );
        assert!(
            dropped.is_err(),
            "a conclusion dropping the third field was accepted"
        );
    }

    /// Two constructors are two terms: `data_disjoint` yields `false` from their equality, and each
    /// of the two other pairings is the other rule's reading and not this one's.
    #[test]
    fn two_constructors_are_disjoint() {
        let env = env(TRI);
        proves(
            &env,
            Rule::DataDisjoint,
            &["Tri_b(a, b, c) = Tri_a"],
            "false",
        )
        .expect("two constructors are apart");
        assert!(
            proves(
                &env,
                Rule::DataDisjoint,
                &["Tri_b(a, b, c) = Tri_b(d, e, f)"],
                "false"
            )
            .is_err(),
            "disjointness of one constructor was accepted"
        );
        assert!(
            proves(
                &env,
                Rule::DataInj,
                &["Tri_b(a, b, c) = Tri_a"],
                "a = d && b = e && c = f"
            )
            .is_err(),
            "injectivity of two constructors was accepted"
        );
        assert!(
            proves(&env, Rule::DataInj, &["Tri_a = Tri_a"], "false").is_err(),
            "a constructor of no field concluded something"
        );
    }

    /// The principle reads one given per constructor, at every field the clause writes: the base is `P`
    /// at the nullary one, the step binds three fields and assumes `P` at each.
    #[test]
    fn the_principle_reads_one_given_per_constructor() {
        let env = env(TRI);
        let base = "Tri_a = Tri_a";
        let step = "all f0 in Tri: all f1 in Tri: all f2 in Tri: f0 = f0 => f1 = f1 => f2 = f2 \
                    => Tri_b(f0, f1, f2) = Tri_b(f0, f1, f2)";
        derives(&env, &[base, step], "u = u", "all u in Tri: u = u")
            .expect("two givens are the two constructors");
        let short = derives(&env, &[base], "u = u", "all u in Tri: u = u");
        assert!(
            short
                .as_ref()
                .is_err_and(|reason| reason.contains("declares 2 constructor(s)")),
            "{short:?}"
        );
    }

    /// The principle at a parameter: the given binds the payload over `A`, the recursive fields over
    /// the sort, and the conclusion is at `Tree(A)`.
    #[test]
    fn the_principle_states_at_a_declaration_parameter() {
        let env = env("data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n");
        let base = "Tree_leaf = Tree_leaf";
        let step = "all f0 in Tree(A): all f1 in A: all f2 in Tree(A): f0 = f0 => f2 = f2 => \
                    Tree_node(f0, f1, f2) = Tree_node(f0, f1, f2)";
        derives(&env, &[base, step], "u = u", "all u in Tree(A): u = u")
            .expect("a parameter is the set its elements belong to");
        // A given that writes the payload over another set is not the given the declaration states.
        let elsewhere = "all f0 in Tree(A): all f1 in Tree: all f2 in Tree(A): f0 = f0 => f2 = f2 => \
                         Tree_node(f0, f1, f2) = Tree_node(f0, f1, f2)";
        let refused = derives(&env, &[base, elsewhere], "u = u", "all u in Tree(A): u = u");
        assert!(
            refused
                .as_ref()
                .is_err_and(|reason| reason.contains("Tree_node's field is written A")),
            "{refused:?}"
        );
    }

    /// The principle's argument is a statement: a term written for `P` is refused, not read.
    #[test]
    fn the_principle_takes_a_formula() {
        let env = env(TRI);
        let written: Vec<Formula> = [
            "Tri_a = Tri_a",
            "all f0 in Tri: all f1 in Tri: all f2 in Tri: f0 = f0 => f1 = f1 => f2 = f2 => Tri_b(f0, \
             f1, f2) = Tri_b(f0, f1, f2)",
        ]
        .map(formula)
        .to_vec();
        let statement = formula("all u in Tri: u = u");
        let arguments = [Argument {
            param: "P".to_owned(),
            value: Value::Term(Term::Int(1)),
        }];
        let (scope, sorts) = (Scope::default(), Sorts::default());
        let facts = Facts::new(
            Rule::DataInduction,
            &written,
            &[],
            &arguments,
            &env,
            &scope,
            &sorts,
        )
        .written(&written, &statement);
        let refused = check(&facts, &statement);
        assert!(
            refused
                .as_ref()
                .is_err_and(|reason| reason.contains("takes a statement for P")),
            "{refused:?}"
        );
    }
}
