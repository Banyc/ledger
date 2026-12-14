//! Definitions by structural recursion: the equations a `def` with a `match` states, the check that
//! every recursive call is on a field of the matched value, and the rewrite those equations are.
//! `docs/shape.md` §2.4 states what such a definition is and what it trusts.

use std::collections::BTreeMap;

use ast::{Arm, Atom, Bind, Data, FBind, Formula, Function, Name, Param, TBind, Term};

use crate::datatype::Datatypes;
use crate::env::sort_of_name;
use crate::sort::Sort;
use crate::subst::{Fresh, instantiate_term};

/// The sorts a definition takes and the sort it returns, as the kernel holds them: a definition is a
/// term former of exactly this signature, and an application of it is read against it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub arguments: Vec<Sort>,
    pub result: Sort,
}

/// Every definition by structural recursion a replay accepted, keyed by the name it was written at.
#[derive(Default)]
pub struct Functions {
    registered: BTreeMap<Name, Registered>,
}

struct Registered {
    signature: Signature,
    /// The parameters in the order the definition writes them, which the rewrite supplies.
    params: Vec<Name>,
    /// The position among the parameters of the one the `match` reads.
    matched: usize,
    /// The declaration of the sort the `match` reads: its clauses type the arms' binders.
    data: Data,
    arms: Vec<(usize, Arm)>,
}

impl Functions {
    /// Whether the name is a definition by structural recursion.
    pub fn contains(&self, name: &str) -> bool {
        self.registered.contains_key(name)
    }

    /// The signature a definition was declared with, and `None` for a name that is not one.
    pub fn signature(&self, name: &str) -> Option<&Signature> {
        self.registered.get(name).map(|held| &held.signature)
    }

    /// Record one definition and the equations its arms state, refusing one whose recursive call is
    /// not on a field of the matched value: that is what makes it total, and a call on anything else
    /// is a recursion with no measure to decrease.
    pub fn declare(&mut self, function: &Function, datatypes: &Datatypes) -> Result<(), String> {
        let name = function.name.as_str();
        for param in &function.params {
            let Param::Value { name, sort } = param else {
                return Err(format!(
                    "{name} is a predicate parameter, and a definition takes values"
                ));
            };
            if sort.is_none() {
                return Err(format!(
                    "{name} has no sort, and a definition's parameter declares the sort it takes"
                ));
            }
        }
        let Some(matched) = function.matched_position() else {
            return Err(format!(
                "{} matches on {}, and a definition matches on one of its parameters",
                name, function.matched
            ));
        };
        let Param::Value {
            sort: Some(ast::SortName::Opaque(sort)),
            ..
        } = &function.params[matched]
        else {
            return Err(format!(
                "{name} matches on {}, whose sort is no declared inductive sort",
                function.matched
            ));
        };
        let Some(data) = datatypes.sort(sort) else {
            return Err(format!(
                "{name} matches on {}, whose sort {sort} is no declared inductive sort",
                function.matched
            ));
        };
        let data = data.clone();
        let mut arms: Vec<(usize, Arm)> = Vec::with_capacity(function.arms.len());
        for arm in &function.arms {
            let Some(constructor) = data
                .constructors
                .iter()
                .position(|clause| clause.name == arm.constructor)
            else {
                return Err(format!(
                    "{} is no constructor of {}, and an arm is written for one",
                    arm.constructor, data.name
                ));
            };
            if arms.iter().any(|(held, _)| *held == constructor) {
                return Err(format!(
                    "{} is written twice, and one constructor of {} is one arm",
                    arm.constructor, data.name
                ));
            }
            let clause = &data.constructors[constructor];
            if clause.fields.len() != arm.binders.len() {
                return Err(format!(
                    "{} carries {} field(s), and this arm binds {}",
                    arm.constructor,
                    clause.fields.len(),
                    arm.binders.len()
                ));
            }
            check_arm(function, &data, constructor, arm, self)?;
            arms.push((constructor, arm.clone()));
        }
        if arms.len() != data.constructors.len() {
            return Err(format!(
                "{name} matches on {} and writes {} arm(s), and the declaration has {} clause(s)",
                data.name,
                arms.len(),
                data.constructors.len()
            ));
        }
        let mut arguments = Vec::with_capacity(function.params.len());
        let mut params = Vec::with_capacity(function.params.len());
        for param in &function.params {
            let Param::Value {
                name,
                sort: Some(sort),
            } = param
            else {
                unreachable!("every parameter's sort is read above")
            };
            arguments.push(sort_of_name(sort));
            params.push(name.clone());
        }
        self.registered.insert(
            function.name.clone(),
            Registered {
                signature: Signature {
                    arguments,
                    result: sort_of_name(&function.result),
                },
                params,
                matched,
                data,
                arms,
            },
        );
        Ok(())
    }

    /// Forget a definition, for the one an arm's sort then refused: nothing a later declaration reads
    /// may see it.
    pub fn forget(&mut self, name: &str) {
        self.registered.remove(name);
    }

    /// The term with every application of a definition rewritten by its equations: the matched
    /// argument's constructor picks the arm, the binders take its fields, and the parameters take the
    /// application's other arguments. A matched argument that is no constructor application stays.
    pub fn rewrite(&self, term: &Term) -> Result<Term, String> {
        rebuild(term, &mut |held| self.step(held))
    }

    fn step(&self, held: &Term) -> Result<Term, String> {
        let Term::Call(name, args) = held else {
            return Ok(held.clone());
        };
        let Some(registered) = self.registered.get(name) else {
            return Ok(held.clone());
        };
        if args.len() != registered.signature.arguments.len() {
            return Err(format!(
                "{name} takes {} argument(s), and this application supplies {}",
                registered.signature.arguments.len(),
                args.len()
            ));
        }
        let Some((arm, fields)) = registered.matching(&args[registered.matched]) else {
            return Ok(held.clone());
        };
        let formals: Vec<(&str, &Term)> = registered
            .params
            .iter()
            .map(String::as_str)
            .zip(args.iter())
            .chain(arm.binders.iter().map(String::as_str).zip(fields.iter()))
            .collect();
        let body = instantiate_term(&arm.body, &formals, &mut Fresh::default())?;
        self.rewrite(&body)
    }
}

impl Registered {
    /// The arm the matched argument picks, and the fields the argument carries, or `None` for an
    /// argument that is no constructor application of the matched sort.
    fn matching<'a>(&'a self, argument: &Term) -> Option<(&'a Arm, Vec<Term>)> {
        let (called, fields) = match argument {
            Term::Call(called, fields) => (called, fields.clone()),
            Term::Var(called) => (called, Vec::new()),
            _ => return None,
        };
        let constructor = self
            .data
            .constructors
            .iter()
            .position(|clause| &self.data.term_name(clause) == called)?;
        let (_, arm) = self.arms.iter().find(|(index, _)| *index == constructor)?;
        Some((arm, fields))
    }
}

/// The fields of the clause at `constructor`, split into the ones the match recurses into and the
/// rest, in the declaration's order.
fn split_fields(data: &Data, constructor: usize) -> (Vec<usize>, Vec<usize>) {
    let clause = &data.constructors[constructor];
    let (mut recursive, mut payload) = (Vec::new(), Vec::new());
    for (position, field) in clause.fields.iter().enumerate() {
        if field.recurs(data) {
            recursive.push(position);
        } else {
            payload.push(position);
        }
    }
    (recursive, payload)
}

/// The sentence the two refusals share: which fields of the matched clause a recursive call may take.
fn recursion(data: &Data, constructor: usize, arm: &Arm) -> String {
    let clause = &data.constructors[constructor];
    let (recursive, _) = split_fields(data, constructor);
    let names: Vec<Name> = recursive
        .iter()
        .map(|position| arm.binders[*position].clone())
        .collect();
    match names.len() {
        0 => format!("{} has no recursive field", clause.name),
        1 => format!("{}'s recursive field is {}", clause.name, names[0]),
        _ => format!(
            "{}'s recursive fields are {}",
            clause.name,
            names.join(" and ")
        ),
    }
}

/// Every call to the definition in the arm is on a field of the matched value of the same sort. A
/// call to another definition is no recursive call: that definition is total where it was declared,
/// and its own argument's sort is what `sort_of` reads.
fn check_arm(
    function: &Function,
    data: &Data,
    constructor: usize,
    arm: &Arm,
    functions: &Functions,
) -> Result<(), String> {
    let name = function.name.as_str();
    let arity = function.params.len();
    let matched = function
        .matched_position()
        .expect("a definition the caller matched a parameter of positions that parameter");
    let clause = &data.constructors[constructor];
    let (recursive, _) = split_fields(data, constructor);
    let recursed = |binder: &str| {
        arm.binders
            .iter()
            .enumerate()
            .position(|(position, held)| held == binder && recursive.contains(&position))
    };
    let mut visit = |held: &Term| -> Result<Term, String> {
        match held {
            Term::Call(called, args) if called == name => {
                if args.len() != arity {
                    return Err(format!(
                        "{name} takes {arity} argument(s), and `{held}` supplies {}",
                        args.len()
                    ));
                }
                let argument = &args[matched];
                if let Term::Var(binder) = argument
                    && recursed(binder).is_some()
                {
                    return Ok(held.clone());
                }
                let what = match argument {
                    Term::Var(binder) => match arm.binders.iter().position(|held| held == binder) {
                        Some(position) => format!(
                            "`{binder}` is {}'s field of sort {}, and",
                            clause.name,
                            clause.fields[position].text()
                        ),
                        None => "the call's argument is no field the arm binds, and".to_owned(),
                    },
                    Term::Call(built, _)
                        if data
                            .constructors
                            .iter()
                            .any(|clause| data.term_name(clause) == *built) =>
                    {
                        format!("`{built}` is a term this arm builds, and")
                    }
                    _ => "the call's argument is no field the arm binds, and".to_owned(),
                };
                Err(format!(
                    "{name}'s call `{held}` is not on a field of {}: {what} {}",
                    data.name,
                    recursion(data, constructor, arm)
                ))
            }
            Term::Var(called) if called == name || functions.contains(called) => Err(format!(
                "{called} is a definition, so it is applied to its arguments and never named alone"
            )),
            _ => Ok(held.clone()),
        }
    };
    rebuild(&arm.body, &mut visit)?;
    Ok(())
}

/// The term with every subterm rebuilt by `transform`, bottom-up, and every term a statement it holds
/// rebuilt too: the one traversal a walk over a term reads. A node `transform` returns is not walked
/// again, so a rewrite that builds a strictly smaller term terminates.
fn rebuild(
    term: &Term,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Term, String> {
    let built = match term {
        Term::Call(name, args) => Term::Call(name.clone(), rebuilt(args, transform)?),
        Term::Apply(name, args) => Term::Apply(name.clone(), rebuilt(args, transform)?),
        Term::Add(left, right) => Term::Add(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Mul(left, right) => Term::Mul(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Sub(left, right) => Term::Sub(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Union(left, right) => Term::Union(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Inter(left, right) => Term::Inter(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Power(inner) => Term::Power(rebuild(inner, transform)?.boxed()),
        Term::SUnion(inner) => Term::SUnion(rebuild(inner, transform)?.boxed()),
        Term::PairSet(left, right) => Term::PairSet(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Pair(left, right) => Term::Pair(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Comprehend(bind) => Term::Comprehend(Box::new(rebuilt_bind(bind, transform)?)),
        Term::Cons(head, tail) => Term::Cons(
            rebuild(head, transform)?.boxed(),
            rebuild(tail, transform)?.boxed(),
        ),
        Term::Nth(list, index) => Term::Nth(
            rebuild(list, transform)?.boxed(),
            rebuild(index, transform)?.boxed(),
        ),
        Term::Append(left, right) => Term::Append(
            rebuild(left, transform)?.boxed(),
            rebuild(right, transform)?.boxed(),
        ),
        Term::Repeat(head, count) => Term::Repeat(
            rebuild(head, transform)?.boxed(),
            rebuild(count, transform)?.boxed(),
        ),
        Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
            rebuild(carrier, transform)?.boxed(),
            rebuild(op, transform)?.boxed(),
            rebuild(identity, transform)?.boxed(),
            rebuild(sequence, transform)?.boxed(),
        ),
        Term::Powers(carrier, op, identity, head, count) => Term::Powers(
            rebuild(carrier, transform)?.boxed(),
            rebuild(op, transform)?.boxed(),
            rebuild(identity, transform)?.boxed(),
            rebuild(head, transform)?.boxed(),
            rebuild(count, transform)?.boxed(),
        ),
        Term::OfFn(count, index) => Term::OfFn(
            rebuild(count, transform)?.boxed(),
            Box::new(TBind {
                var: index.var.clone(),
                body: rebuild(&index.body, transform)?.boxed(),
            }),
        ),
        Term::Filter(sequence, entry) => Term::Filter(
            rebuild(sequence, transform)?.boxed(),
            Box::new(FBind {
                var: entry.var.clone(),
                body: rebuilt_formula(&entry.body, transform)?.boxed(),
            }),
        ),
        Term::The(described) => Term::The(Box::new(FBind {
            var: described.var.clone(),
            body: rebuilt_formula(&described.body, transform)?.boxed(),
        })),
        Term::Cond(condition, first, second) => Term::Cond(
            rebuilt_formula(condition, transform)?.boxed(),
            rebuild(first, transform)?.boxed(),
            rebuild(second, transform)?.boxed(),
        ),
        Term::Product(inner) => Term::Product(rebuild(inner, transform)?.boxed()),
        Term::Length(inner) => Term::Length(rebuild(inner, transform)?.boxed()),
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Seq(_)
        | Term::Nil => term.clone(),
    };
    transform(&built)
}

fn rebuilt(
    items: &[Term],
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Vec<Term>, String> {
    let mut rebuilt = Vec::with_capacity(items.len());
    for item in items {
        rebuilt.push(rebuild(item, transform)?);
    }
    Ok(rebuilt)
}

fn rebuilt_bind(
    bind: &Bind,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Bind, String> {
    Ok(Bind {
        var: bind.var.clone(),
        set: rebuild(&bind.set, transform)?,
        body: rebuilt_formula(&bind.body, transform)?.boxed(),
    })
}

fn rebuilt_formula(
    formula: &Formula,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Formula, String> {
    Ok(match formula {
        Formula::Atom(atom) => Formula::Atom(rebuilt_atom(atom, transform)?),
        Formula::Not(inner) => Formula::Not(rebuilt_formula(inner, transform)?.boxed()),
        Formula::And(left, right) => Formula::And(
            rebuilt_formula(left, transform)?.boxed(),
            rebuilt_formula(right, transform)?.boxed(),
        ),
        Formula::Or(left, right) => Formula::Or(
            rebuilt_formula(left, transform)?.boxed(),
            rebuilt_formula(right, transform)?.boxed(),
        ),
        Formula::Imply(left, right) => Formula::Imply(
            rebuilt_formula(left, transform)?.boxed(),
            rebuilt_formula(right, transform)?.boxed(),
        ),
        Formula::All(bind) => Formula::All(rebuilt_bind(bind, transform)?),
        Formula::Some(bind) => Formula::Some(rebuilt_bind(bind, transform)?),
    })
}

fn rebuilt_atom(
    atom: &Atom,
    transform: &mut dyn FnMut(&Term) -> Result<Term, String>,
) -> Result<Atom, String> {
    Ok(match atom {
        Atom::Eq(left, right) => Atom::Eq(rebuild(left, transform)?, rebuild(right, transform)?),
        Atom::Lt(left, right) => Atom::Lt(rebuild(left, transform)?, rebuild(right, transform)?),
        Atom::In(left, right) => Atom::In(rebuild(left, transform)?, rebuild(right, transform)?),
        Atom::Call(name, args) => Atom::Call(name.clone(), rebuilt(args, transform)?),
        Atom::Falsum => Atom::Falsum,
    })
}

#[cfg(test)]
mod tests {
    use ast::{Decl, Term};

    use crate::check;
    use crate::env::{Env, Quiet};
    use crate::sort::Sorts;

    const LIST: &str = "\
data List(A) = nil | cons(A, List(A))

def Length(l : List) : Int =
  match l with
  | nil => 0
  | cons(x, xs) => 1 + Length(xs)
";

    /// The two-argument shape: the second parameter is the nil arm's term and is carried through the
    /// step, so the rewrite has to supply both parameters and not the fields alone.
    const APPEND: &str = "\
data List(A) = nil | cons(A, List(A))

def Append(l : List, m : List) : List =
  match l with
  | nil => m
  | cons(x, xs) => List_cons(x, Append(xs, m))
";

    /// A definition whose step calls another definition, which is no recursive call: `Reverse`'s
    /// recursion is on the tail and `Append` is total where it stands.
    const REVERSE: &str = "\
data List(A) = nil | cons(A, List(A))

def Append(l : List, m : List) : List =
  match l with
  | nil => m
  | cons(x, xs) => List_cons(x, Append(xs, m))

def Reverse(l : List) : List =
  match l with
  | nil => List_nil
  | cons(x, xs) => Append(Reverse(xs), List_cons(x, List_nil))
";

    /// The declarations checked the way a replay checks them: the sort registered first, then the
    /// definition through the gate both backends read.
    fn env(text: &str) -> Env {
        let declarations = parse::parse_file(text).expect("the test text parses");
        let mut env = Env::default();
        for declaration in &declarations {
            if let Decl::Data(data) = declaration {
                env.declare_datatype(data).expect("the sort is declared");
            }
        }
        let mut sorts = Sorts::default();
        for declaration in &declarations {
            if let Decl::Function(function) = declaration {
                check::declare_function(&mut env, function, &mut sorts, &mut Quiet)
                    .expect("the definition is declared");
            }
        }
        env
    }

    fn refusal(text: &str) -> String {
        let declarations = parse::parse_file(text).expect("the test text parses");
        let mut env = Env::default();
        for declaration in &declarations {
            if let Decl::Data(data) = declaration {
                env.declare_datatype(data).expect("the sort is declared");
            }
        }
        let mut sorts = Sorts::default();
        let mut reason = None;
        for declaration in &declarations {
            if let Decl::Function(function) = declaration {
                reason = check::declare_function(&mut env, function, &mut sorts, &mut Quiet).err();
            }
        }
        reason.expect("the definition is refused")
    }

    fn call(name: &str, args: Vec<Term>) -> Term {
        Term::Call(name.to_owned(), args)
    }

    fn var(name: &str) -> Term {
        Term::Var(name.to_owned())
    }

    /// The equations are the two arms, and each holds by reduction: `Length(List_cons(x, xs))` is the
    /// cons's term with the tail's length still written, since `xs` is no constructor application.
    #[test]
    fn the_equations_reduce_by_the_arms() {
        let env = env(LIST);
        assert_eq!(
            env.normalize_term(&call("Length", vec![var("List_nil")]))
                .expect("the term reduces"),
            Term::Int(0)
        );
        assert_eq!(
            env.normalize_term(&call(
                "Length",
                vec![call("List_cons", vec![var("x"), var("xs")])]
            ))
            .expect("the term reduces"),
            Term::Add(
                Term::Int(1).boxed(),
                call("Length", vec![var("xs")]).boxed()
            )
        );
        // An open value is no reduction: the definition stays written.
        assert_eq!(
            env.normalize_term(&call("Length", vec![var("l")]))
                .expect("the term reduces"),
            call("Length", vec![var("l")])
        );
    }

    /// The equation the definition states and the one the rewrite reads are one list, read off the
    /// declaration the `match` names.
    #[test]
    fn the_equations_are_the_arms_in_the_declaration_s_order() {
        let declarations = parse::parse_file(LIST).expect("the test text parses");
        let Decl::Data(data) = &declarations[0] else {
            panic!("a declaration")
        };
        let Decl::Function(function) = &declarations[1] else {
            panic!("a definition")
        };
        let equations = function.equations(data);
        assert_eq!(equations.len(), 2);
        assert_eq!(equations[0].constructor, 0);
        assert_eq!(
            equations[0].left.to_string(),
            "List_nil",
            "a constructor of no field is the name alone"
        );
        assert_eq!(equations[0].right.to_string(), "0");
        assert_eq!(equations[1].constructor, 1);
        assert_eq!(equations[1].left.to_string(), "List_cons(x, xs)");
        assert_eq!(equations[1].right.to_string(), "1 + Length(xs)");
    }

    /// A recursive call on a term the arm builds, on the matched value itself, or on a field of
    /// another sort is refused at the declaration, naming the call and the field.
    #[test]
    fn a_recursion_that_is_not_on_a_field_is_refused() {
        let built = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => F(List_cons(x, xs))\n",
        );
        assert!(
            built.contains("F's call `F(List_cons(x, xs))` is not on a field of List")
                && built.contains("cons's recursive field is xs"),
            "{built}"
        );
        let whole = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => F(l)\n",
        );
        assert!(
            whole.contains("F's call `F(l)` is not on a field of List")
                && whole.contains("cons's recursive field is xs"),
            "{whole}"
        );
        let payload = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => F(x)\n",
        );
        assert!(
            payload.contains("`x` is cons's field of sort A")
                && payload.contains("cons's recursive field is xs"),
            "{payload}"
        );
    }

    /// A definition's parameter is in scope in every arm, so the arm's term is the parameter wherever
    /// the rewrite has no field to supply: `Append`'s nil arm is its second argument, and the rewrite
    /// reads it off the application rather than leaving the parameter's own name behind.
    #[test]
    fn an_arm_reads_the_parameters_the_application_supplies() {
        let env = env(APPEND);
        assert_eq!(
            env.normalize_term(&call("Append", vec![var("List_nil"), var("m")]))
                .expect("the term reduces"),
            var("m")
        );
        assert_eq!(
            env.normalize_term(&call("Append", vec![var("List_nil"), var("List_nil")]))
                .expect("the term reduces"),
            var("List_nil")
        );
        assert_eq!(
            env.normalize_term(&call(
                "Append",
                vec![call("List_cons", vec![var("x"), var("xs")]), var("m")]
            ))
            .expect("the term reduces"),
            call(
                "List_cons",
                vec![var("x"), call("Append", vec![var("xs"), var("m")])]
            )
        );
    }

    /// An application of the definition supplies one argument per parameter, and the matched one is
    /// the argument at the parameter the `match` names.
    #[test]
    fn an_application_supplies_every_parameter() {
        let short = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef Append(l : List, m : List) : List =\n  match l with\n  | nil => m\n  | cons(x, xs) => List_cons(x, Append(xs))\n",
        );
        assert!(
            short.contains("Append takes 2 argument(s), and `Append(xs)` supplies 1"),
            "{short}"
        );
    }

    /// A definition calls another definition: the call is total where that definition was declared,
    /// so the refusal a recursive call at a field earns does not reach it, and the other definition's
    /// arm rewrites inside this definition's step.
    #[test]
    fn a_definition_calls_another_definition() {
        let env = env(REVERSE);
        assert_eq!(
            env.normalize_term(&call(
                "Reverse",
                vec![call("List_cons", vec![var("x"), var("List_nil")])]
            ))
            .expect("the term reduces"),
            call("List_cons", vec![var("x"), var("List_nil")])
        );
        assert!(
            env.normalize_term(&call("Append", vec![var("List_nil"), var("m")]))
                .is_ok(),
            "the other definition is a term former"
        );
        let bare = refusal(
            "data List(A) = nil | cons(A, List(A))\n\ndef G(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => 1\n\ndef F(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => G\n",
        );
        assert!(
            bare.contains(
                "G is a definition, so it is applied to its arguments and never named alone"
            ),
            "{bare}"
        );
    }

    /// The declaration's other refusals: an arm count that is not the clause count, an arm whose term
    /// is not at the result sort, and a parameter that declares no sort.
    #[test]
    fn a_definition_is_refused_when_its_arms_do_not_match_the_declaration() {
        let short = refusal(
            "data Nat = zero | succ(Nat)\n\ndef Half(n : Nat) : Int =\n  match n with\n  | zero => 0\n",
        );
        assert!(
            short.contains("Half matches on Nat and writes 1 arm(s)")
                && short.contains("the declaration has 2 clause(s)"),
            "{short}"
        );
        let sorted = refusal(
            "data Nat = zero | succ(Nat)\n\ndef Half(n : Nat) : Int =\n  match n with\n  | zero => 0\n  | succ(m) => m\n",
        );
        assert!(
            sorted.contains("succ's arm is a Nat") && sorted.contains("Half's result is Int"),
            "{sorted}"
        );
        let unsorted = refusal(
            "data Nat = zero | succ(Nat)\n\ndef Half(n) : Int =\n  match n with\n  | zero => 0\n  | succ(m) => Half(m)\n",
        );
        assert!(
            unsorted.contains("n has no sort, and a definition's parameter declares the sort"),
            "{unsorted}"
        );
    }
}
