//! A qualified sort name: `name::name::…`, resolved against the module tree and the declared sorts and
//! rewritten to the name the kernel keys the declaration by. A sort position reads a keyword before
//! any name, so `Seq`, the built-in family there, is named this way at a use site.

use std::collections::BTreeSet;

use ast::{
    Argument, Atom, Bind, Body, Decl, Def, FBind, Formula, Justification, LemmaBody, Param, Proof,
    SortName, TBind, Term,
};
use modules::{Layout, Module, Named, Start};

/// Resolve every qualified sort name the tree writes: one pass reads the sorts the modules of `files`
/// declare, and the next rewrites each file.s declarations against the tree `layout` lays out.
pub fn resolve(files: &mut [(Module, &mut Vec<Decl>)], layout: &Layout) -> Result<(), String> {
    let mut sorts: BTreeSet<(String, String)> = BTreeSet::new();
    for (module, declarations) in files.iter() {
        for declaration in declarations.iter() {
            match declaration {
                Decl::Data(data) => {
                    sorts.insert((module.to_string(), data.name.clone()));
                }
                Decl::Quotient(quotient) => {
                    sorts.insert((module.to_string(), quotient.name.clone()));
                }
                Decl::Alias(alias) => {
                    sorts.insert((module.to_string(), alias.name.clone()));
                }
                _ => {}
            }
        }
    }
    for (module, declarations) in files.iter_mut() {
        names(declarations, &mut |name| {
            written(layout, module, name, &sorts)
        })
        .map_err(|reason| format!("{module}: {reason}"))?;
    }
    Ok(())
}

/// The declared sort a qualified name writes: the path's module, which the tree lays out and which
/// must declare a sort of the last segment's name.
fn written(
    layout: &Layout,
    module: &Module,
    name: &str,
    sorts: &BTreeSet<(String, String)>,
) -> Result<Option<String>, String> {
    if !name.contains("::") {
        return Ok(None);
    }
    let segments: Vec<String> = name.split("::").map(ToOwned::to_owned).collect();
    if segments.iter().any(String::is_empty) {
        return Err(format!("`{name}` writes no module path"));
    }
    let resolved = layout.resolve(
        module,
        &Named {
            start: Start::Crate,
            segments,
        },
    )?;
    if !sorts.contains(&(resolved.module.to_string(), resolved.symbol.clone())) {
        return Err(format!(
            "`{name}` names {}, which declares no sort {}",
            resolved.module, resolved.symbol
        ));
    }
    Ok(Some(resolved.symbol))
}

/// Every sort and term name these declarations write, rebuilt by `replace`: a qualified name is a sort
/// position.s or a term.s, and a term stands in a statement, an arm, a premise, a step and a citation.s
/// argument alike, so the walk reaches every one of them.
fn names(
    declarations: &mut [Decl],
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    for declaration in declarations {
        match declaration {
            Decl::Def(def) => definition(def, replace)?,
            Decl::Lemma(lemma) => {
                parameters(&mut lemma.params, replace)?;
                for given in &mut lemma.given {
                    formula(&mut given.formula, replace)?;
                }
                formula(&mut lemma.prove, replace)?;
                match &mut lemma.body {
                    LemmaBody::Proof(proof) | LemmaBody::Both { proof, .. } => {
                        proof_block(proof, replace)?;
                    }
                    LemmaBody::Import(_) | LemmaBody::Axiom => {}
                }
            }
            Decl::Symbol(symbol) => {
                for sort in &mut symbol.arguments {
                    sort_name(sort, replace)?;
                }
                sort_name(&mut symbol.result, replace)?;
            }
            Decl::Predicate(predicate) => {
                for sort in &mut predicate.arguments {
                    sort_name(sort, replace)?;
                }
            }
            Decl::Data(data) => {
                for index in &mut data.indices {
                    sort_name(&mut index.sort, replace)?;
                }
                for constructor in &mut data.constructors {
                    for constraint in &mut constructor.constraints {
                        term(&mut constraint.value, replace)?;
                    }
                    for field in &mut constructor.fields {
                        sort_name(&mut field.sort, replace)?;
                    }
                }
            }
            Decl::Function(function) => {
                parameters(&mut function.params, replace)?;
                if let Some(result) = &mut function.result {
                    sort_name(result, replace)?;
                }
                for arm in &mut function.arms {
                    body(&mut arm.body, replace)?;
                }
            }
            Decl::Relation(relation) => {
                parameters(&mut relation.params, replace)?;
                for clause in &mut relation.clauses {
                    for premise in &mut clause.premises {
                        formula(premise, replace)?;
                    }
                    for argument in &mut clause.args {
                        term(argument, replace)?;
                    }
                }
            }
            Decl::Quotient(quotient) => {
                for parameter in &mut quotient.value_params {
                    sort_name(&mut parameter.sort, replace)?;
                }
                sort_name(&mut quotient.base, replace)?;
                formula(&mut quotient.refl.statement, replace)?;
                formula(&mut quotient.symm.statement, replace)?;
                formula(&mut quotient.trans.statement, replace)?;
                if let Some(canon) = &mut quotient.canon {
                    formula(&mut canon.exists.statement, replace)?;
                    formula(&mut canon.unique.statement, replace)?;
                }
            }
            Decl::Alias(alias) => {
                sort_name(&mut alias.target, replace)?;
            }
            Decl::Opaque(_) | Decl::Carrier(_) | Decl::Module(_) | Decl::Use(_) => {}
        }
    }
    Ok(())
}

fn sort_name(
    sort: &mut SortName,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    match sort {
        SortName::Seq(inner) | SortName::Set(inner) => sort_name(inner, replace),
        SortName::Product(left, right) => {
            sort_name(left, replace)?;
            sort_name(right, replace)
        }
        SortName::Opaque(name) => named(name, replace),
        SortName::Applied(name, arguments) => {
            named(name, replace)?;
            for argument in arguments {
                sort_name(argument, replace)?;
            }
            Ok(())
        }
        SortName::Indexed(name, arguments, terms) => {
            named(name, replace)?;
            for argument in arguments {
                sort_name(argument, replace)?;
            }
            for index in terms {
                term(index, replace)?;
            }
            Ok(())
        }
        SortName::Int | SortName::Rat | SortName::Real | SortName::Complex | SortName::Any => {
            Ok(())
        }
    }
}

fn named(
    name: &mut String,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    if let Some(resolved) = replace(name)? {
        *name = resolved;
    }
    Ok(())
}

fn parameters(
    params: &mut [Param],
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    for param in params {
        if let Param::Value {
            sort: Some(sort), ..
        } = param
        {
            sort_name(sort, replace)?;
        }
    }
    Ok(())
}

fn definition(
    def: &mut Def,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    parameters(&mut def.params, replace)?;
    if let Some(sort) = &mut def.result {
        sort_name(sort, replace)?;
    }
    body(&mut def.body, replace)
}

fn body(
    body: &mut Body,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    match body {
        Body::Formula(inner) => formula(inner, replace),
        Body::Term(inner) => term(inner, replace),
    }
}

fn proof_block(
    proof: &mut Proof,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    for local in &mut proof.locals {
        definition(local, replace)?;
    }
    for step in &mut proof.steps {
        formula(&mut step.statement, replace)?;
        match &mut step.justification {
            Justification::Rule {
                terms, arguments, ..
            } => {
                for held in terms {
                    term(held, replace)?;
                }
                arguments_of(arguments, replace)?;
            }
            Justification::Cite { arguments, .. } => arguments_of(arguments, replace)?,
            Justification::Block {
                blocks, arguments, ..
            } => {
                arguments_of(arguments, replace)?;
                for block in blocks {
                    proof_block(block, replace)?;
                }
            }
            Justification::Invoked { .. } => {}
        }
    }
    Ok(())
}

fn arguments_of(
    arguments: &mut [Argument],
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    for argument in arguments {
        match &mut argument.value {
            ast::Value::Term(held) => term(held, replace)?,
            ast::Value::Formula(held) => formula(held, replace)?,
        }
    }
    Ok(())
}

fn formula(
    stated: &mut Formula,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    match stated {
        Formula::Atom(atom) => match atom {
            Atom::Eq(left, right) | Atom::Lt(left, right) | Atom::In(left, right) => {
                term(left, replace)?;
                term(right, replace)
            }
            Atom::Call(name, args) => {
                named(name, replace)?;
                for argument in args {
                    term(argument, replace)?;
                }
                Ok(())
            }
            Atom::Falsum => Ok(()),
        },
        Formula::Not(inner) => formula(inner, replace),
        Formula::And(left, right) | Formula::Or(left, right) | Formula::Imply(left, right) => {
            formula(left, replace)?;
            formula(right, replace)
        }
        Formula::All(bind) | Formula::Some(bind) => bind_of(bind, replace),
        Formula::Let(bind) => {
            term(&mut bind.value, replace)?;
            formula(&mut bind.body, replace)
        }
    }
}

fn bind_of(
    bind: &mut Bind,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    term(&mut bind.set, replace)?;
    formula(&mut bind.body, replace)
}

fn term(
    held: &mut Term,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    match held {
        Term::Var(name) | Term::Opaque(name) => named(name, replace),
        Term::Call(name, args) | Term::Apply(name, args) => {
            named(name, replace)?;
            for argument in args {
                term(argument, replace)?;
            }
            Ok(())
        }
        Term::Add(left, right)
        | Term::Mul(left, right)
        | Term::Sub(left, right)
        | Term::Union(left, right)
        | Term::Inter(left, right)
        | Term::PairSet(left, right)
        | Term::Pair(left, right)
        | Term::Cons(left, right)
        | Term::Append(left, right)
        | Term::Repeat(left, right) => {
            term(left, replace)?;
            term(right, replace)
        }
        Term::Nth(left, right, fallback) => {
            term(left, replace)?;
            term(right, replace)?;
            term(fallback, replace)
        }
        Term::Power(inner)
        | Term::Universe(inner)
        | Term::SUnion(inner)
        | Term::Product(inner)
        | Term::Length(inner) => term(inner, replace),
        Term::Seq(sort) => sort_name(sort, replace),
        Term::Gfold(a, b, c, d) => {
            term(a, replace)?;
            term(b, replace)?;
            term(c, replace)?;
            term(d, replace)
        }
        Term::Powers(a, b, c, d, e) => {
            term(a, replace)?;
            term(b, replace)?;
            term(c, replace)?;
            term(d, replace)?;
            term(e, replace)
        }
        Term::OfFn(count, index) => {
            term(count, replace)?;
            tbind(index, replace)
        }
        Term::Filter(sequence, entry) => {
            term(sequence, replace)?;
            fbind(entry, replace)
        }
        Term::The(described, fallback) => {
            fbind(described, replace)?;
            term(fallback, replace)
        }
        Term::Cond(condition, first, second) => {
            formula(condition, replace)?;
            term(first, replace)?;
            term(second, replace)
        }
        Term::Fold(sequence, identity, bind) => {
            term(sequence, replace)?;
            term(identity, replace)?;
            term(&mut bind.body, replace)
        }
        Term::Match(scrutinee, arms) => {
            term(scrutinee, replace)?;
            for arm in arms {
                term(&mut arm.term, replace)?;
            }
            Ok(())
        }
        Term::Let(bind) => {
            term(&mut bind.value, replace)?;
            term(&mut bind.body, replace)
        }
        Term::Comprehend(bind) => bind_of(bind, replace),
        Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Empty
        | Term::Absurd
        | Term::Nil => Ok(()),
    }
}

fn tbind(
    bind: &mut TBind,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    term(&mut bind.body, replace)
}

fn fbind(
    bind: &mut FBind,
    replace: &mut dyn FnMut(&str) -> Result<Option<String>, String>,
) -> Result<(), String> {
    formula(&mut bind.body, replace)
}

#[cfg(test)]
mod tests {
    use ast::{Decl, SortName, Term};
    use modules::{Layout, Module, Source};

    use super::resolve;

    /// The tree one test builds: a root, and the modules it reaches.
    fn tree(files: &[(&str, &str)]) -> Layout {
        let sources = files
            .iter()
            .map(|(path, text)| {
                let declarations = crate::parse_file(text).expect("a file");
                let mut provides = Vec::new();
                let mut declares = Vec::new();
                for declaration in &declarations {
                    if let Some(name) = declaration.name() {
                        provides.push(name.to_owned());
                    }
                    if let Decl::Module(name) = declaration {
                        declares.push(name.clone());
                    }
                }
                Source {
                    path: (*path).to_owned(),
                    provides,
                    declares,
                    uses: Vec::new(),
                }
            })
            .collect();
        Layout::build("main.ledger", sources).expect("a tree")
    }

    /// A sort whose name is also a keyword: `data Seq(A)` declares `Seq`, and every line that names it
    /// in a sort or a term position writes `a::Seq`, which is the declaration's own name after
    /// the tree is read.
    const DECLARING: &str = "data Seq(A) = nil | cons(A, Seq(A))\n";

    const NAMING: &str = "\
def Length(l : a::Seq) : Int =
  match l with
  | nil => 0
  | cons(x, xs) => 1 + Length(xs)
";

    /// The root the two modules hang from.
    fn root_only() -> Layout {
        tree(&[
            ("main.ledger", "mod a;\nmod b;\n"),
            ("a.ledger", ""),
            ("b.ledger", ""),
        ])
    }

    /// A qualified sort name is the declared sort's own name once the tree is read: in a parameter's
    /// sort, and in the set a quantifier ranges over.
    #[test]
    fn a_qualified_sort_name_is_the_declared_sort() {
        let layout = tree(&[
            ("main.ledger", "mod a;\nmod b;\n"),
            ("a.ledger", DECLARING),
            ("b.ledger", NAMING),
        ]);
        let mut a = crate::parse_file(DECLARING).expect("a file");
        let mut b = crate::parse_file(NAMING).expect("a file");
        let mut files = vec![
            (Module::root().child("a"), &mut a),
            (Module::root().child("b"), &mut b),
        ];
        resolve(&mut files, &layout).expect("the sorts resolve");
        let Decl::Function(function) = &b[0] else {
            panic!("a definition")
        };
        let ast::Param::Value {
            sort: Some(sort), ..
        } = &function.params[0]
        else {
            panic!("a sorted parameter")
        };
        assert_eq!(sort, &SortName::Opaque("Seq".to_owned()));
    }

    /// A path that names no module, a module that declares no sort of that name, and a path that is
    /// not one, are refused with the path in the sentence.
    #[test]
    fn a_path_that_names_no_declared_sort_is_refused() {
        let layout = root_only();
        for (text, reason) in [
            (
                "def F(l : a::Missing) : Int =\n  match l with\n  | nil => 0\n",
                "declares no Missing, so `crate::a::Missing` names nothing",
            ),
            (
                "def F(l : nowhere::Seq) : Int =\n  match l with\n  | nil => 0\n",
                "which no file is",
            ),
        ] {
            let mut declarations = crate::parse_file(text).expect("a file");
            let mut files = vec![(Module::root().child("b"), &mut declarations)];
            let refused = resolve(&mut files, &layout).expect_err("the sort does not resolve");
            assert!(refused.contains(reason), "{refused}");
        }
    }

    /// A term position reads the same path, so the set a quantifier ranges over is the declared sort's
    /// and not the built-in `Seq` the keyword alone names.
    #[test]
    fn a_qualified_set_is_the_declared_sort_s_set() {
        let layout = tree(&[
            ("main.ledger", "mod a;\nmod b;\n"),
            ("a.ledger", DECLARING),
            ("b.ledger", ""),
        ]);
        let text = "lemma Every:\n  prove: all u in a::Seq: u = u\n  proof:\n    1. all u in a::Seq: u = u by all_intro\n      2. u in a::Seq by intro\n      3. u = u by eq_refl\n      end\n";
        let mut a = crate::parse_file(DECLARING).expect("a file");
        let mut b = crate::parse_file(text).expect("a file");
        let module = Module::root().child("b");
        let mut files = vec![(Module::root().child("a"), &mut a), (module, &mut b)];
        resolve(&mut files, &layout).expect("the set resolves");
        let Decl::Lemma(lemma) = &b[0] else {
            panic!("a lemma")
        };
        let ast::Formula::All(bind) = &lemma.prove else {
            panic!("a statement")
        };
        assert_eq!(bind.set, Term::Var("Seq".to_owned()));
    }
}
