//! The Lean tree `--emit-lean` writes: one file per module, at the module's path, in the order the
//! replay checks a file's declarations, because Lean has no forward reference.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use ast::{Decl, Formula, Lemma, LemmaBody, Param, Predicate, Proof, SortName, Symbol};
use kernel::block::{self, Expectation, Frame};
use kernel::env::{Env, Quiet, Recorded, bind_params};
use kernel::schedule;
use kernel::sort::{Scope, Sort, Sorts};
use kernel::{Refusal, Site};

use crate::translate::{self, Collected, Ctx};
use crate::{Failure, Report, Request};

/// The prelude every emitted file imports: one opaque `Any` for the whole tree, and Mathlib, which is
/// where `Set`, `ℂ`, `𝒫` and the Lean tactics came from. A copy of `Any` per file would be a second
/// type.
const PRELUDE: &str = "\
/-
  The prelude every emitted file imports. `Any` is one opaque type for the whole tree, so a symbol
  of sort `Any` is one function; a type parameter per declaration would prove `False`.
-/
import Mathlib

/-- The ledger's opaque sort: a type with no equations, so an unbacked symbol keeps its freedom. -/
axiom Any : Type
";

/// The module name of the emitted prelude.
const PRELUDE_MODULE: &str = "Ledger.Prelude";

/// One file of a read tree: where it is, and what it says.
struct Read {
    path: PathBuf,
    declarations: Vec<Decl>,
}

/// A crate root and every file its `mod` lines reach.
struct Rooted {
    layout: modules::Layout,
    root: String,
    files: BTreeMap<String, Read>,
}

/// Write the Lean tree a certify request names.
pub fn tree(request: &Request, out: &Path) -> Result<Report, Failure> {
    let mut total: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut texts: Vec<(PathBuf, String)> = Vec::new();
    for root in request.roots {
        let rooted = read_tree(root)?;
        for (module, path) in rooted.layout.modules() {
            let lean = lean_name(
                module,
                &rooted.root,
                rooted.files.get(path).map(|read| &read.path),
            );
            let target = out.join(lean.replace('.', "/")).with_extension("lean");
            if let Some(held) = total.insert(target.clone(), lean.clone()) {
                return Err(Failure::Refused(vec![refusal(
                    &held,
                    &format!(
                        "{} names module {lean} a second time, and one emit directory holds one file \
                         of that name",
                        target.display()
                    ),
                )]));
            }
            let read = rooted
                .files
                .get(path)
                .expect("the layout names a file the walk read");
            let imports = imports(read, module, &lean);
            texts.push((target, module_text(read, &lean, &imports)?));
        }
    }
    let prelude = out
        .join(PRELUDE_MODULE.replace('.', "/"))
        .with_extension("lean");
    write(&prelude, PRELUDE)?;
    let mut modules = vec![prelude];
    for (target, text) in texts {
        write(&target, &text)?;
        modules.push(target);
    }
    modules.sort();
    modules.dedup();
    Ok(Report { modules })
}

fn write(target: &Path, text: &str) -> Result<(), Failure> {
    if let Some(parent) = target.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", parent.display())))?;
    }
    std::fs::write(target, text)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", target.display())))
}

/// The imports a module's file writes: the prelude, then the module of every `mod` it declares.
fn imports(read: &Read, module: &modules::Module, lean: &str) -> Vec<String> {
    let mut imports = vec![format!("import {PRELUDE_MODULE}")];
    for declaration in &read.declarations {
        let Decl::Module(child) = declaration else {
            continue;
        };
        // The root's children are named by their `mod` alone, because `crate` is dropped from the
        // module path; a child's children keep the parent's name in front.
        let child_lean = if module.is_root() {
            child.clone()
        } else {
            format!("{lean}.{child}")
        };
        imports.push(format!("import {child_lean}"));
    }
    imports
}

/// The Lean module name of a module: the layout's path with `crate` dropped, except that the root is
/// named by its file's stem, or by its directory's name when the file is a directory module.
fn lean_name(module: &modules::Module, root: &str, path: Option<&PathBuf>) -> String {
    if !module.is_root() {
        return module
            .to_string()
            .trim_start_matches("crate::")
            .replace("::", ".");
    }
    let file = path
        .and_then(|path| path.file_name())
        .and_then(|name| name.to_str())
        .unwrap_or(root);
    if file == modules::WIRING {
        return path
            .and_then(|path| path.parent())
            .and_then(|parent| parent.file_name())
            .and_then(|name| name.to_str())
            .unwrap_or(root)
            .to_owned();
    }
    Path::new(file)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or(root)
        .to_owned()
}

/// Read a root file and every file its `mod` lines reach. A root that declares no `mod` is a module
/// of its own and nothing beside it is read, because five roots under `lib/` sit beside files no
/// `mod` reaches.
fn read_tree(root: &Path) -> Result<Rooted, Failure> {
    let root = if root.is_dir() {
        root.join("main.ledger")
    } else {
        root.to_path_buf()
    };
    let directory = root
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let read = read_file(&root)?;
    let mut files = BTreeMap::new();
    let mut sources = Vec::new();
    let mut paths = Vec::new();
    if read
        .declarations
        .iter()
        .any(|declaration| matches!(declaration, Decl::Module(_)))
    {
        walk(&directory, &mut paths).map_err(Failure::Unreadable)?;
    } else {
        paths.push(root.clone());
    }
    for path in paths {
        let key = key(&path, &directory);
        let read = read_file(&path)?;
        sources.push(source(&key, &read.declarations));
        files.insert(key, read);
    }
    let root_key = key(&root, &directory);
    let layout = modules::Layout::build(&root_key, sources).map_err(|errors| {
        Failure::Unreadable(
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })?;
    Ok(Rooted {
        layout,
        root: root_key,
        files,
    })
}

fn key(path: &Path, directory: &Path) -> String {
    path.strip_prefix(directory)
        .unwrap_or(path)
        .to_string_lossy()
        .trim_start_matches('/')
        .to_owned()
}

fn read_file(path: &Path) -> Result<Read, Failure> {
    let text = std::fs::read_to_string(path)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", path.display())))?;
    let declarations = parse::parse_file(&text)
        .map_err(|error| Failure::Unreadable(format!("{}: {}", path.display(), error.message)))?;
    Ok(Read {
        path: path.to_path_buf(),
        declarations,
    })
}

fn source(path: &str, declarations: &[Decl]) -> modules::Source {
    let mut provides = Vec::new();
    let mut declares = Vec::new();
    let mut uses = Vec::new();
    for declaration in declarations {
        match declaration {
            Decl::Def(def) => provides.push(def.name.clone()),
            Decl::Lemma(lemma) => provides.push(lemma.name.clone()),
            Decl::Symbol(symbol) => provides.push(symbol.name.clone()),
            Decl::Predicate(predicate) => provides.push(predicate.name.clone()),
            Decl::Module(name) => declares.push(name.clone()),
            Decl::Use(path) => uses.push(modules::Named {
                start: match path.start {
                    ast::Start::Crate => modules::Start::Crate,
                    ast::Start::This => modules::Start::This,
                    ast::Start::Up(times) => modules::Start::Up(times),
                },
                segments: path.segments.clone(),
            }),
        }
    }
    modules::Source {
        path: path.to_owned(),
        provides,
        declares,
        uses,
    }
}

fn walk(directory: &Path, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|error| format!("{}: {error}", directory.display()))?
            .path();
        if path.is_dir() {
            walk(&path, found)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            found.push(path);
        }
    }
    found.sort();
    Ok(())
}

/// One module's text: the namespace, its declarations in the replay's order, and the module's end.
fn module_text(read: &Read, lean: &str, imports: &[String]) -> Result<String, Failure> {
    let mut env = Env::default();
    let mut sorts = Sorts::default();
    let gated = kernel::check::gate(&read.declarations, &mut env, &read.path);
    let ordered = schedule::build(&read.declarations);
    let mut refused: Vec<Option<String>> = ordered.refused.clone();
    for (position, index) in ordered.declarations.iter().enumerate() {
        if refused[position].is_none() {
            refused[position] = gated[*index].clone();
        }
    }

    let mut body = String::new();
    let mut refusals = Vec::new();
    for position in &ordered.sequence {
        let index = ordered.declarations[*position];
        if let Some(reason) = &refused[*position] {
            refusals.push(refusal(&ordered.names[*position], reason));
            continue;
        }
        let emitted = match &read.declarations[index] {
            Decl::Def(def) => {
                kernel::check::define(&mut env, def, &Scope::default(), &mut sorts, &mut Quiet)
                    .map(|()| String::new())
            }
            Decl::Lemma(lemma) => lemma_text(&mut env, &mut sorts, lemma),
            Decl::Symbol(symbol) => symbol_text(&mut sorts, symbol),
            Decl::Predicate(predicate) => predicate_text(&mut sorts, predicate),
            Decl::Module(_) | Decl::Use(_) => Ok(String::new()),
        };
        match emitted {
            Ok(text) => body.push_str(&text),
            Err(reason) => refusals.push(refusal(&ordered.names[*position], &reason)),
        }
    }
    if !refusals.is_empty() {
        return Err(Failure::Refused(refusals));
    }
    let mut text = String::new();
    for line in imports {
        text.push_str(line);
        text.push('\n');
    }
    text.push('\n');
    if !body.is_empty() {
        text.push_str(&format!("namespace {lean}\n\n"));
        text.push_str(&body);
        text.push_str(&format!("\nend {lean}\n"));
    }
    Ok(text)
}

fn symbol_text(sorts: &mut Sorts, symbol: &Symbol) -> Result<String, String> {
    let mut collected = Collected::default();
    let signature = translate_signature(
        &Env::default(),
        sorts,
        &mut collected,
        &symbol.arguments,
        Some(&symbol.result),
    )?;
    Ok(format!("axiom {} : {signature}\n\n", symbol.name))
}

fn predicate_text(sorts: &mut Sorts, predicate: &Predicate) -> Result<String, String> {
    let mut collected = Collected::default();
    let signature = translate_signature(
        &Env::default(),
        sorts,
        &mut collected,
        &predicate.arguments,
        None,
    )?;
    Ok(format!("axiom {} : {signature}\n\n", predicate.name))
}

fn translate_signature(
    env: &Env,
    sorts: &mut Sorts,
    collected: &mut Collected,
    arguments: &[SortName],
    result: Option<&SortName>,
) -> Result<String, String> {
    let recorded = Recorded::default();
    let mut ctx = Ctx::new(env, sorts, &recorded, collected);
    ctx.signature(arguments, result)
}

/// A lemma's Lean declaration: a theorem for a proof, an axiom for an attributed statement.
fn lemma_text(env: &mut Env, sorts: &mut Sorts, lemma: &Lemma) -> Result<String, String> {
    let scope = bind_params(lemma, sorts);
    env.open_parameters(&lemma.params);
    let translated = lemma_text_of(env, sorts, lemma, &scope);
    env.close_parameters();
    translated
}

fn lemma_text_of(
    env: &mut Env,
    sorts: &mut Sorts,
    lemma: &Lemma,
    scope: &Scope,
) -> Result<String, String> {
    let mut walk = Walk {
        env,
        sorts,
        recorded: Recorded::default(),
        collected: Collected::default(),
        statements: BTreeMap::new(),
    };
    let mut visible = BTreeMap::new();
    for (index, given) in lemma.given.iter().enumerate() {
        if given.number as usize != index + 1 {
            return Err(format!(
                "premise {} comes before premise {}",
                index, given.number
            ));
        }
        let normalized = walk.prepare(given.number, &given.formula, scope)?;
        visible.insert(given.number, normalized);
    }
    walk.prepare(CONCLUSION, &lemma.prove, scope)?;

    let proof = match &lemma.body {
        LemmaBody::Import(_) => None,
        LemmaBody::Both { .. } => {
            return Err(format!(
                "{} carries both a proof and a source, and a lemma is one or the other",
                lemma.name
            ));
        }
        LemmaBody::Proof(proof) => Some(proof),
    };
    if let Some(proof) = proof {
        let mut frame = Frame::new(scope.clone(), visible);
        let mut next = lemma.given.len() as u32 + 1;
        walk.play(proof, &mut frame, &mut next)?;
    }
    // Every statement is translated once and discarded, in the order the text is written.
    walk.settle(lemma, proof);
    walk.collected = Collected::default();

    let mut givens = Vec::new();
    for given in &lemma.given {
        givens.push(format!(
            "(h{} : {})",
            given.number,
            walk.text(given.number, None)?
        ));
    }
    let conclusion = walk.text(CONCLUSION, None)?;
    let steps = match proof {
        Some(proof) => walk.write(proof, 1)?,
        None => String::new(),
    };
    let Walk {
        env,
        sorts,
        mut collected,
        ..
    } = walk;

    // Every binder's sort text is composed before any type parameter is written, because composing
    // one may register a type the body had not met.
    let recorded = Recorded::default();
    let mut ctx = Ctx::new(env, sorts, &recorded, &mut collected);
    let mut binders = Vec::new();
    for param in &lemma.params {
        match param {
            Param::Value(name) => {
                let sort = scope
                    .sort(name)
                    .cloned()
                    .ok_or_else(|| format!("{name} is not in scope"))?;
                let sort = ctx.resolve(&sort);
                binders.push(ctx.binder(name, &sort)?);
            }
            Param::Predicate { name, arity } => {
                let held = ctx.collected_parameter(name).map(<[Option<Sort>]>::to_vec);
                let mut types = Vec::new();
                for position in 0..*arity {
                    match held
                        .as_ref()
                        .and_then(|held| held.get(position).cloned().flatten())
                    {
                        Some(sort) => types.push(ctx.sort(&sort)?),
                        None => {
                            let type_name = format!("T_{name}_{position}");
                            binders.push(format!("({{{type_name} : Type}})"));
                            types.push(type_name);
                        }
                    }
                }
                if *arity == 0 {
                    binders.push(format!("{{{name} : Prop}}"));
                } else {
                    binders.push(format!("{{{name} : {} → Prop}}", types.join(" → ")));
                }
            }
        }
    }
    let types: Vec<String> = ctx
        .collected_types()
        .iter()
        .map(|index| format!("{{α{index} : Type}}"))
        .collect();
    let parts: Vec<String> = types.into_iter().chain(binders).chain(givens).collect();
    let header = if parts.is_empty() {
        String::new()
    } else {
        format!(" {} ", parts.join(" "))
    };

    Ok(match proof {
        None => format!("axiom {}{header}: {conclusion}\n\n", lemma.name),
        Some(_) => format!(
            "theorem {}{header}: {conclusion} := by\n{steps}  skip\n\n",
            lemma.name
        ),
    })
}

/// The number a lemma's conclusion is kept under: the premises and the steps are numbered from one.
const CONCLUSION: u32 = 0;

fn line(out: &mut String, depth: usize, text: &str) {
    for _ in 0..depth {
        out.push_str("  ");
    }
    out.push_str(text);
    out.push('\n');
}

/// What the enclosing step says about its nested proofs: the rule, the fact it eliminates, the
/// proofs, the statement they elaborate against, and the frame they inherit.
struct Nesting<'a> {
    rule: &'a ast::Rule,
    refs: &'a [ast::Ref],
    blocks: &'a [Proof],
    statement: &'a Formula,
    frame: &'a Frame,
}

/// The walk that writes a lemma's steps, in the replay's statement order and with the block scope
/// `kernel::block` opens.
struct Walk<'a> {
    env: &'a mut Env,
    sorts: &'a mut Sorts,
    recorded: Recorded,
    collected: Collected,
    statements: BTreeMap<u32, Box<Formula>>,
}

impl Walk<'_> {
    /// Normalize one statement, keep it by its number, and elaborate it into the file's `Sorts`.
    /// The tree is kept because the recording is keyed by each node's identity in the tree the
    /// elaboration walked, and no text is written until the lemma's sorts are final.
    fn prepare(
        &mut self,
        number: u32,
        formula: &Formula,
        scope: &Scope,
    ) -> Result<Formula, String> {
        if let Some(reason) = kernel::check::shadowing(formula, self.env) {
            return Err(reason);
        }
        let normalized = self.env.normalize(formula)?;
        self.statements.insert(number, Box::new(normalized));
        let held = &self.statements[&number];
        translate::elaborate(self.env, self.sorts, &mut self.recorded, held, scope)?;
        Ok((**held).clone())
    }

    /// One statement's Lean text, at the sorts the whole lemma finally fixed.
    fn text(&mut self, number: u32, primitive: Option<ast::PrimitiveId>) -> Result<String, String> {
        let held = &self.statements[&number];
        let unresolved = unresolved(held, &self.recorded, self.sorts);
        if let (Some(primitive), Some(reason)) = (primitive, unresolved) {
            return Err(format!("{primitive} reads one sort, and {reason}"));
        }
        let mut ctx = Ctx::new(self.env, self.sorts, &self.recorded, &mut self.collected);
        ctx.formula(held)
    }

    /// Run the translation over every statement and discard the text, so the sort a predicate
    /// parameter's arguments were applied at is decided before any line is written.
    fn settle(&mut self, lemma: &Lemma, proof: Option<&Proof>) {
        for given in &lemma.given {
            let _ = self.text(given.number, None);
        }
        let _ = self.text(CONCLUSION, None);
        if let Some(proof) = proof {
            self.settle_proof(proof);
        }
    }

    fn settle_proof(&mut self, proof: &Proof) {
        for step in &proof.steps {
            let _ = self.text(step.number, None);
            if let ast::Justification::Block { blocks, .. } = &step.justification {
                for nested in blocks {
                    self.settle_proof(nested);
                }
            }
        }
    }

    /// Write the steps a proof holds, at the depth its blocks nest to.
    fn write(&mut self, proof: &Proof, depth: usize) -> Result<String, String> {
        let mut out = String::new();
        for step in &proof.steps {
            let primitive = match &step.justification {
                ast::Justification::Rule { rule, .. } => rule.primitive(),
                _ => None,
            };
            let text = self.text(step.number, primitive)?;
            let label = translate::justification(&step.justification);
            line(
                &mut out,
                depth,
                &format!("have h{} : {text} := by", step.number),
            );
            line(&mut out, depth + 1, &format!("-- {label}"));
            if let ast::Justification::Block { rule, blocks, .. } = &step.justification {
                let statement = (*self.statements[&step.number]).clone();
                let expectations = block::expectations(*rule, &statement)?;
                for (nested, expectation) in blocks.iter().zip(&expectations) {
                    line(
                        &mut out,
                        depth + 1,
                        &format!("-- block: {}", expectation_label(expectation)),
                    );
                    out.push_str(&self.write(nested, depth + 1)?);
                }
            }
            line(&mut out, depth + 1, "skip");
        }
        Ok(out)
    }

    fn play(&mut self, proof: &Proof, frame: &mut Frame, next: &mut u32) -> Result<(), String> {
        self.env.open_scope();
        let played = self.play_scoped(proof, frame, next);
        self.env.close_scope();
        played
    }

    fn play_scoped(
        &mut self,
        proof: &Proof,
        frame: &mut Frame,
        next: &mut u32,
    ) -> Result<(), String> {
        for local in &proof.locals {
            kernel::check::define(self.env, local, frame.outer(), self.sorts, &mut Quiet)?;
        }
        for step in &proof.steps {
            if step.number != *next {
                return Err(format!(
                    "step {} comes where step {next} belongs",
                    step.number
                ));
            }
            *next += 1;
            let normalized = self.prepare(step.number, &step.statement, frame.outer())?;
            frame.see(step.number, normalized.clone());
            frame.hold(normalized.clone());
            if let ast::Justification::Block { rule, refs, blocks } = &step.justification {
                let nesting = Nesting {
                    rule,
                    refs,
                    blocks,
                    statement: &normalized,
                    frame,
                };
                self.block(&nesting, next)?;
            }
        }
        Ok(())
    }

    fn block(&mut self, nesting: &Nesting, next: &mut u32) -> Result<(), String> {
        let expectations = block::expectations(*nesting.rule, nesting.statement)?;
        let conclusion = block::conclusion(*nesting.rule, nesting.statement)?;
        if expectations.len() != nesting.blocks.len() {
            return Err(format!(
                "{} reads {count} nested proof(s), and {here} are here",
                nesting.rule,
                count = expectations.len(),
                here = nesting.blocks.len()
            ));
        }
        let cited = match (nesting.rule.cites(), nesting.refs) {
            (false, []) => None,
            (true, [one]) => Some(nesting.frame.fact(one)?.clone()),
            _ => {
                return Err(format!(
                    "{} reads {count} fact(s), and this line names {here}",
                    nesting.rule,
                    count = usize::from(nesting.rule.cites()),
                    here = nesting.refs.len()
                ));
            }
        };
        for (nested, expectation) in nesting.blocks.iter().zip(&expectations) {
            let Some(first) = nested.steps.first() else {
                return Err("the nested proof has no steps".to_owned());
            };
            let opened = block::open(
                expectation,
                cited.as_ref(),
                &conclusion,
                &first.statement,
                nesting.frame.outer(),
                self.env,
                self.sorts,
            )?;
            let mut child = nesting.frame.fork(opened.scope);
            self.play(nested, &mut child, next)?;
        }
        Ok(())
    }
}

/// The first term of a statement whose sort the elaboration never fixed: a primitive reads one
/// sort, so a step that cites one is refused rather than narrowed to the primitive's sort.
fn unresolved(formula: &Formula, recorded: &Recorded, sorts: &mut Sorts) -> Option<String> {
    let mut found = None;
    walk_terms(formula, &mut |term| {
        if found.is_some() {
            return;
        }
        if let Some(sort) = recorded.term(term, sorts)
            && matches!(sort, Sort::Var(_))
        {
            found = Some(format!("`{term}` sits at {sort}"));
        }
    });
    found
}

fn walk_terms(formula: &Formula, visit: &mut dyn FnMut(&ast::Term)) {
    match formula {
        Formula::Atom(atom) => match atom {
            ast::Atom::Eq(a, b) | ast::Atom::Lt(a, b) | ast::Atom::In(a, b) => {
                walk_term(a, visit);
                walk_term(b, visit);
            }
            ast::Atom::Call(_, args) => {
                for arg in args {
                    walk_term(arg, visit);
                }
            }
            ast::Atom::Falsum => {}
        },
        Formula::Not(inner) => walk_terms(inner, visit),
        Formula::And(a, b) | Formula::Or(a, b) | Formula::Imply(a, b) => {
            walk_terms(a, visit);
            walk_terms(b, visit);
        }
        Formula::All(bind) | Formula::Some(bind) => {
            walk_term(&bind.set, visit);
            walk_terms(&bind.body, visit);
        }
    }
}

fn walk_term(term: &ast::Term, visit: &mut dyn FnMut(&ast::Term)) {
    visit(term);
    match term {
        ast::Term::Add(a, b)
        | ast::Term::Sub(a, b)
        | ast::Term::Mul(a, b)
        | ast::Term::Union(a, b)
        | ast::Term::Inter(a, b) => {
            walk_term(a, visit);
            walk_term(b, visit);
        }
        ast::Term::Power(inner) => walk_term(inner, visit),
        ast::Term::Call(_, args) | ast::Term::Apply(_, args) => {
            for arg in args {
                walk_term(arg, visit);
            }
        }
        ast::Term::Comprehend(bind) => {
            walk_term(&bind.set, visit);
            walk_terms(&bind.body, visit);
        }
        ast::Term::Var(_)
        | ast::Term::Int(_)
        | ast::Term::Rat(_)
        | ast::Term::Imag(_)
        | ast::Term::Ints
        | ast::Term::Rats
        | ast::Term::Reals
        | ast::Term::Complexes
        | ast::Term::Any
        | ast::Term::Empty => {}
    }
}

fn expectation_label(expectation: &Expectation) -> String {
    match expectation {
        Expectation::FromStatement(_) => "suppose".to_owned(),
        Expectation::Intro { var, .. } => format!("intro {var}"),
        Expectation::Witness => "witness".to_owned(),
        Expectation::OrCase { side } => match side {
            block::Side::Left => "or_elim left".to_owned(),
            block::Side::Right => "or_elim right".to_owned(),
        },
    }
}

fn refusal(unit: &str, reason: &str) -> Refusal {
    Refusal {
        site: Site {
            unit: unit.to_owned(),
            path: Vec::new(),
        },
        reason: reason.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ast::{Atom, Term};

    #[test]
    fn an_unresolved_goal_sort_is_found() {
        let env = Env::default();
        let mut sorts = Sorts::default();
        let mut scope = Scope::default();
        let sort = sorts.fresh();
        scope.bind("x".to_owned(), sort);
        let formula = Formula::Atom(Atom::Eq(
            Term::Var("x".to_owned()),
            Term::Var("x".to_owned()),
        ));
        let normalized = env.normalize(&formula).expect("the formula normalizes");
        let mut recorded = Recorded::default();
        translate::elaborate(&env, &mut sorts, &mut recorded, &normalized, &scope)
            .expect("x = x is well sorted");
        assert!(
            unresolved(&normalized, &recorded, &mut sorts).is_some(),
            "x's sort was never fixed"
        );
    }
}
