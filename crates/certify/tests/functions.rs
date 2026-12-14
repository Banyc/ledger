//! A definition by structural recursion's Lean side: the `def` Lean's kernel checks, written from the
//! equations this kernel rewrites with, so the two readings are one list.

use std::path::{Path, PathBuf};

use ast::{Decl, Term};
use certify::{Failure, Request, run};

/// A scratch directory that removes itself, so a failed test leaves nothing behind.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let path =
            std::env::temp_dir().join(format!("ledger-functions-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        Scratch(path)
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.join(name);
        std::fs::write(&path, text).expect("a scratch file");
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn emit(roots: &[PathBuf], out: &Path) -> Result<certify::Report, Failure> {
    run(&Request {
        roots,
        out: Some(out),
        lean_root: None,
        audit: false,
        core: false,
        run: false,
    })
}

const LIST: &str = "\
data List(A) = nil | cons(A, List(A))

def Length(l : List) : Int =
  match l with
  | nil => 0
  | cons(x, xs) => 1 + Length(xs)
";

/// One arm of the emitted `def`, read back: the constructor it names, the binders it takes, and the
/// term it yields.
struct Arm {
    constructor: String,
    binders: Vec<String>,
    body: String,
}

fn arms(module: &str) -> Vec<Arm> {
    let mut arms = Vec::new();
    for line in module.lines() {
        let Some(rest) = line.strip_prefix("  | ") else {
            continue;
        };
        let Some((pattern, body)) = rest.split_once(" => ") else {
            continue;
        };
        let mut parts = pattern.split(' ').peekable();
        let head = parts.next().expect("a pattern names a constructor");
        let constructor = head.rsplit('.').next().expect("a name").to_owned();
        let binders = parts.map(str::to_owned).collect();
        arms.push(Arm {
            constructor,
            binders,
            body: body.to_owned(),
        });
    }
    arms
}

/// The emitted `def` writes the equations the kernel rewrites with, equation for equation: the same
/// name, the same arm order, and at each arm the constructor and the binders the kernel's left side
/// carries. A version that reordered the arms or misnamed one would fail here.
#[test]
fn the_emitted_def_writes_the_kernel_s_equations() {
    let scratch = Scratch::new("equations");
    let file = scratch.write("list.ledger", LIST);
    emit(&[file], &scratch.join("lean")).expect("the definition emits");
    let module =
        std::fs::read_to_string(scratch.join("lean").join("list.lean")).expect("the module");
    assert!(
        module.contains(
            "def Length {α0 : Type} (l : Datatype.List α0) : ℤ :=\n  match l with\n  \
             | Datatype.List.nil => (0 : ℤ)\n  \
             | Datatype.List.cons x xs => ((1 : ℤ) + Length xs)\n"
        ),
        "{module}"
    );
    let declarations = parse::parse_file(LIST).expect("the definitions parse");
    let Decl::Data(data) = &declarations[0] else {
        panic!("a declaration")
    };
    let Decl::Function(function) = &declarations[1] else {
        panic!("a definition")
    };
    let equations = function.equations(data);
    let written = arms(&module);
    assert_eq!(written.len(), equations.len(), "{module}");
    for (equation, arm) in equations.iter().zip(&written) {
        let clause = &data.constructors[equation.constructor];
        assert_eq!(
            arm.constructor, clause.name,
            "arm `{}` is not the clause the kernel keys `{}` on",
            arm.constructor, equation.left
        );
        let binders: Vec<String> = match &equation.left {
            Term::Var(_) => Vec::new(),
            Term::Call(_, fields) => fields
                .iter()
                .map(|field| match field {
                    Term::Var(name) => name.clone(),
                    other => panic!("a left side binds a field, and `{other}` is no name"),
                })
                .collect(),
            other => panic!("`{other}` is no constructor application"),
        };
        assert_eq!(
            arm.binders, binders,
            "the arm for {} binds other names than the kernel's left side",
            clause.name
        );
        let written = format!("{} ", function.name);
        assert_eq!(
            arm.body.contains(&written),
            equation
                .right
                .to_string()
                .contains(&format!("{}(", function.name)),
            "the arm for {} {} the definition's recursive call, and the kernel's right side {} it",
            clause.name,
            if arm.body.contains(&written) {
                "writes"
            } else {
                "drops"
            },
            if equation
                .right
                .to_string()
                .contains(&format!("{}(", function.name))
            {
                "writes"
            } else {
                "drops"
            }
        );
    }
}

/// Lean's kernel checks the `def` this emission writes: the equations are Lean's own, so the recursion
/// and its totality are checked there and not trusted here.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_emitted_def_builds_in_lean() {
    let scratch = Scratch::new("builds");
    let file = scratch.write("list.ledger", LIST);
    let out = scratch.join("lean");
    run(&Request {
        roots: &[file],
        out: Some(&out),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module = std::fs::read_to_string(out.join("list.lean")).expect("the module is written");
    assert!(
        module.contains("def Length {α0 : Type} (l : Datatype.List α0) : ℤ :="),
        "{module}"
    );
    assert!(!module.contains("\naxiom "), "{module}");
}

/// The library this test reads: the root whose `mod` lines reach every file `std/` holds.
fn std_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/main.ledger")
}

/// Every definition by structural recursion the tree declares: the Lean module its file is emitted
/// in, the definition, and the declaration of the sort its `match` reads. The list is read off the
/// tree, so a definition added to `std/` is covered without a second list to keep in step.
fn definitions(declarations: &[(String, Decl)]) -> Vec<(String, ast::Function, ast::Data)> {
    let mut sorts: std::collections::BTreeMap<String, ast::Data> =
        std::collections::BTreeMap::new();
    for (_, declaration) in declarations {
        if let Decl::Data(data) = declaration {
            let data = kernel::datatype::shadowed(data);
            sorts.insert(data.name.clone(), data);
        }
    }
    let mut found = Vec::new();
    for (module, declaration) in declarations {
        let Decl::Function(function) = declaration else {
            continue;
        };
        let position = function
            .matched_position()
            .unwrap_or_else(|| panic!("{} matches on no parameter", function.name));
        let Some(ast::Param::Value {
            sort: Some(ast::SortName::Opaque(sort)),
            ..
        }) = function.params.get(position)
        else {
            panic!(
                "{} matches on a parameter whose sort is no declared sort",
                function.name
            );
        };
        let Some(data) = sorts.get(sort) else {
            panic!(
                "{sort} is no declared sort, and {} matches on it",
                function.name
            );
        };
        found.push((module.clone(), function.clone(), data.clone()));
    }
    found
}

/// One definition as its module writes it: the header the parameters are bound in, the parameter the
/// `match` reads, and the arms in the order the module writes them.
struct Written {
    header: String,
    matched: String,
    arms: Vec<Arm>,
}

/// The emitted `def name` of one module, or `None` for a module that writes none.
fn written(module: &str, name: &str) -> Option<Written> {
    let lines: Vec<&str> = module.lines().collect();
    for (index, line) in lines.iter().enumerate() {
        let Some(rest) = line.strip_prefix("def ") else {
            continue;
        };
        let Some(header) = rest.strip_prefix(name) else {
            continue;
        };
        if !header.starts_with(' ') {
            continue;
        }
        let matched = lines
            .get(index + 1)?
            .strip_prefix("  match ")?
            .strip_suffix(" with")?
            .to_owned();
        let mut arms = Vec::new();
        for line in &lines[index + 2..] {
            let Some(rest) = line.strip_prefix("  | ") else {
                break;
            };
            let Some((pattern, body)) = rest.split_once(" => ") else {
                break;
            };
            let mut parts = pattern.split(' ').peekable();
            let head = parts.next().expect("a pattern names a constructor");
            impl_constructor(&mut arms, head, parts.map(str::to_owned).collect(), body);
        }
        return Some(Written {
            header: header.to_owned(),
            matched,
            arms,
        });
    }
    None
}

fn impl_constructor(arms: &mut Vec<Arm>, head: &str, binders: Vec<String>, body: &str) {
    arms.push(Arm {
        constructor: head.rsplit('.').next().expect("a name").to_owned(),
        binders,
        body: body.to_owned(),
    })
}

/// Whether `text` writes `name` as a word. A name that begins with `.` is a constructor's Lean
/// field access, whose boundary is the dot itself.
fn mentions(text: &str, name: &str) -> bool {
    let continues = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    text.match_indices(name).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        let left = name.starts_with('.') || before.is_none_or(|c| !continues(c));
        let right = after.is_none_or(|c| !continues(c));
        left && right
    })
}

/// Every definition in the tree, arm for arm against the kernel.s equations.
#[test]
fn every_definition_in_the_tree_writes_the_kernel_s_equations() {
    let scratch = Scratch::new("tree");
    let root = std_root();
    let declarations = certify::emit::declared(&root).expect("the tree's declarations");
    let definitions = definitions(&declarations);
    assert!(
        !definitions.is_empty(),
        "the walk found no definition, so it would compare nothing"
    );
    emit(std::slice::from_ref(&root), &scratch.join("lean")).expect("the tree emits");

    let mut modules: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();
    for (module, _, _) in &definitions {
        if modules.contains_key(module) {
            continue;
        }
        let path = scratch
            .join("lean")
            .join(module.replace('.', "/"))
            .with_extension("lean");
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        modules.insert(module.clone(), text);
    }
    // A constructor is `Sort_clause` in a statement and `<block>.<Sort>.<clause>` in the emitted term,
    // so the token a body is read for is the block of the module that declares the sort.
    let constructors: Vec<(String, String, String, String)> = declarations
        .iter()
        .filter_map(|(module, declaration)| match declaration {
            Decl::Data(data) => Some(
                data.constructors
                    .iter()
                    .map(|clause| {
                        (
                            data.term_name(clause),
                            module.clone(),
                            data.emitted_name().to_owned(),
                            clause.name.clone(),
                        )
                    })
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .flatten()
        .collect();
    let others: Vec<String> = definitions
        .iter()
        .map(|(_, function, _)| function.name.clone())
        .collect();

    for (module, function, data) in &definitions {
        let text = &modules[module];
        let Some(written) = written(text, &function.name) else {
            panic!("{module} writes no `def {}`", function.name);
        };
        let mut positions = Vec::new();
        for param in &function.params {
            let needle = format!(" ({} : ", param.name());
            let at = written.header.find(&needle).unwrap_or_else(|| {
                panic!(
                    "{}'s emitted header binds no `{}`: {}",
                    function.name,
                    param.name(),
                    written.header
                )
            });
            positions.push(at);
        }
        assert!(
            positions.windows(2).all(|pair| pair[0] < pair[1]),
            "{}'s emitted header binds its parameters in another order: {}",
            function.name,
            written.header
        );
        assert_eq!(
            written.matched, function.matched,
            "{}'s emitted `match` reads another parameter",
            function.name
        );
        let equations = function.equations(data);
        assert_eq!(
            written.arms.len(),
            equations.len(),
            "{} writes {} arm(s) and the kernel states {} equation(s)",
            function.name,
            written.arms.len(),
            equations.len()
        );
        for (equation, arm) in equations.iter().zip(&written.arms) {
            let clause = &data.constructors[equation.constructor];
            assert_eq!(
                arm.constructor, clause.name,
                "{}'s arm `{}` is not the clause the kernel keys `{}` on",
                function.name, arm.constructor, equation.left
            );
            let binders: Vec<String> = match &equation.left {
                Term::Var(_) => Vec::new(),
                Term::Call(_, fields) => fields
                    .iter()
                    .map(|field| match field {
                        Term::Var(name) => name.clone(),
                        other => panic!("a left side binds a field, and `{other}` is no name"),
                    })
                    .collect(),
                other => panic!("`{other}` is no constructor application"),
            };
            assert_eq!(
                arm.binders, binders,
                "the arm for {} binds other names than the kernel's left side",
                clause.name
            );
            let kernel = equation.right.to_string();
            let mut named: Vec<&str> = vec![function.name.as_str()];
            named.extend(arm.binders.iter().map(String::as_str));
            named.extend(function.params.iter().map(|param| param.name()));
            for name in named {
                assert_eq!(
                    mentions(&arm.body, name),
                    mentions(&kernel, name),
                    "{}'s arm for {} writes `{name}` in `{}`, and the kernel's right side `{kernel}`",
                    function.name,
                    clause.name,
                    arm.body
                );
            }
            for (term, owner, written_as, clause_name) in &constructors {
                let block = if owner == module {
                    "Datatype".to_owned()
                } else {
                    format!("{owner}.Datatype")
                };
                let token = format!("{block}.{written_as}.{clause_name}");
                assert!(
                    !mentions(&arm.body, &token) || mentions(&kernel, term),
                    "{}'s arm for {} writes {term} as `{token}` in `{}`, and the kernel's right \
                     side `{kernel}` does not",
                    function.name,
                    clause.name,
                    arm.body
                );
            }
            for other in &others {
                assert!(
                    !mentions(&arm.body, other) || mentions(&kernel, other),
                    "{}'s arm for {} writes `{other}` in `{}`, and the kernel's right side \
                     `{kernel}` does not",
                    function.name,
                    clause.name,
                    arm.body
                );
            }
        }
    }
}
