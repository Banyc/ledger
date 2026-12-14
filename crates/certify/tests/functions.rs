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
