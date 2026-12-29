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

/// One arm of the emitted `def`, read back: the whole left side the arm writes, the constructor it
/// names, the binders it takes, and the term it yields.
struct Arm {
    pattern: String,
    constructor: String,
    binders: Vec<String>,
    body: String,
}

/// An integer-clause definition: the exponent is no constructor's field, so the declaration states the
/// measure its recursive call descends on and Lean reads it as a `termination_by`.
const INTEGER: &str = "\
def Pow(a : Int, k : Int) : Int decreasing k =
  match k with
  | nonpos => 1
  | succ(m) => a * Pow(a, m)
";

/// The constructor and binders of a Lean arm pattern: a tuple is the product's `pair`, and another
/// pattern is a constructor name followed by its field binders.
fn parse_pattern(pattern: &str) -> (String, Vec<String>) {
    if let Some(inner) = pattern
        .strip_prefix('(')
        .and_then(|held| held.strip_suffix(')'))
    {
        return (
            "pair".to_owned(),
            inner.split(", ").map(str::to_owned).collect(),
        );
    }
    let mut parts = pattern.split(' ').peekable();
    let head = parts.next().expect("a pattern names a constructor");
    (
        head.rsplit('.').next().expect("a name").to_owned(),
        parts.map(str::to_owned).collect(),
    )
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
        let (constructor, binders) = parse_pattern(pattern);
        arms.push(Arm {
            pattern: pattern.to_owned(),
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
    let equations = function.clone().equations(&ast::Clauses::declared(data));
    let written = arms(&module);
    assert_eq!(written.len(), equations.len(), "{module}");
    for (equation, arm) in equations.iter().zip(&written) {
        let clause = data.constructors[equation.constructor].name.clone();
        assert_eq!(
            arm.constructor, clause,
            "arm `{}` is not the clause the kernel keys `{}` on",
            arm.constructor, equation.left
        );
        let binders = bound(equation);
        assert_eq!(
            arm.binders, binders,
            "the arm for {clause} binds other names than the kernel's left side",
        );
        let written = format!("{} ", function.name);
        assert_eq!(
            arm.body.contains(&written),
            equation
                .right
                .to_string()
                .contains(&format!("{}(", function.name)),
            "the arm for {} {} the definition's recursive call, and the kernel's right side {} it",
            clause,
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

/// The measure a definition on the integer states, in the emitted text: `termination_by` takes the
/// measured term alone, since Lean reads a `(a, k) => …` binder list only for a matcher.
#[test]
fn the_measured_definition_writes_a_termination_lean_reads() {
    let scratch = Scratch::new("measure");
    let file = scratch.write("integer.ledger", INTEGER);
    emit(&[file], &scratch.join("lean")).expect("the definition emits");
    let module =
        std::fs::read_to_string(scratch.join("lean").join("integer.lean")).expect("the module");
    assert!(
        module.contains(
            "def Pow (a : ℤ) (k : ℤ) : ℤ :=\n  if k ≤ 0 then (1 : ℤ) else\n  \
                     (a * Pow a (k - (1 : ℤ)))\ntermination_by (k).toNat\n"
        ),
        "{module}"
    );
    for theorem in [
        "@[simp] theorem Pow_eq_nonpos (a : ℤ) (k : ℤ) (h_k : k ≤ 0) : Pow a k = (1 : ℤ)",
        "@[simp] theorem Pow_eq_succ_pos (a : ℤ) (k : ℤ) (h_k : 0 < k) : Pow a k = (a * Pow a (k - (1 : ℤ)))",
        "@[simp] theorem Pow_eq_succ (a : ℤ) (k' : ℤ) (h_k' : 0 ≤ k') : Pow a (k' + 1) = (a * Pow a k')",
        "@[simp] theorem Pow_eq_zero (a : ℤ) : Pow a (0 : ℤ) = (1 : ℤ)",
    ] {
        assert!(
            module.contains(theorem),
            "the definition states no equation theorem `{theorem}`: {module}"
        );
    }
}

/// One definition as the library writes it, read from `std/data/seq.ledger` so the pin checks the
/// definition the tree carries and not a second copy beside it.
fn sequence_definition(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/data/seq.ledger");
    let text = std::fs::read_to_string(&path).expect("a library file");
    let start = text
        .lines()
        .position(|line| line.starts_with(&format!("def {name}(")))
        .unwrap_or_else(|| panic!("std/data/seq.ledger defines no {name}"));
    text.lines()
        .skip(start)
        .take_while(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

/// The sequence definitions Lean checks: `Append`, `Nth` and `Repeat` emit Lean `def`s, and the
/// measure definition `Repeat` emits its four equation theorems beside them.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_sequence_definitions_and_their_equations_build_in_lean() {
    let scratch = Scratch::new("sequence-definitions");
    let fixture = scratch.write(
        "sequence.ledger",
        &format!(
            "carrier A\n\n{}\n\n{}\n\n{}\n",
            sequence_definition("Append"),
            sequence_definition("Nth"),
            sequence_definition("Repeat")
        ),
    );
    let out = scratch.join("lean");
    run(&Request {
        roots: &[fixture],
        out: Some(&out),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module = std::fs::read_to_string(out.join("sequence.lean")).expect("the module is written");
    for name in ["Append", "Nth", "Repeat"] {
        assert!(
            module.contains(&format!("def {name} ")),
            "the module writes no `def {name}`: {module}"
        );
    }
    for clause in ["nonpos", "succ_pos", "succ", "zero"] {
        let theorem = format!("@[simp] theorem Repeat_eq_{clause}");
        assert!(
            module.contains(&theorem),
            "Repeat emits no `{theorem}`: {module}"
        );
    }
    assert!(!module.contains("\naxiom "), "{module}");
}

/// One `def` block from a library file, so the pin checks the definitions the library carries and
/// not a second copy beside it.
fn library_definition(file: &str, name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/int")
        .join(file);
    let text = std::fs::read_to_string(&path).expect("a library file");
    let start = text
        .lines()
        .position(|line| {
            line.starts_with(&format!("def {name}(")) || line.starts_with(&format!("def {name} "))
        })
        .unwrap_or_else(|| panic!("{file} defines no {name}"));
    text.lines()
        .skip(start)
        .take_while(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Lean's kernel checks the definitions that state a measure with their equation theorems, and
/// decides a closed instance (`Pow 2 3 = 8`) from those theorems: `Pow_2_3` is the kernel's
/// reduction at a literal exponent, and `Pow_8` reaches the number through the arithmetic.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_measured_definitions_and_their_equations_build_in_lean() {
    let scratch = Scratch::new("measured-definitions");
    let definitions = format!(
        "{}\n\n{}\n\n{}\n",
        library_definition("valuation.ledger", "Pow"),
        library_definition("division.ledger", "Div"),
        library_definition("gcd.ledger", "Gcd")
    );
    let lemmas = "\
lemma Pow_2_3:\n  prove: Pow(2, 3) = 2 * (2 * (2 * 1))\n  proof:\n    \
        1. Pow(2, 3) = 2 * (2 * (2 * 1)) by eq_refl\n\n\
lemma Pow_8:\n  prove: Pow(2, 3) = 8\n  proof:\n    \
        1. Pow(2, 3) = 2 * (2 * (2 * 1)) by Pow_2_3()\n    \
        2. 2 * (2 * (2 * 1)) = 8 by ring\n    \
        3. Pow(2, 3) = 8 by eq_subst(2, 1)\n";
    let fixture = scratch.write("measured.ledger", &format!("{definitions}\n{lemmas}"));
    let out = scratch.join("lean");
    run(&Request {
        roots: &[fixture],
        out: Some(&out),
        lean_root: Some(&certify::lean::mathlib_package()),
        audit: false,
        core: false,
        run: true,
    })
    .unwrap_or_else(|failure| panic!("{}", failure.message()));
    let module = std::fs::read_to_string(out.join("measured.lean")).expect("the module is written");
    for name in ["Pow", "Div", "Gcd"] {
        for clause in ["nonpos", "succ_pos", "succ", "zero"] {
            let theorem = format!("@[simp] theorem {name}_eq_{clause}");
            assert!(
                module.contains(&theorem),
                "{name} emits no `{theorem}`: {module}"
            );
        }
    }
    assert!(
        module.contains("theorem Pow_8: Pow (2 : ℤ) (3 : ℤ) = (8 : ℤ)"),
        "the closed instance is not stated: {module}"
    );
}

/// Lean's kernel checks the definition the measure emission writes: `termination_by` and the
/// `decreasing_by` proof are Lean's own, so the recursion and its totality are checked there.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_measured_definition_builds_in_lean() {
    let scratch = Scratch::new("measure-builds");
    let file = scratch.write("integer.ledger", INTEGER);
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
    let module = std::fs::read_to_string(out.join("integer.lean")).expect("the module is written");
    assert!(
        module.contains("termination_by (k).toNat"),
        "the emitted definition states no measure: {module}"
    );
}

/// A recursion that descends on a pair of integers: neither argument alone steps at both calls, and
/// the outer call's second argument is the inner call's value, so no single expression over the
/// parameters is a measure the kernel's arithmetic decides.
const LEXICOGRAPHIC: &str = "\
def Ack(m : Int, n : Int) : Int decreasing (m, n) =
  match m with
  | nonpos => n + 1
  | succ(j) => cond(0 < n, Ack(j, Ack(m, n - 1)), Ack(j, 1))

lemma Ack_zero(n : Int):
  prove: Ack(0, n) = n + 1
  proof:
    1. Ack(0, n) = n + 1 by eq_refl
";

/// The tuple a definition states, in the emitted text: `termination_by` takes the pair of measures
/// and `decreasing_by` discharges the lexicographic obligation Lean builds from it.
#[test]
fn the_lexicographic_measure_writes_a_termination_lean_reads() {
    let scratch = Scratch::new("lex-measure");
    let file = scratch.write("lex.ledger", LEXICOGRAPHIC);
    emit(&[file], &scratch.join("lean")).expect("the definition emits");
    let module =
        std::fs::read_to_string(scratch.join("lean").join("lex.lean")).expect("the module");
    assert!(
        module.contains(
            "def Ack (m : ℤ) (n : ℤ) : ℤ :=\n  if m ≤ 0 then (n + (1 : ℤ)) else\n  \
             (if (0 : ℤ) < n then Ack (m - (1 : ℤ)) (Ack m (n - (1 : ℤ))) else Ack (m - (1 : ℤ)) (1 : ℤ))\n\
             termination_by ((m).toNat, (n).toNat)\n"
        ),
        "{module}"
    );
    for theorem in [
        "@[simp] theorem Ack_eq_nonpos (m : ℤ) (n : ℤ) (h_m : m ≤ 0) : Ack m n = (n + (1 : ℤ))",
        "@[simp] theorem Ack_eq_succ_pos (m : ℤ) (n : ℤ) (h_m : 0 < m)",
        "@[simp] theorem Ack_eq_succ (m' : ℤ) (n : ℤ) (h_m' : 0 ≤ m')",
        "@[simp] theorem Ack_eq_zero (n : ℤ) : Ack (0 : ℤ) n = (n + (1 : ℤ))",
    ] {
        assert!(
            module.contains(theorem),
            "the definition states no equation theorem `{theorem}`: {module}"
        );
    }
}

/// A definition by a stated relation emits the private `WellFoundedRelation` instance built from the
/// checked well-foundedness lemma through the prelude bridge, the identity `termination_by` measure,
/// and the same `@[simp]` equation theorems a measure definition writes.
#[test]
fn the_relation_definition_writes_the_cited_well_foundedness_to_lean() {
    let read = |path: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../std")
            .join(path);
        let text =
            std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{path:?}: {error}"));
        text.lines()
            .filter(|line| !line.starts_with("use "))
            .collect::<Vec<_>>()
            .join("\n")
    };
    let fixture = format!(
        "{}\n{}\n{}\n",
        read("logic/excluded_middle.ledger"),
        read("int/well_founded.ledger"),
        read("int/countdown.ledger")
    );
    let scratch = Scratch::new("relation");
    let file = scratch.write("relation.ledger", &fixture);
    emit(&[file], &scratch.join("lean")).expect("the relation definition emits");
    let module =
        std::fs::read_to_string(scratch.join("lean").join("relation.lean")).expect("the module");
    assert!(
        module.contains(
            "private instance (priority := high) Countdown_well_founded : WellFoundedRelation ℤ :="
        ),
        "{module}"
    );
    assert!(
        module.contains("Ledger.wellFounded_of_minimal (R := Datatype.Desc) Desc_wf"),
        "{module}"
    );
    assert!(
        module.contains("termination_by (fun x : ℤ => x) k\ndecreasing_by"),
        "{module}"
    );
    assert!(module.contains("apply Datatype.Desc_step"), "{module}");
    for clause in ["nonpos", "succ_pos", "succ", "zero"] {
        assert!(
            module.contains(&format!("@[simp] theorem Countdown_eq_{clause}")),
            "{module}"
        );
    }
}

/// Lean's kernel checks the definition a lexicographic measure writes: the pair is Lean's
/// well-founded order on the product, and `decreasing_by` closes each position of it.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_lexicographic_definition_builds_in_lean() {
    let scratch = Scratch::new("lex-builds");
    let file = scratch.write("lex.ledger", LEXICOGRAPHIC);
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
    let module = std::fs::read_to_string(out.join("lex.lean")).expect("the module is written");
    assert!(
        module.contains("termination_by ((m).toNat, (n).toNat)"),
        "the emitted definition states no pair of measures: {module}"
    );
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

fn definitions(declarations: &[(String, Decl)]) -> Vec<(String, ast::Function, ast::Clauses)> {
    let mut raw: std::collections::BTreeMap<String, ast::Data> = std::collections::BTreeMap::new();
    for (_, declaration) in declarations {
        if let Decl::Data(data) = declaration {
            let data = kernel::datatype::shadowed(data);
            raw.insert(data.name.clone(), data);
        }
    }
    let mut sorts: std::collections::BTreeMap<String, ast::Data> =
        std::collections::BTreeMap::new();
    for (name, data) in &raw {
        let materialized = ast::materialize_data(data, &raw, &std::collections::BTreeSet::new())
            .unwrap_or_else(|_| data.clone());
        sorts.insert(name.clone(), materialized);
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
            sort: Some(sort), ..
        }) = function.params.get(position)
        else {
            panic!(
                "{} matches on a parameter whose sort is no declared sort",
                function.name
            );
        };
        let clauses = match sort {
            ast::SortName::Opaque(name) | ast::SortName::Indexed(name, _, _) => {
                let Some(data) = sorts.get(name) else {
                    panic!(
                        "{name} is no declared sort, and {} matches on it",
                        function.name
                    );
                };
                ast::Clauses::declared(data)
            }
            ast::SortName::Seq(element) => ast::Clauses::sequence((**element).clone()),
            ast::SortName::Product(left, right) => {
                ast::Clauses::product((**left).clone(), (**right).clone())
            }
            ast::SortName::Int => ast::Clauses::Integer,
            other => panic!("{} matches on the sort {other}", function.name),
        };
        found.push((module.clone(), function.clone(), clauses));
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
            let (constructor, binders) = parse_pattern(pattern);
            impl_constructor(&mut arms, pattern, &constructor, binders, body);
        }
        return Some(Written {
            header: header.to_owned(),
            matched,
            arms,
        });
    }
    None
}

/// The constructor a left side is, and the fields it binds: a `Call` names its own, a `Cons` its
/// head and its tail, and a bare name or `nil` binds none.
fn bound(equation: &ast::Equation) -> Vec<String> {
    let fields: Vec<&Term> = match &equation.left {
        Term::Var(_) | Term::Nil => Vec::new(),
        Term::Call(_, fields) => fields.iter().collect(),
        Term::Cons(head, tail) => vec![head, tail],
        Term::Pair(left, right) => vec![left, right],
        other => panic!("`{other}` is no constructor application"),
    };
    fields
        .into_iter()
        .map(|field| match field {
            Term::Var(name) => name.clone(),
            other => panic!("a left side binds a field, and `{other}` is no name"),
        })
        .collect()
}

fn impl_constructor(
    arms: &mut Vec<Arm>,
    pattern: &str,
    head: &str,
    binders: Vec<String>,
    body: &str,
) {
    arms.push(Arm {
        pattern: pattern.to_owned(),
        constructor: head.rsplit('.').next().expect("a name").to_owned(),
        binders,
        body: body.to_owned(),
    })
}

/// The left side a definition's equation is emitted at: the clause applied to the fields the kernel's
/// left side binds, at the name the sort's `inductive` writes it. The built-in sequence is Lean's
/// `List`, so its two are `List.nil` and `List.cons`.
fn emitted_left(
    equation: &ast::Equation,
    clauses: &ast::Clauses,
    constructors: &[(String, String, String, String)],
    module: &str,
    fields: &[String],
) -> String {
    let applied = |head: String| match fields.is_empty() {
        true => head,
        false => format!("{head} {}", fields.join(" ")),
    };
    if matches!(equation.left, Term::Nil | Term::Cons(..)) {
        return applied(match equation.left {
            Term::Nil => "List.nil".to_owned(),
            _ => "List.cons".to_owned(),
        });
    }
    if matches!(equation.left, Term::Pair(..)) {
        return format!("({})", fields.join(", "));
    }
    let term = clauses.term_name(equation.constructor);
    let (_, owner, written_as, clause_name) = constructors
        .iter()
        .find(|(named, ..)| named == &term)
        .unwrap_or_else(|| panic!("the tree declares no constructor `{term}`"));
    let block = if owner == module {
        "Datatype".to_owned()
    } else {
        format!("{owner}.Datatype")
    };
    applied(format!("{block}.{written_as}.{clause_name}"))
}

/// The emitter's synthetic arm binders: a constructor field this family's index forces (`refl`'s
/// implicit `x` on `Id`) is inaccessible in Lean's pattern, so the arm writes `_` and reads the
/// scrutinee's own index component instead. Returns `(position, kernel binder, Lean local)`.
fn synthetic_binders(
    function: &ast::Function,
    clauses: &ast::Clauses,
    equation: &ast::Equation,
    binders: &[String],
) -> Vec<(usize, String, String)> {
    let ast::Clauses::Declared(data) = clauses else {
        return Vec::new();
    };
    let Some(position) = function.matched_position() else {
        return Vec::new();
    };
    let Some(ast::Param::Value {
        sort: Some(ast::SortName::Indexed(_, _, terms)),
        ..
    }) = function.params.get(position)
    else {
        return Vec::new();
    };
    let index_texts: Vec<String> = terms
        .iter()
        .map(|term| match term {
            Term::Var(name) => name.clone(),
            other => other.to_string(),
        })
        .collect();
    let clause = &data.constructors[equation.constructor];
    binders
        .iter()
        .enumerate()
        .filter_map(|(position, binder)| {
            let field = clause.fields.get(position)?;
            let variable = field.index_var.as_ref()?;
            let component = clause
                .constraints
                .iter()
                .position(|constraint| term_mentions(&constraint.value, variable))
                .unwrap_or(0);
            let lean = index_texts
                .get(component)
                .cloned()
                .unwrap_or_else(|| binder.clone());
            Some((position, binder.clone(), lean))
        })
        .collect()
}

fn term_mentions(term: &Term, name: &str) -> bool {
    match term {
        Term::Var(held) => held == name,
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) => {
            term_mentions(a, name) || term_mentions(b, name)
        }
        Term::Call(_, args) | Term::Apply(_, args) => {
            args.iter().any(|arg| term_mentions(arg, name))
        }
        _ => false,
    }
}

fn replace_word(text: &str, from: &str, to: &str) -> String {
    let continues = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(from) {
        let before = rest[..at].chars().next_back();
        let after = rest[at + from.len()..].chars().next();
        let left = before.is_none_or(|c| !continues(c));
        let right = after.is_none_or(|c| !continues(c));
        if left && right {
            out.push_str(&rest[..at]);
            out.push_str(to);
            rest = &rest[at + from.len()..];
        } else {
            let end = at + from.len();
            out.push_str(&rest[..end]);
            rest = &rest[end..];
        }
    }
    out.push_str(rest);
    out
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

/// The arm's term as the emitter writes it: an integer literal carries its coercion, so `n + 1` is
/// `n + (1 : ℤ)`.
fn coerced(arm: &str) -> String {
    let mut out = String::new();
    let mut literal = String::new();
    for held in arm.chars() {
        if held.is_ascii_digit() {
            literal.push(held);
            continue;
        }
        if !literal.is_empty() {
            out.push_str(&format!("({literal} : \u{2124})"));
            literal.clear();
        }
        out.push(held);
    }
    if !literal.is_empty() {
        out.push_str(&format!("({literal} : \u{2124})"));
    }
    out
}

/// Every definition in the tree, arm for arm, and its measure.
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
    for name in ["Sum", "Concat", "Rev", "Filter", "Append", "Nth", "Repeat"] {
        assert!(
            definitions
                .iter()
                .any(|(_, function, _)| function.name == name),
            "the walk misses `{name}`"
        );
    }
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
    let index_sorts: std::collections::BTreeSet<String> = declarations
        .iter()
        .filter_map(|(_, declaration)| match declaration {
            Decl::Data(data) => Some(data),
            _ => None,
        })
        .flat_map(|data| data.indices.iter())
        .filter_map(|index| match &index.sort {
            ast::SortName::Opaque(name) | ast::SortName::Applied(name, _) => Some(name.clone()),
            _ => None,
        })
        .collect();
    let index_constructors: std::collections::BTreeSet<String> = declarations
        .iter()
        .filter_map(|(_, declaration)| match declaration {
            Decl::Data(data) if index_sorts.contains(&data.name) => Some(
                data.constructors
                    .iter()
                    .map(|clause| data.term_name(clause)),
            ),
            _ => None,
        })
        .flatten()
        .collect();

    // A definition on the integer is the order's two clauses, which Lean writes as an `if`.
    for (module, function, clauses) in definitions.iter().filter(|(_, _, c)| c.integer()) {
        let text = &modules[module];
        let expected = format!("def {} ", function.name);
        let at = text
            .find(&expected)
            .unwrap_or_else(|| panic!("{module} writes no `def {}`", function.name));
        let emitted: String = text[at..].lines().take(6).collect::<Vec<_>>().join("\n");
        assert!(
            emitted.contains(&format!("if {} ≤ 0 then", function.matched)),
            "{}'s emitted `def` splits on `{}` at zero: {emitted}",
            function.name,
            function.matched
        );
        assert!(
            emitted.contains("termination_by") && emitted.contains("decreasing_by"),
            "{}'s emitted `def` states no measure for Lean: {emitted}",
            function.name
        );
        let equations = function.clone().equations(clauses);
        assert_eq!(
            equations.len(),
            2,
            "{} states {} equation(s), and the integer has two clauses",
            function.name,
            equations.len()
        );
        let nonpos = equations
            .iter()
            .find(|equation| equation.constructor == 0)
            .expect("the integer has a nonpos clause");
        let arm = format!("{}", nonpos.right);
        let needle = if arm == "nil" {
            "[]".to_owned()
        } else {
            coerced(&arm)
        };
        assert!(
            mentions(&emitted, &needle),
            "{}'s `nonpos` arm `{}` is not in the emitted body: {emitted}",
            function.name,
            nonpos.right
        );
        for clause in ["nonpos", "succ_pos", "succ", "zero"] {
            let theorem = format!("@[simp] theorem {}_eq_{clause}", function.name);
            assert!(
                text.contains(&theorem),
                "{} emits no equation theorem `{theorem}`: {text}",
                function.name
            );
        }
    }
    for (module, function, clauses) in definitions.iter().filter(|(_, _, c)| !c.integer()) {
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
        let equations: Vec<_> = function
            .clone()
            .equations(clauses)
            .into_iter()
            .filter(|equation| !matches!(equation.right, ast::Body::Term(ast::Term::Absurd)))
            .collect();
        assert_eq!(
            written.arms.len(),
            equations.len(),
            "{} writes {} arm(s) and the kernel states {} equation(s)",
            function.name,
            written.arms.len(),
            equations.len()
        );
        for (equation, arm) in equations.iter().zip(&written.arms) {
            let clause = clauses.clause(equation.constructor).name;
            assert_eq!(
                arm.constructor, clause,
                "{}'s arm `{}` is not the clause the kernel keys `{}` on",
                function.name, arm.constructor, equation.left
            );
            let binders = bound(equation);
            let synthetic = synthetic_binders(function, clauses, equation, &binders);
            let expected_binders: Vec<String> = binders
                .iter()
                .enumerate()
                .map(|(position, binder)| {
                    if synthetic.iter().any(|(held, ..)| *held == position) {
                        "_".to_owned()
                    } else {
                        binder.clone()
                    }
                })
                .collect();
            assert_eq!(
                arm.binders, expected_binders,
                "the arm for {clause} binds other names than the kernel's left side",
            );
            // The emission's left side is the kernel's, at the names the sort emitted.
            let expected =
                emitted_left(equation, clauses, &constructors, module, &expected_binders);
            assert_eq!(
                arm.pattern, expected,
                "{}'s arm for {clause} writes the left side `{}`, and the kernel's equation states \
                 `{}`, emitted as `{expected}`",
                function.name, arm.pattern, equation.left
            );
            let mut kernel = equation.right.to_string();
            for (_, from, to) in &synthetic {
                kernel = replace_word(&kernel, from, to);
            }
            let mut named: Vec<&str> = vec![function.name.as_str()];
            named.extend(arm.binders.iter().map(String::as_str));
            named.extend(function.params.iter().map(|param| param.name()));
            for name in named {
                assert_eq!(
                    mentions(&arm.body, name),
                    mentions(&kernel, name),
                    "{}'s arm for {clause} writes `{name}` in `{}`, and the kernel's right side `{kernel}`",
                    function.name,
                    arm.body
                );
            }
            for (term, owner, written_as, clause_name) in &constructors {
                if index_constructors.contains(term) {
                    continue;
                }
                let block = if owner == module {
                    "Datatype".to_owned()
                } else {
                    format!("{owner}.Datatype")
                };
                let token = format!("{block}.{written_as}.{clause_name}");
                assert!(
                    !mentions(&arm.body, &token) || mentions(&kernel, term),
                    "{}'s arm for {clause} writes {term} as `{token}` in `{}`, and the kernel's right \
                     side `{kernel}` does not",
                    function.name,
                    arm.body
                );
            }
            for other in &others {
                assert!(
                    !mentions(&arm.body, other) || mentions(&kernel, other),
                    "{}'s arm for {clause} writes `{other}` in `{}`, and the kernel's right side \
                     `{kernel}` does not",
                    function.name,
                    arm.body
                );
            }
        }
    }
}

/// The relations the tree declares, by module: the clauses each one writes, in the order it writes
/// them, and the names a citation reads them by.
fn relations(declarations: &[(String, Decl)]) -> Vec<(String, ast::Relation)> {
    declarations
        .iter()
        .filter_map(|(module, declaration)| match declaration {
            Decl::Relation(relation) => Some((module.clone(), relation.clone())),
            _ => None,
        })
        .collect()
}

/// A relation is no recursion, so its clauses are read off the emitted `inductive`: one constructor
/// per clause in the declaration's order, and one theorem per clause — the introduction a citation
/// names.
#[test]
fn every_relation_in_the_tree_is_the_inductive_its_clauses_write() {
    let scratch = Scratch::new("relations");
    let root = std_root();
    let declarations = certify::emit::declared(&root).expect("the tree's declarations");
    let held = relations(&declarations);
    assert!(
        !held.is_empty(),
        "the walk found no relation, so it would compare nothing"
    );
    for name in ["Reachable", "Closure"] {
        assert!(
            held.iter().any(|(_, relation)| relation.name == name),
            "the walk misses `{name}`"
        );
    }
    emit(std::slice::from_ref(&root), &scratch.join("lean")).expect("the tree emits");
    let mut modules: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();
    for (module, _) in &held {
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
    for (module, relation) in &held {
        let text = &modules[module];
        let head = format!("inductive {} ", relation.name);
        let at = text
            .find(&head)
            .unwrap_or_else(|| panic!("{module} writes no `{head}`"));
        let mut written = Vec::new();
        for line in text[at..].lines().skip(1) {
            let Some(rest) = line.strip_prefix("  | ") else {
                break;
            };
            let (clause, _) = rest.split_once(" : ").unwrap_or_else(|| {
                panic!("{}'s constructor `{rest}` states no type", relation.name)
            });
            written.push(clause.to_owned());
        }
        let clauses: Vec<String> = relation
            .clauses
            .iter()
            .map(|clause| clause.name.clone())
            .collect();
        assert_eq!(
            written, clauses,
            "{}'s inductive writes {written:?}, and the declaration writes {clauses:?}",
            relation.name
        );
        for clause in &relation.clauses {
            let fact = format!("theorem {}_{} ", relation.name, clause.name);
            assert!(
                text.contains(&fact),
                "{}'s clause {} states no theorem: {fact}",
                relation.name,
                clause.name
            );
        }
    }
}

/// `the` at the sequence's sort: the description's set is `Set (List (Set α))` at the minted type
/// variable, one description for every element sort, its uniqueness binder is typed, and the
/// introduction rewrites the `dite` with `dif_pos` before reading `choose`'s spec.
#[test]
fn a_description_at_the_sequence_sort_emits_its_set_and_its_introduction() {
    let scratch = Scratch::new("described");
    let root = std_root();
    emit(std::slice::from_ref(&root), &scratch.join("lean")).expect("the tree emits");
    let text = std::fs::read_to_string(scratch.join("lean").join("data").join("described.lean"))
        .expect("the module is written");
    for line in [
        "ys ∈ (Set.univ : Set (List (Set α",
        "∀ «ys#the» : List (Set α",
        "rw [dif_pos",
        "(Classical.choose_spec",
    ] {
        assert!(text.contains(line), "`{line}` is not emitted: {text}");
    }
    assert!(
        !text.contains("Set (List (Set (Set ℤ)))"),
        "the description is written at one element sort: {text}"
    );
}

/// A proof by relation induction emits Lean's own induction: the same minimal-element lemma the
/// relation's recursion reads, bridged to `WellFounded`, and `WellFounded.induction` at the
/// statement's own binder, so the statement is a theorem Lean's kernel checks and not a rule's word.
#[test]
fn the_relation_induction_writes_leanings_induction_to_lean() {
    let scratch = Scratch::new("induction");
    let root = std_root();
    emit(std::slice::from_ref(&root), &scratch.join("lean")).expect("the tree emits");
    let text = std::fs::read_to_string(scratch.join("lean").join("int").join("well_founded.lean"))
        .expect("the module is written");
    for line in [
        "theorem Desc_induction {P : ℤ → Prop}",
        "WellFounded.induction (C := fun (x : ℤ) => (x ∈ (Set.univ : Set ℤ)) → (P x))",
        "(Ledger.wellFounded_of_minimal_set (R := Datatype.Desc) Desc_wf)",
        "∈ (Set.univ : Set ℤ) → ((∀ y, y ∈ (Set.univ : Set ℤ) → ((Datatype.Desc y x) → (P y))) → (P x))",
    ] {
        assert!(text.contains(line), "`{line}` is not emitted: {text}");
    }
    assert!(!text.contains("sorry"), "{text}");
    assert!(!text.contains("axiom"), "{text}");
    assert!(!text.contains("opaque"), "{text}");
}
