//! The printer writes a canonical form: every fixture's printed form parses, and prints the same again.

use std::path::{Path, PathBuf};

fn round(source: &str) -> Result<(), String> {
    let first = parse::parse_file(source).map_err(|error| format!("{error:?}"))?;
    let printed = ast::render(&first);
    let again = parse::parse_file(&printed).map_err(|error| format!("{printed:?}: {error:?}"))?;
    let reprinted = ast::render(&again);
    if printed != reprinted {
        return Err(format!(
            "printing is not stable:\n{printed}\n---\n{reprinted}"
        ));
    }
    Ok(())
}

/// Every `.ledger` file the tree holds, so a new fixture is covered without a list to edit.
fn fixtures() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut found = Vec::new();
    for directory in ["std", "tests"] {
        walk(&root.join(directory), &mut found);
    }
    found.sort();
    found
}

fn walk(directory: &Path, found: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path: PathBuf = entry.path();
        if path.is_dir() {
            walk(&path, found);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "ledger")
        {
            found.push(path.display().to_string());
        }
    }
}

#[test]
fn every_fixture_prints_a_form_that_parses_back() {
    let files = fixtures();
    assert!(!files.is_empty(), "the tree holds no fixture");
    for file in files {
        let source = std::fs::read_to_string(&file).expect("the fixture is in the tree");
        if let Err(reason) = round(&source) {
            panic!("{file}: {reason}");
        }
    }
}

/// The rational and imaginary literals are one token each, reduce, and print a form that parses
/// back: `2/4` is the same term as `1/2`, and `i` alone is `1/1 i`.
#[test]
fn the_new_literals_print_a_form_that_parses_back() {
    let source = "def Half = 2/4\n\ndef Neg = -1/2\n\ndef Both = 1/2 + 3/4 i\n\ndef Unit = i\n";
    round(source).expect("the new literals round trip");
    let printed = ast::render(&parse::parse_file(source).expect("the file parses"));
    for term in ["1/2", "-1/2", "1/2 + 3/4 i", "1/1 i"] {
        assert!(printed.contains(term), "{term} is missing from {printed}");
    }
}

#[test]
fn the_number_sets_print_a_form_that_parses_back() {
    let source = "def R = Rat\n\ndef C = Complex\n\ndef S = power_set(Z)\n";
    round(source).expect("the number sets round trip");
    let printed = ast::render(&parse::parse_file(source).expect("the file parses"));
    for term in ["def R = Rat", "def C = Complex", "power_set(Z)"] {
        assert!(printed.contains(term), "{term} is missing from {printed}");
    }
}

#[test]
fn a_use_written_first_prints_last() {
    let source = "use crate::order::Le;\n\ndef Le_here = 0 = 0\n";
    let printed = ast::render(&parse::parse_file(source).expect("the file parses"));
    assert!(printed.starts_with("def Le_here"), "{printed}");
    assert!(
        printed.trim_end().ends_with("use crate::order::Le;"),
        "{printed}"
    );
}

/// A `from:` clause is the last one a `symbol`, a `predicate` or an `opaque` carries, and the printer
/// writes it: a dropped clause would print a declaration whose meaning is unbacked again.
#[test]
fn a_from_clause_prints_back_and_is_asserted_present() {
    let source = "\
opaque Group : Type from: lean:Algebra.Group

predicate Short : Complex from: lean:New.Endgame.Short

symbol zeta : Complex -> Complex from: lean:New.zeta

predicate Rh from: lean:New.Endgame.Rh

symbol c : Complex from: lean:New.c

symbol swap : Group -> Group -> Group
";
    round(source).expect("the from clauses round trip");
    let printed = ast::render(&parse::parse_file(source).expect("the file parses"));
    for clause in [
        "opaque Group : Type from: lean:Algebra.Group",
        "predicate Short : Complex from: lean:New.Endgame.Short",
        "symbol zeta : Complex -> Complex from: lean:New.zeta",
        "predicate Rh from: lean:New.Endgame.Rh",
        "symbol c : Complex from: lean:New.c",
        "symbol swap : Group -> Group -> Group",
    ] {
        assert!(
            printed.contains(clause),
            "{clause} is missing from {printed}"
        );
    }
}

/// A `data` declaration prints the line it was written as: its parameters, every constructor's
/// fields in order, and the `from:` clause. A recursion prints as the datatype applied to its
/// parameters, or as the bare name when it takes none; a payload as the parameter's own name.
#[test]
fn a_data_declaration_prints_the_line_it_was_written_as() {
    let source = "\
data Tree(A) = leaf | node(Tree(A), A, Tree(A))

data Colour = red | green | blue from: lean:New.Colour

data Pair(A) = both(A, A, Pair(A))

data Nat = zero | succ(Nat)
";
    round(source).expect("the data declarations round trip");
    let printed = ast::render(&parse::parse_file(source).expect("the file parses"));
    for line in [
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A))",
        "data Colour = red | green | blue from: lean:New.Colour",
        "data Pair(A) = both(A, A, Pair(A))",
        "data Nat = zero | succ(Nat)",
    ] {
        assert!(printed.contains(line), "{line} is missing from {printed}");
    }
}

/// A field is the datatype applied to argument names or a parameter's payload, and nothing else. The
/// arguments are the surface's and print back; whether they are the declaration's own is the
/// expansion's question, and it refuses the ones that are not.
#[test]
fn a_field_is_a_recursion_or_a_payload() {
    round("data Tree(A) = node(Tree(B))\n").expect("a recursion at other arguments prints back");
    round("data Tree(A) = node(Tree)\n").expect("a recursion at no arguments prints back");
    for source in [
        "data Tree(A) = node(Int)\n",
        "data Tree(A) = node(A, )\n",
        "data Tree(A) = node(\n",
        "data Tree(A) node(A)\n",
    ] {
        let error = parse::parse_file(source).expect_err("no such field");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{source:?}: {error:?}"
        );
    }
}
