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

/// A `data` declaration prints the line it was written as: its parameters, every constructor's fields
/// in order, each field as the sort it carries, and the `from:` clause. `Tree(A)`, `List(A)`, `Nat` and
/// a three-field shape read back.
#[test]
fn a_data_declaration_prints_the_line_it_was_written_as() {
    let source = "\
data Tree(A) = leaf | node(Tree(A), A, Tree(A))

data List(A) = empty | cell(A, List(A))

data Named(A) = nil | cons(A, Named(A))

data Nat = zero | succ(Nat)

data Colour = red | green | blue from: lean:New.Colour

data Point(A, B) = origin | at(A, B, Int)
";
    round(source).expect("the data declarations round trip");
    let printed = ast::render(&parse::parse_file(source).expect("the file parses"));
    for line in [
        "data Tree(A) = leaf | node(Tree(A), A, Tree(A))",
        "data List(A) = empty | cell(A, List(A))",
        "data Named(A) = nil | cons(A, Named(A))",
        "data Nat = zero | succ(Nat)",
        "data Colour = red | green | blue from: lean:New.Colour",
        "data Point(A, B) = origin | at(A, B, Int)",
    ] {
        assert!(printed.contains(line), "{line} is missing from {printed}");
    }
}

/// A field is a sort, written as a signature writes one: the declared sort at the names it is applied
/// to, a parameter, or a sort an existing declaration names. Whether the sort is the declared one is
/// the declaration's question, so the surface prints what it was given.
#[test]
fn a_field_is_the_sort_it_carries() {
    for source in [
        "data Tree(A) = node(Tree(B))\n",
        "data Tree(A) = node(Tree)\n",
        "data Tree(A) = node(Int)\n",
        "data Tree(A) = node(A)\n",
        "data Tree(A) = node(Seq Int, Set A, Int * Rat)\n",
        "data Tree(A) = node(Group)\n",
    ] {
        round(source).unwrap_or_else(|reason| panic!("{source:?}: {reason}"));
    }
    for source in ["data Tree(A) = node(A, )\n", "data Tree(A) = node(\n"] {
        let error = parse::parse_file(source).expect_err("no such field");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{source:?}: {error:?}"
        );
    }
}

/// A constructor is a term of the declaration's sort: its name stands wherever a value is, in `=` and
/// as a predicate's argument, and the line prints and parses back.
#[test]
fn a_constructor_term_stands_where_a_value_does() {
    let source = "\
data Tree(A) = leaf | node(Tree(A), A, Tree(A))

predicate Rooted : Set (Seq Int)

lemma A_node_holds_its_kids:
  prove: Tree_node(Tree_leaf, 1, Tree_leaf) = Tree_leaf => Rooted(Tree_leaf)
  proof:
    1. Tree_node(Tree_leaf, 1, Tree_leaf) = Tree_leaf by eq_refl
";
    round(source).expect("the constructor terms round trip");
    let declarations = parse::parse_file(source).expect("the file parses");
    let ast::Decl::Lemma(lemma) = declarations.last().expect("a lemma") else {
        panic!("a lemma");
    };
    let ast::Formula::Imply(condition, conclusion) = &lemma.prove else {
        panic!("an implication");
    };
    assert_eq!(
        condition.to_string(),
        "Tree_node(Tree_leaf, 1, Tree_leaf) = Tree_leaf"
    );
    assert_eq!(conclusion.to_string(), "Rooted(Tree_leaf)");
    assert_eq!(
        ast::render(&declarations),
        ast::render(&parse::parse_file(&ast::render(&declarations)).expect("the printed form"))
    );
}
