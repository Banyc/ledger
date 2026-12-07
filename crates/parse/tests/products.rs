//! The product sort's surface: `A * B` parses, nests to the right, and prints a form that parses
//! back to the same tree.

use ast::{Decl, SortName, Symbol};

/// The sorts of a one-argument `symbol`'s signature: the argument and the result.
fn signature(source: &str) -> (SortName, SortName) {
    let declarations =
        parse::parse_file(source).unwrap_or_else(|error| panic!("{source:?}: {error:?}"));
    let Decl::Symbol(Symbol {
        arguments, result, ..
    }) = &declarations[0]
    else {
        panic!("{source:?} is no symbol");
    };
    (arguments[0].clone(), result.clone())
}

fn round(source: &str) -> String {
    let first = parse::parse_file(source).expect("the file parses");
    let printed = ast::render(&first);
    let again =
        parse::parse_file(&printed).unwrap_or_else(|error| panic!("{printed:?}: {error:?}"));
    assert_eq!(
        printed,
        ast::render(&again),
        "printing is not stable\n{printed}"
    );
    printed
}

/// `A * B` is one sort, and it nests to the right: `Int * Rat * Real` is `Int * (Rat * Real)`.
#[test]
fn a_product_sort_parses_and_nests_to_the_right() {
    let (argument, result) = signature("symbol s : Int * Rat -> Real\n");
    assert_eq!(
        argument,
        SortName::Product(Box::new(SortName::Int), Box::new(SortName::Rat))
    );
    assert_eq!(result, SortName::Real);
    let (nested, _) = signature("symbol s : Int * Rat * Real -> Real\n");
    assert_eq!(
        nested,
        SortName::Product(
            Box::new(SortName::Int),
            Box::new(SortName::Product(
                Box::new(SortName::Rat),
                Box::new(SortName::Real)
            ))
        )
    );
}

/// A family's argument is one atom, so `Seq Int * Rat` is the product of a sequence and a number,
/// and a sequence of pairs is written in parentheses.
#[test]
fn a_family_argument_is_one_atom_of_a_product() {
    let (argument, _) = signature("symbol s : Seq Int * Rat -> Real\n");
    assert_eq!(
        argument,
        SortName::Product(
            Box::new(SortName::Seq(Box::new(SortName::Int))),
            Box::new(SortName::Rat)
        )
    );
    let (nested, _) = signature("symbol s : Seq (Int * Rat) -> Real\n");
    assert_eq!(
        nested,
        SortName::Seq(Box::new(SortName::Product(
            Box::new(SortName::Int),
            Box::new(SortName::Rat)
        )))
    );
}

/// A parameter may be declared at a product, and the printed form of each of these parses back.
#[test]
fn a_parameter_declared_at_a_product_prints_a_form_that_parses_back() {
    let source = "\
symbol s : Int * Rat -> Real

symbol n : Real -> Int * Rat

symbol t : Seq (Int * (Rat * Real)) -> Set (Int * Rat)

lemma Same(p : Int * Rat):
  prove: p = p
  proof:
    1. p = p by eq_refl
";
    let printed = round(source);
    assert!(printed.contains("Int * Rat"), "{printed}");
    assert!(printed.contains("Seq (Int * (Rat * Real))"), "{printed}");
    assert!(printed.contains("Set (Int * Rat)"), "{printed}");
}

/// The two terms a product sort carries: `pair(a, b)` is its element and `pair_set(A, B)` the set of
/// them, and each prints a form that parses back.
#[test]
fn the_pair_formers_print_forms_that_parse_back() {
    let printed = round(
        "symbol s : Int * Rat -> Int * Rat\n\ndef One = pair(1, 1/1)\n\ndef Both = pair_set(Z, Rat)\n\ndef Nested = pair(pair(1, 2), 3)\n",
    );
    assert!(printed.contains("pair(1, 1/1)"), "{printed}");
    assert!(printed.contains("pair_set(Z, Rat)"), "{printed}");
}
