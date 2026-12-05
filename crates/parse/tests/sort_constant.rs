//! A sort's set constant is its registry row's: the word a quantifier's domain is written with spells
//! the term the row holds, so the parser states no second list of constants.

use ast::sort::{ROWS, constant};
use ast::{Decl, Formula, SortName, Term};

/// The lemma whose one `given` ranges a quantifier over `set`, so a test reads the term the parser
/// built from the word rather than the word it wrote.
fn lemma_over(set: &str) -> String {
    format!(
        "lemma L(P/1):\n  given 1: all x in {set}: P(x)\n  prove: all x in {set}: P(x)\n  \
         proof:\n    2. all x in {set}: P(x) by hypothesis(1)\n"
    )
}

/// The set the first `given` quantifier binds over.
fn bounded(source: &str) -> Term {
    let declarations =
        parse::parse_file(source).unwrap_or_else(|error| panic!("{source:?}: {error:?}"));
    let Decl::Lemma(lemma) = &declarations[0] else {
        panic!("{source:?} is no lemma");
    };
    match &lemma.given[0].formula {
        Formula::All(bind) => bind.set.clone(),
        other => panic!("{source:?} binds no quantifier: `{other}`"),
    }
}

/// Every row's constant is a word the term grammar reads, and the set a quantifier binds over is that
/// row's term: a row added with a constant no term reads, or a word the parser still spells by hand,
/// fails here.
#[test]
fn a_quantifiers_set_is_its_rows_constant() {
    for row in ROWS.iter() {
        let word = row.constant.to_string();
        assert_eq!(
            bounded(&lemma_over(&word)),
            row.constant,
            "`all x in {word}` binds over something other than `{}`'s constant",
            row.sort
        );
    }
}

/// `Z` is `Int`'s constant and no second construct: the word `Z` parses to the row's term, and `Int`
/// is the sort's own spelling, which is no constant at all.
#[test]
fn z_is_ints_constant() {
    let int = constant(&SortName::Int);
    assert_eq!(int.to_string(), "Z", "`Int`'s constant is `Z`");
    assert_eq!(
        bounded(&lemma_over("Z")),
        int,
        "`Z` is not `Int`'s constant"
    );
    assert_eq!(
        ast::sort::constant_sort(&bounded(&lemma_over("Int"))),
        None,
        "`Int` is a sort's spelling, not the constant it names"
    );
}

/// The three sorts a form builds still take the constant the form derives: `Seq Int` is the sequence
/// sort's own constant, `power_set(Z)` the constant of `Set Int`, and each nests.
#[test]
fn the_families_take_the_constant_their_form_derives() {
    let int = SortName::Int;
    let seq = SortName::Seq(Box::new(int.clone()));
    for sort in [
        seq.clone(),
        SortName::Set(Box::new(int.clone())),
        SortName::Set(Box::new(seq)),
    ] {
        let term = constant(&sort);
        assert_eq!(
            bounded(&lemma_over(&term.to_string())),
            term,
            "`all x in {term}` binds over something other than `{sort}`'s constant"
        );
    }
}
