//! `i` names the imaginary unit, so a declaration cannot bind it as a variable.

/// A declaration that binds `i` is not a declaration the parser accepts, and `i` still parses as
/// the term it names.
#[test]
fn the_unit_is_a_keyword_and_not_a_name() {
    for source in [
        "def i = 0\n",
        "lemma L(i):\n  prove: i = i\n  proof:\n    1. i = i by eq_refl\n",
        "lemma L(x):\n  prove: x = x\n  proof:\n    i. x = x by eq_refl\n",
    ] {
        let error = parse::parse_file(source).expect_err("`i` is a literal, not a name");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{source:?}: {error:?}"
        );
    }
    let file = parse::parse_file("def Unit = i\n").expect("`i` parses as the unit");
    assert!(ast::render(&file).contains("def Unit = 1/1 i"));
}

/// The substitution engine invents `base?index`, so `?` ends an identifier: a declaration cannot
/// spell an invented name, and a fresh name never meets a name the file writes.
#[test]
fn an_invented_name_separator_is_not_a_name() {
    for source in [
        "lemma L(x?0):\n  prove: x = x\n  proof:\n    1. x = x by eq_refl\n",
        "def D = 1\nlemma L(x):\n  prove: x?0 = x\n  proof:\n    1. x?0 = x by hypothesis(1)\n",
        "def D?0 = 0\n",
    ] {
        let error = parse::parse_file(source).expect_err("`?` is not a name character");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{source:?}: {error:?}"
        );
    }
}

/// A word a term can be spelled with is a keyword too: no declaration binds one as a variable, so
/// the set a term names and a name a file writes are never the same word. `lexeme::KEYWORDS` spells
/// a sort's constant by hand beside `sort::ROWS`, so a constant added to a row is added there too.
#[test]
fn a_term_spelling_is_not_a_name() {
    for row in ast::sort::ROWS.iter() {
        let word = row.constant.to_string();
        let source = format!("def {word} = 0\n");
        let error = parse::parse_file(&source).expect_err("a term spelling is not a name");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{word}: {error:?}"
        );
    }
}

/// A term former's word is a keyword too, in the term it writes and in the binding it takes: a
/// `def` or a parameter named after one would be a name the grammar reads as a former, and
/// `of_fn(1, j, 3)` would silently be the former and not the file's own three-argument name.
#[test]
fn a_former_spelling_is_not_a_name() {
    for word in [
        "repeat", "gfold", "powers", "of_fn", "cond", "pair", "pair_set",
    ] {
        for source in [
            format!("def {word} = 0\n"),
            format!(
                "lemma L({word} : Int):\n  prove: {word} = {word}\n  proof:\n    1. {word} = {word} by eq_refl\n"
            ),
        ] {
            let error = parse::parse_file(&source).expect_err("a former's word is not a name");
            assert!(
                format!("{error:?}").contains("a declaration was expected"),
                "{source:?}: {error:?}"
            );
        }
    }
}

/// `example` is a declaration word, so no declaration binds it as a name.
#[test]
fn an_example_word_is_not_a_name() {
    let error = parse::parse_file("def example = 0\n").expect_err("`example` is a keyword");
    assert!(
        format!("{error:?}").contains("a declaration was expected"),
        "{error:?}"
    );
}

/// `axiom` is a declaration word too, so no declaration binds it as a name.
#[test]
fn an_axiom_word_is_not_a_name() {
    let error = parse::parse_file("def axiom = 0\n").expect_err("`axiom` is a keyword");
    assert!(
        format!("{error:?}").contains("a declaration was expected"),
        "{error:?}"
    );
}

/// `opaque` and `Type` are the carrier declaration's words, so no declaration binds either as a
/// name and a sort name cannot be `Type`.
#[test]
fn a_carrier_declaration_word_is_not_a_name() {
    for word in ["opaque", "Type"] {
        let source = format!("def {word} = 0\n");
        let error = parse::parse_file(&source).expect_err("a declaration word is not a name");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{word}: {error:?}"
        );
    }
    let error = parse::parse_file("symbol identity : Type -> Type\n")
        .expect_err("`Type` is the carrier's sort, not a ledger sort name");
    assert!(
        format!("{error:?}").contains("a declaration was expected"),
        "{error:?}"
    );
}

/// A parameter's sort is the sort grammar a `symbol` or `predicate` signature writes, so `Z` — the
/// set constant of `Int` and not a sort — is refused there. A value parameter writes a sort or
/// nothing, a predicate writes its arity, and a parameter that tries to write both is no parameter.
#[test]
fn a_parameter_sort_is_a_sort() {
    for source in [
        "lemma L(a : Z):\n  prove: a = a\n  proof:\n    1. a = a by eq_refl\n",
        "def D(a : Z) = a\n",
        "lemma L(P/1 : Int):\n  prove: 0/1 = 0/1\n  proof:\n    1. 0/1 = 0/1 by rat_arith\n",
        "lemma L(a :):\n  prove: a = a\n  proof:\n    1. a = a by eq_refl\n",
    ] {
        let error = parse::parse_file(source).expect_err("`Z` and nothing are not sorts");
        assert!(
            format!("{error:?}").contains("a declaration was expected"),
            "{source:?}: {error:?}"
        );
    }
    let printed = ast::render(
        &parse::parse_file(
            "lemma L(a : Int, b : Set (Seq Int), c : Group, d):\n  prove: d = d\n  \
             proof:\n    1. d = d by eq_refl\n",
        )
        .expect("a parameter writes the sort grammar"),
    );
    assert!(
        printed.contains("lemma L(a : Int, b : Set Seq Int, c : Group, d):"),
        "{printed}"
    );
}

/// A constructor position is contextual: after `=` or `|` a clause is `Name` or `Name(fields…)` and
/// no other production claims the word, so `nil` and `cons` name a declaration's constructors while
/// every other position still refuses them as identifiers.
#[test]
fn a_constructor_position_reads_a_keyword_as_a_name() {
    let source = "data List(A) = nil | cons(A, List(A))\n";
    let printed = ast::render(&parse::parse_file(source).expect("a clause reads its constructor"));
    assert!(
        printed.contains("data List(A) = nil | cons(A, List(A))"),
        "{printed}"
    );
    for word in [
        "some", "all", "given", "prove", "suppose", "end", "nil", "cons",
    ] {
        for source in [
            format!("def {word} = 0\n"),
            format!("lemma L({word}):\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n"),
        ] {
            let error = parse::parse_file(&source).expect_err("a keyword is no identifier");
            assert!(
                format!("{error:?}").contains("a declaration was expected"),
                "{source:?}: {error:?}"
            );
        }
    }
}
