//! The sequence surface: every term and the sort family parse, print, and parse back.

/// Parse a file, print it, parse the print again, and require the two prints to be the same text.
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

#[test]
fn every_sequence_term_prints_a_form_that_parses_back() {
    let source = "\
opaque Group : Type

def Nothing = nil

def One = cons(1, nil)

def Two = [1, 2]

def Nested_lists = [[1], [2, 3]]

def Total = product([1, 2, 3])

def Size = length([1, 2, 3])

def Second = nth([1, 2, 3], 1, 0)

def Joined = append([1], [2, 3])

def Flat = Seq Int

def Carrier = Seq Group

def Nested = Seq (Seq Int)

def Sets = Seq (Set Int)

def Set_of_sets = power_set(Seq Int)

symbol size : Seq Int -> Int

symbol classes : Set Int -> Int

symbol corners : Set (Set Int) -> Int
";
    let printed = round(source);
    for term in [
        "def Nothing = nil",
        "def One = [1]",
        "def Two = [1, 2]",
        "def Nested_lists = [[1], [2, 3]]",
        "def Total = product([1, 2, 3])",
        "def Size = length([1, 2, 3])",
        "def Second = nth([1, 2, 3], 1, 0)",
        "def Joined = append([1], [2, 3])",
        "def Flat = Seq Int",
        "def Carrier = Seq Group",
        "def Nested = Seq Seq Int",
        "def Sets = Seq Set Int",
        "def Set_of_sets = power_set(Seq Int)",
        "symbol size : Seq Int -> Int",
        "symbol classes : Set Int -> Int",
        "symbol corners : Set Set Int -> Int",
    ] {
        assert!(printed.contains(term), "{term} is missing from {printed}");
    }
}

/// A list literal is the `cons` spine ending in `nil`, and a cons whose tail is not a list literal
/// keeps its own spelling.
#[test]
fn a_list_literal_is_the_cons_spine_ending_in_nil() {
    let printed = round("def Spine = cons(1, cons(2, nil))\ndef Open = cons(1, xs)\n");
    assert!(printed.contains("def Spine = [1, 2]"), "{printed}");
    assert!(printed.contains("def Open = cons(1, xs)"), "{printed}");
}

/// `Seq` and `Set` take a sort, so a numeral, a set constant, or nothing is not a sequence or a set
/// sort.
#[test]
fn seq_applied_to_a_non_sort_is_refused() {
    for source in [
        "def Flat = Seq 5\n",
        "def Flat = Seq Z\n",
        "def Flat = Seq\n",
        "symbol size : Seq 0 -> Int\n",
        "def Classes = Set Z\n",
        "def Classes = Set\n",
        "symbol classes : Set Set -> Int\n",
    ] {
        assert!(
            parse::parse_file(source).is_err(),
            "{source:?} is not a sequence or set sort"
        );
    }
}
