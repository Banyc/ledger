//! `Tree(Z)` as a code set: `docs/plan/datatype.md` §1's encoding with a relational label and a
//! level field, corrected by both of that section's measurements. `check` runs the fixture installed
//! in a crate root, so its `use` lines resolve, and `certify` runs the same tree under the pin.

mod harness;

use std::path::Path;

use harness::{Scratch, installed_file, run, tree};

/// The fixture: the definitions, the laws the encoding reads at each layer, and the two the
/// expansion's generated families are stated after, the case split and the induction principle.
fn fixture() -> String {
    tree("data/tree.ledger")
}

/// The acceptance file: the same `use` lines and one `data` declaration, so every definition and
/// every proof below it is the expansion's.
fn generated() -> String {
    tree("data/generated_tree.ledger")
}

/// A second datatype of the shape, with other names: nothing below its one `data` line is written
/// for `Tree`, so a file that checks is a shape the generator expands and no name it was tuned to.
fn generated_bin() -> String {
    tree("data/generated_bin.ledger")
}

/// A second datatype of the other shape, with other names: `Chain(A) = stop | step(Chain(A), A)`,
/// whose record has three fields and whose kid is its successor.
fn generated_list() -> String {
    tree("data/generated_list.ledger")
}

/// A third datatype of the third shape, with other names: `Count = stop | step(Count)`, whose record
/// has two fields and no payload slot at all.
fn generated_nat() -> String {
    tree("data/generated_nat.ledger")
}

/// The payload-free fixture: the two-field record, the successor address, and the six laws.
fn fixture_nat() -> String {
    tree("data/nat.ledger")
}

/// A path of the repository, for the pin.
fn at(path: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
        .display()
        .to_string()
}

/// The provisioned pin the release gate runs Lean in: `crates/certify/lean` unless `LEDGER_LEAN`
/// names another, which the binary reads for itself.
fn pin() -> String {
    std::env::var("LEDGER_LEAN").unwrap_or_else(|_| at("crates/certify/lean"))
}

/// Every declaration of the fixture is accepted, its reading of the description included.
#[test]
fn the_tree_encoding_checks() {
    let scratch = Scratch::new("data");
    let main = installed_file(&scratch, &fixture(), "tree");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("tree.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 254 checked, 0 refused")),
        "{text}"
    );
    assert!(text.contains("ok   def   Level_of"), "{text}");
    assert!(text.contains("ok   lemma Level_at"), "{text}");
    assert!(text.contains("ok   def   Block_level"), "{text}");
    assert!(text.contains("ok   lemma Block_unique"), "{text}");
    assert!(text.contains("ok   lemma Block_at"), "{text}");
    assert!(text.contains("ok   def   Block_in"), "{text}");
    assert!(text.contains("ok   def   Block_seq"), "{text}");
    assert!(text.contains("ok   lemma Block_level_is"), "{text}");
    assert!(text.contains("ok   lemma Block_seq_card_of"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_finite"), "{text}");
    // The library's own facts are the library's: the expansion cites each from its `std` file.
    for (file, lemma) in [
        ("std/set/cardinality.ledger", "Rank_append"),
        ("std/set/cardinality.ledger", "One_card"),
        ("std/set/cardinality.ledger", "Card_zero_empty"),
        ("std/int/order.ledger", "Block_apart"),
        ("std/int/order.ledger", "Two_cancel"),
        ("std/int/binary.ledger", "Pow_two_unique"),
        ("std/int/binary.ledger", "Pow_two_of_double"),
        ("std/int/binary.ledger", "Pow_two_half_at"),
    ] {
        assert!(
            text.contains(&format!("{file}: ok   lemma {lemma}")),
            "{file} proves {lemma}: {text}"
        );
    }
    assert!(text.contains("ok   lemma Length_nonneg_int"), "{text}");
    assert!(text.contains("ok   lemma Spine_read"), "{text}");
    assert!(text.contains("ok   lemma Level_unique"), "{text}");
    assert!(text.contains("ok   lemma Level_tiling"), "{text}");
    assert!(text.contains("ok   lemma Level_between"), "{text}");
    assert!(text.contains("ok   lemma Unshift_in"), "{text}");
    assert!(text.contains("ok   lemma Unshift_out"), "{text}");
    assert!(text.contains("ok   lemma Unshift_range"), "{text}");
    assert!(text.contains("ok   lemma Level_seq"), "{text}");
    assert!(text.contains("ok   lemma Shift_count"), "{text}");
    assert!(text.contains("ok   lemma Domain_node"), "{text}");
    assert!(text.contains("ok   lemma Root_apart"), "{text}");
    assert!(text.contains("ok   lemma Im_apart"), "{text}");
    assert!(text.contains("ok   lemma Tree_rank_c"), "{text}");
    assert!(text.contains("ok   lemma Unshift_left_eq"), "{text}");
    assert!(text.contains("ok   lemma Unshift_right_eq"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_left"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_right"), "{text}");
    assert!(text.contains("ok   lemma Tree_inj"), "{text}");
    // The arity carries the two tags the constructors write, and the node's nine conjuncts count five.
    assert!(text.contains("ok   lemma Arity_tag"), "{text}");
    assert!(text.contains("ok   lemma Tag_two_refused"), "{text}");
    assert!(text.contains("ok   lemma Tag_zero_or_one"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_root"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_range"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_payload"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_closure"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_unique"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_finite"), "{text}");
    assert!(text.contains("ok   lemma Node_in_power"), "{text}");
    assert!(text.contains("ok   lemma Kid_shift_in"), "{text}");
    assert!(text.contains("ok   lemma Kid_shift_out"), "{text}");
    assert!(text.contains("ok   lemma Kids_root"), "{text}");
    assert!(text.contains("ok   lemma Kids_left_card"), "{text}");
    assert!(text.contains("ok   lemma Kids_right_card"), "{text}");
    assert!(text.contains("ok   lemma Arity_at"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_arity"), "{text}");
    assert!(text.contains("ok   lemma Ok_payload_at"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_range"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_payload"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_unique"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_length"), "{text}");
    assert!(text.contains("ok   lemma Unshift_source_level"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_levels"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kid_in"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kid_out"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kids"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kids_card"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_arity"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_closure"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_root"), "{text}");
    assert!(text.contains("ok   lemma Root_tag_one"), "{text}");
    assert!(text.contains("ok   lemma Zero_kids"), "{text}");
    assert!(text.contains("ok   lemma Root_only"), "{text}");
    assert!(text.contains("ok   lemma Leaf_law"), "{text}");
    assert!(text.contains("ok   lemma Block_case"), "{text}");
    assert!(text.contains("ok   lemma Node_law"), "{text}");
    assert!(text.contains("ok   lemma Node_branch"), "{text}");
    assert!(text.contains("ok   lemma Tree_cases"), "{text}");
    assert!(text.contains("ok   lemma Kid_rank_right"), "{text}");
    assert!(text.contains("ok   lemma Tree_induction"), "{text}");
}

/// The same tree certifies: Lean's kernel takes the code set, the leaf's membership in it, the leaf's
/// nine conjuncts, its address readback, the law that a leaf and a node are apart, and the address
/// blocks' union counted at `Seq Int`. Measured: 270 s, the library a copy of `std` brings.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_tree_encoding_certifies() {
    let scratch = Scratch::new("data-certify");
    let main = installed_file(&scratch, &fixture(), "tree");
    let out = scratch.join("lean");
    let pin = pin();
    let (code, text) = run(&[
        "certify",
        &main.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("tree.lean"))
        .unwrap_or_else(|error| panic!("the fixture writes tree.lean: {error}: {text}"));
    for law in [
        "theorem Leaf_domain",
        "theorem Leaf_ok",
        "theorem Tree_leaf_mem",
        "theorem Leaf_node_apart",
        "theorem Domain_node",
        "theorem Tree_rank_c",
        "theorem Kid_rank_left",
        "theorem Unshift_left_eq",
        "theorem Unshift_right_eq",
        "theorem Ok_unshift_left",
        "theorem Ok_unshift_range",
        "theorem Ok_unshift_payload",
        "theorem Ok_unshift_unique",
        "theorem Ok_unshift_length",
        "theorem Tree_inj",
        "theorem Tree_cases",
        "theorem Tree_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
}

/// The acceptance file certifies: the expansion is emitted as it stands, so Lean checks the same
/// statements the replay checks and the six laws are theorems about the same code set.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_generated_tree_certifies() {
    let scratch = Scratch::new("data-generated-certify");
    let main = installed_file(&scratch, &generated(), "tree");
    let out = scratch.join("lean");
    let pin = pin();
    let (code, text) = run(&[
        "certify",
        &main.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("tree.lean"))
        .unwrap_or_else(|error| panic!("the fixture writes tree.lean: {error}: {text}"));
    for law in [
        "theorem Tree_leaf_mem",
        "theorem Tree_inj",
        "theorem Tree_disjoint",
        "theorem Tree_rank_c",
        "theorem Tree_cases",
        "theorem Tree_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
}

/// The second datatype certifies: Lean takes the same 252 theorems under the other names, so the
/// module is the shape's and not a transcription of `tests/data/tree.lean`.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_generated_bin_certifies() {
    let scratch = Scratch::new("data-generated-bin-certify");
    let main = installed_file(&scratch, &generated_bin(), "bin");
    let out = scratch.join("lean");
    let pin = pin();
    let (code, text) = run(&[
        "certify",
        &main.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("bin.lean"))
        .unwrap_or_else(|error| panic!("the fixture writes bin.lean: {error}: {text}"));
    for law in [
        "theorem Bin_tip_mem",
        "theorem Bin_inj",
        "theorem Bin_disjoint",
        "theorem Bin_rank_c",
        "theorem Bin_cases",
        "theorem Bin_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
}

/// The declaration `docs/plan/datatype.md` §1 gives and this file hand-encodes: one constructor of no
/// fields and one of two recursive fields, with the payload in the field between them.
fn declaration() -> ast::Data {
    declaration_of("data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n")
}

/// The unary shape's declaration, as `std/data/list.ledger` writes it. `nil` and `cons` are the
/// sequence literal and constructor, so the surface spells this list's constructors otherwise.
fn unary_declaration() -> ast::Data {
    declaration_of("data List(A) = empty | cell(List(A), A)\n")
}

fn declaration_of(source: &str) -> ast::Data {
    let mut declarations = parse::parse_file(source).expect("the declaration parses");
    match declarations.pop() {
        Some(ast::Decl::Data(data)) => data,
        other => panic!("the surface parses a `data` declaration, and got {other:?}"),
    }
}

/// The hand-written file's own declarations, so the equivalence is against the text that proves every
/// law and not against a transcription of it.
fn hand() -> Vec<ast::Decl> {
    let text =
        std::fs::read_to_string(tree("data/tree.ledger")).expect("the fixture is in the tree");
    parse::parse_file(&text).expect("the hand-written encoding parses")
}

/// The unary shape's hand-written file, the one whose 121 declarations prove all six laws.
fn hand_unary() -> Vec<ast::Decl> {
    let text =
        std::fs::read_to_string(tree("data/list.ledger")).expect("the fixture is in the tree");
    parse::parse_file(&text).expect("the hand-written unary encoding parses")
}

/// The payload-free shape's hand-written file, the one whose 115 declarations prove all six laws.
fn hand_nullary() -> Vec<ast::Decl> {
    let text =
        std::fs::read_to_string(tree("data/nat.ledger")).expect("the fixture is in the tree");
    parse::parse_file(&text).expect("the hand-written payload-free encoding parses")
}

fn nullary_declaration() -> ast::Data {
    declaration_of("data Nat = zero | succ(Nat)\n")
}

fn hand_named(name: &str) -> ast::Decl {
    hand()
        .into_iter()
        .find(|declaration| declaration.name() == Some(name))
        .unwrap_or_else(|| panic!("the hand-written file declares {name}"))
}

/// §2's table, read back: the internals, the well-formedness predicate, the code set, the
/// constructors and the rank are the thirteen definitions `tests/data/tree.ledger` writes by hand,
/// formula for formula, and the printer's form is canonical so two equal formulas print one line.
#[test]
fn the_generated_encoding_is_the_hand_written_one() {
    let generated = kernel::data::encoding(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape expands");
    let hand = hand();
    let names = [
        "Label",
        "Level",
        "Domain",
        "Kids",
        "Shift",
        "Unshift",
        "Arity",
        "Arity_of",
        "Ok",
        "Tree",
        "Tree_leaf",
        "Tree_node",
        "Tree_rank",
    ];
    assert_eq!(
        generated.len(),
        names.len(),
        "the encoding is {} declarations: {:?}",
        names.len(),
        generated.iter().map(ast::Decl::name).collect::<Vec<_>>()
    );
    for name in names {
        let ours = generated
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the expansion writes {name}"));
        let theirs = hand
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the hand-written file declares {name}"));
        assert_eq!(
            ours.to_string(),
            theirs.to_string(),
            "{name} is not the hand-written declaration"
        );
    }
}

/// §2's table for the lemmas: each statement is the one the hand-written file states. The node's
/// membership has no hand-written lemma — the file proves its nine `Ok` conjuncts separately — which
/// is the spec gap the generator's own `X_c_in` names.
#[test]
fn the_generated_lemmas_state_what_the_hand_written_ones_state() {
    let generated = kernel::data::statements(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape states its lemmas");
    let stated: Vec<String> = generated
        .iter()
        .map(|generated| {
            let text = ast::Decl::Lemma(generated.clone()).to_string();
            text.split("\n  proof:")
                .next()
                .expect("a statement precedes the proof")
                .to_owned()
        })
        .collect();
    assert_eq!(
        stated.len(),
        6,
        "the six families are memberships, injectivity, disjointness, rank, cases and the principle"
    );
    for name in [
        "Tree_leaf_mem",
        "Tree_inj",
        "Tree_disjoint",
        "Tree_rank_c",
        "Tree_cases",
        "Tree_induction",
    ] {
        let ours = generated
            .iter()
            .find(|generated| generated.name == name)
            .unwrap_or_else(|| panic!("the expansion states {name}"));
        let text = ast::Decl::Lemma(ours.clone()).to_string();
        let statement = text
            .split("\n  proof:")
            .next()
            .expect("a statement precedes the proof");
        let theirs = hand_named(name).to_string();
        let theirs = theirs
            .split("\n  proof:")
            .next()
            .expect("the hand-written lemma has a proof");
        assert_eq!(
            statement, theirs,
            "{name} is not the hand-written statement"
        );
    }
}

/// The expansion is the whole hand file and nothing else: thirteen definitions, the bridge's three,
/// the script's proofs and the six laws, so a file declaring the datatype alone holds every law the
/// hand file proves.
#[test]
fn the_expansion_writes_the_whole_hand_written_block() {
    let block = kernel::data::expand(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape expands with its proofs");
    assert_eq!(block.len(), 257, "the hand file's declaration count");
    let proofs = block
        .iter()
        .filter(|declaration| {
            matches!(declaration, ast::Decl::Lemma(lemma) if matches!(lemma.body, ast::LemmaBody::Proof(_)))
        })
        .count();
    assert_eq!(
        proofs, 228,
        "every lemma the hand file proves is proved here"
    );
    for name in [
        "Tree_leaf_mem",
        "Tree_inj",
        "Tree_disjoint",
        "Tree_rank_c",
        "Tree_cases",
        "Tree_induction",
    ] {
        let ours = block
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the expansion writes {name}"));
        assert_eq!(
            statement(ours),
            statement(&ast::Decl::Lemma(stated(name))),
            "{name} states the generator's statement, and then proves it"
        );
    }
}

/// The bridge is a function of the declaration: the two constructor graphs and the rank name, whose
/// text names the declaration's own constructors and its own rank relation, and a second declaration
/// of the shape emits the same three definitions with its names in place of `Tree`'s.
#[test]
fn the_bridge_is_written_from_the_declaration_s_own_names() {
    let two_kids = |source: &str| {
        kernel::data::expand(&declaration_of(source), &std::collections::BTreeSet::new())
            .expect("the shape expands")
    };
    let tree = two_kids("data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n");
    let bin = two_kids("data Bin(A) = tip | fork(Bin(A), A, Bin(A))\n");
    let text = |block: &Vec<ast::Decl>, name: &str| {
        block
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the expansion writes {name}"))
            .to_string()
    };
    assert_eq!(
        text(&tree, "Tree_leaf_graph"),
        "def Tree_leaf_graph(t : Set Seq Int) = t = Tree_leaf"
    );
    assert_eq!(
        text(&tree, "Tree_node_graph"),
        "def Tree_node_graph(l : Set Seq Int, x : Int, r : Set Seq Int, t : Set Seq Int) = t = \
         Tree_node(l, x, r)"
    );
    assert_eq!(
        text(&bin, "Rank"),
        text(&tree, "Rank").replace("Tree", "Bin"),
        "the rank name is the interface's, and its body is the shape's own relation"
    );
    for (theirs, ours) in [
        ("Tree_leaf_graph", "Bin_tip_graph"),
        ("Tree_node_graph", "Bin_fork_graph"),
    ] {
        let renamed = text(&tree, theirs)
            .replace("Tree_leaf", "Bin_tip")
            .replace("Tree_node", "Bin_fork")
            .replace("Tree", "Bin")
            .replace("leaf", "tip")
            .replace("node", "fork");
        assert_eq!(
            renamed,
            text(&bin, ours),
            "{ours} differs only in its names"
        );
    }
}

/// The induction is the interface's: one citation of `Data_induction` at the bridge's graphs and
/// rank, with its six givens discharged above it. A one-kid shape has no `C1/4` graph, so it writes
/// no bridge and keeps the script's principle.
#[test]
fn the_induction_is_one_citation_of_the_interface() {
    let block = kernel::data::expand(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape expands with its proofs");
    let induction = block
        .iter()
        .find(|declaration| declaration.name() == Some("Tree_induction"))
        .expect("the expansion writes the principle")
        .to_string();
    assert!(
        induction.contains(
            "by Data_induction(3, 9, 29, 32, 43, 62, Code = Tree, C0 = Tree_leaf_graph(u), u = u, \
             C1 = Tree_node_graph(l, x, r, w), l = l, x = x, r = r, w = w, P = P(t), t = t, Rank = \
             Rank(s, m), s = s, m = m)"
        ),
        "the principle cites the interface: {induction}"
    );
    let unary = kernel::data::expand(&unary_declaration(), &std::collections::BTreeSet::new())
        .expect("the unary shape expands with its proofs");
    for name in ["List_empty_graph", "List_cell_graph", "Rank"] {
        assert!(
            !unary
                .iter()
                .any(|declaration| declaration.name() == Some(name)),
            "a one-kid shape writes no {name}: `C1/4` has no fourth hole for it"
        );
    }
    assert!(
        unary
            .iter()
            .find(|declaration| declaration.name() == Some("List_induction"))
            .expect("the unary expansion writes the principle")
            .to_string()
            .contains("by Induction("),
        "the unary principle is still the script's"
    );
}

/// The statement the generator emits for one of the six laws, with its proof left out.
fn stated(name: &str) -> ast::Lemma {
    let stated = kernel::data::statements(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape states its lemmas");
    stated
        .into_iter()
        .find(|lemma| lemma.name == name)
        .unwrap_or_else(|| panic!("the generator states {name}"))
}

/// The script is the hand file's proofs, so a declaration it carries states what the hand file's does.
/// The bridge's three definitions are the generator's.
#[test]
fn the_proof_script_states_what_the_hand_written_file_states() {
    let block = kernel::data::expand(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape expands");
    let hand = hand();
    for declaration in &block {
        let Some(name) = declaration.name() else {
            continue;
        };
        // The bridge is the generator's, not the hand file's.
        if matches!(name, "Tree_leaf_graph" | "Tree_node_graph" | "Rank") {
            continue;
        }
        let theirs = hand
            .iter()
            .find(|theirs| theirs.name() == Some(name))
            .unwrap_or_else(|| panic!("the hand-written file declares {name}"));
        assert_eq!(
            statement(declaration),
            statement(theirs),
            "{name} is not the hand-written declaration"
        );
    }
}

/// The unary shape's encoding is the hand-written three-field one: twenty definitions, formula for
/// formula, with the record's level field gone and the arity relation's fielded row counting one kid.
#[test]
fn the_generated_unary_encoding_is_the_hand_written_one() {
    let generated =
        kernel::data::encoding(&unary_declaration(), &std::collections::BTreeSet::new())
            .expect("the unary shape expands");
    let hand = hand_unary();
    // `nil` and `cons` are keywords, so the hand file's two names are read at the declaration's.
    let names = [
        ("Label", "Label"),
        ("Domain", "Domain"),
        ("Kids", "Kids"),
        ("Shift", "Shift"),
        ("Unshift", "Unshift"),
        ("Arity", "Arity"),
        ("Arity_of", "Arity_of"),
        ("Ok_root", "Ok_root"),
        ("Ok_range", "Ok_range"),
        ("Ok_closure", "Ok_closure"),
        ("Ok_unique", "Ok_unique"),
        ("Ok_payload", "Ok_payload"),
        ("Ok_arity", "Ok_arity"),
        ("Ok_finite", "Ok_finite"),
        ("Ok_length", "Ok_length"),
        ("Ok", "Ok"),
        ("List", "List"),
        ("List_empty", "List_nil"),
        ("List_cell", "List_cons"),
        ("List_rank", "List_rank"),
    ];
    assert_eq!(
        generated.len(),
        names.len(),
        "the encoding is {} declarations: {:?}",
        names.len(),
        generated.iter().map(ast::Decl::name).collect::<Vec<_>>()
    );
    for (name, hand_name) in names {
        let ours = generated
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the expansion writes {name}"));
        let theirs = hand
            .iter()
            .find(|declaration| declaration.name() == Some(hand_name))
            .unwrap_or_else(|| panic!("the hand-written file declares {hand_name}"));
        assert_eq!(
            ours.to_string(),
            theirs
                .to_string()
                .replace("List_nil", "List_empty")
                .replace("List_cons", "List_cell"),
            "{name} is not the hand-written declaration"
        );
    }
}

/// The unary shape's six laws are the hand-written file's six, statement for statement: the text
/// below the declaration differs only where a constructor's name does, which the declaration gives.
#[test]
fn the_generated_unary_lemmas_state_what_the_hand_written_ones_state() {
    let generated =
        kernel::data::statements(&unary_declaration(), &std::collections::BTreeSet::new())
            .expect("the unary shape states its lemmas");
    assert_eq!(
        generated.len(),
        6,
        "the six families are memberships, injectivity, disjointness, rank, cases and the principle"
    );
    let hand = hand_unary();
    for (name, hand_name) in [
        ("List_empty_mem", "List_nil_mem"),
        ("List_inj", "List_inj"),
        ("List_disjoint", "List_disjoint"),
        ("List_rank_c", "List_rank_c"),
        ("List_cases", "List_cases"),
        ("List_induction", "List_induction"),
    ] {
        let ours = generated
            .iter()
            .find(|generated| generated.name == name)
            .unwrap_or_else(|| panic!("the expansion states {name}"));
        let stated = statement(&ast::Decl::Lemma(ours.clone()));
        let line = format!("lemma {hand_name}");
        let theirs = hand
            .iter()
            .find(|declaration| statement(declaration).starts_with(&line))
            .unwrap_or_else(|| panic!("the hand-written file states {hand_name}"));
        let theirs = statement(theirs)
            .replace("List_nil", "List_empty")
            .replace("List_cons", "List_cell");
        assert_eq!(
            stated.as_str(),
            theirs.as_str(),
            "{name} is not the hand-written statement"
        );
    }
}

/// The unary shape's expansion is the whole hand file and nothing else: twenty definitions, the
/// script's proofs and the six laws, so a file declaring the datatype alone holds every declaration
/// `tests/data/list.ledger` writes.
#[test]
fn the_unary_expansion_writes_the_whole_hand_written_block() {
    let block = kernel::data::expand(&unary_declaration(), &std::collections::BTreeSet::new())
        .expect("the unary shape expands with its proofs");
    assert_eq!(block.len(), 121, "the hand file's declaration count");
    let proved = block
        .iter()
        .filter(|declaration| {
            matches!(declaration, ast::Decl::Lemma(lemma) if matches!(lemma.body, ast::LemmaBody::Proof(_)))
        })
        .count();
    assert_eq!(
        proved, 98,
        "every lemma the hand file proves is proved here, and its three defs are carried"
    );
}

/// The unary acceptance file checks: one `data` declaration and nothing else, and the expansion
/// splices 121 declarations in its place — the twenty definitions, the hand file's 98 proofs, its
/// three auxiliary definitions and the six laws, each reported under its own name.
#[test]
fn the_generated_list_checks() {
    let scratch = Scratch::new("data-generated-list");
    let main = installed_file(&scratch, &generated_list(), "list");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("list.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 121 checked, 0 refused")),
        "{text}"
    );
    for line in [
        "ok   def   Kids",
        "ok   def   Chain",
        "ok   def   Chain_stop",
        "ok   def   Chain_step",
        "ok   def   Chain_rank",
        "ok   lemma Chain_stop_mem",
        "ok   lemma Chain_step_mem",
        "ok   lemma Chain_disjoint",
        "ok   lemma Chain_rank_c",
        "ok   lemma Chain_inj",
        "ok   lemma Chain_cases",
        "ok   lemma Chain_induction",
    ] {
        assert!(text.contains(line), "`{line}` is not reported: {text}");
    }
    assert!(!text.contains("FAIL"), "{text}");
}

/// A recursive field is the declared sort at the declaration's own parameters, so a field writing `Z`
/// under another name is refused: `Chain(S)` is no `Chain(A)`, and the declaration says so before the
/// expansion writes anything.
#[test]
fn a_field_that_writes_another_name_for_z_is_refused() {
    let scratch = Scratch::new("data-alias");
    let text = std::fs::read_to_string(generated_list())
        .expect("the fixture is in the tree")
        .replace(
            "data Chain(A) = stop | step(Chain(A), A)",
            "def S = Z\n\ndata Chain(A) = stop | step(Chain(S), A)",
        );
    let file = scratch.write("alias.ledger", &text);
    let main = installed_file(&scratch, &file.display().to_string(), "alias");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "FAIL data   Chain: step's field writes Chain(S) and the declared sort is Chain(A), so a \
             recursive field is the declared sort at the declaration's own parameters"
        ),
        "{text}"
    );
}

/// The unary acceptance file certifies: Lean takes the same 98 theorems under the other names, so
/// the module is the shape's and not a transcription of `tests/data/list.ledger`.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_generated_list_certifies() {
    let scratch = Scratch::new("data-generated-list-certify");
    let main = installed_file(&scratch, &generated_list(), "list");
    let out = scratch.join("lean");
    let pin = pin();
    let (code, text) = run(&[
        "certify",
        &main.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("list.lean"))
        .unwrap_or_else(|error| panic!("the fixture writes list.lean: {error}: {text}"));
    for law in [
        "theorem Chain_stop_mem",
        "theorem Chain_inj",
        "theorem Chain_disjoint",
        "theorem Chain_rank_c",
        "theorem Chain_cases",
        "theorem Chain_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
}
/// The payload-free fixture checks: 115 declarations, the two-field record's definitions, and every
/// law of the expansion's table proved at them.
#[test]
fn the_nat_encoding_checks() {
    let scratch = Scratch::new("data-nat");
    let main = installed_file(&scratch, &fixture_nat(), "nat");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("nat.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 115 checked, 0 refused")),
        "{text}"
    );
    for line in [
        "ok   def   Label",
        "ok   def   Kids",
        "ok   def   Shift",
        "ok   def   Unshift",
        "ok   def   Ok",
        "ok   def   Nat",
        "ok   def   Nat_zero",
        "ok   def   Nat_succ",
        "ok   def   Nat_rank",
        "ok   lemma Zero_read",
        "ok   lemma Domain_succ",
        "ok   lemma Kids_succ_step",
        "ok   lemma Ok_succ",
        "ok   lemma Ok_unshift",
        "ok   lemma Nat_zero_mem",
        "ok   lemma Nat_rank_c",
        "ok   lemma Nat_cases",
        "ok   lemma Nat_inj",
        "ok   lemma Nat_disjoint",
        "ok   lemma Nat_induction",
    ] {
        assert!(text.contains(line), "`{line}` is not reported: {text}");
    }
    assert!(!text.contains("FAIL"), "{text}");
    // No declaration of this file names `Ok_payload`: there is no payload to zero.
    let own: Vec<&str> = text
        .lines()
        .filter(|line| line.starts_with(&file) && line.contains("ok   "))
        .collect();
    assert_eq!(own.len(), 115, "{text}");
    assert!(
        !own.iter().any(|line| line.contains("Ok_payload")),
        "{text}"
    );
}

/// The payload-free shape's encoding is the hand-written two-field one: nineteen definitions, formula
/// for formula, with no payload slot in the record and no `Ok_payload` among the conjuncts.
#[test]
fn the_generated_nullary_encoding_is_the_hand_written_one() {
    let generated =
        kernel::data::encoding(&nullary_declaration(), &std::collections::BTreeSet::new())
            .expect("the payload-free shape expands");
    let hand = hand_nullary();
    let names = [
        "Label",
        "Domain",
        "Kids",
        "Shift",
        "Unshift",
        "Arity",
        "Arity_of",
        "Ok_root",
        "Ok_range",
        "Ok_closure",
        "Ok_unique",
        "Ok_arity",
        "Ok_finite",
        "Ok_length",
        "Ok",
        "Nat",
        "Nat_zero",
        "Nat_succ",
        "Nat_rank",
    ];
    assert_eq!(
        generated.len(),
        names.len(),
        "the encoding is {} declarations: {:?}",
        names.len(),
        generated.iter().map(ast::Decl::name).collect::<Vec<_>>()
    );
    for name in names {
        let ours = generated
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the expansion writes {name}"));
        let theirs = hand
            .iter()
            .find(|declaration| declaration.name() == Some(name))
            .unwrap_or_else(|| panic!("the hand-written file declares {name}"));
        assert_eq!(
            ours.to_string(),
            theirs.to_string(),
            "{name} is not the hand-written declaration"
        );
    }
}

/// The payload-free shape's six laws are the hand-written file's six, statement for statement: the
/// record has two fields, so `Nat_inj` concludes one equality and `Nat_cases` binds one child.
#[test]
fn the_generated_nullary_lemmas_state_what_the_hand_written_ones_state() {
    let generated =
        kernel::data::statements(&nullary_declaration(), &std::collections::BTreeSet::new())
            .expect("the payload-free shape states its lemmas");
    assert_eq!(
        generated.len(),
        6,
        "the six families are memberships, injectivity, disjointness, rank, cases and the principle"
    );
    let hand = hand_nullary();
    for name in [
        "Nat_zero_mem",
        "Nat_inj",
        "Nat_disjoint",
        "Nat_rank_c",
        "Nat_cases",
        "Nat_induction",
    ] {
        let ours = generated
            .iter()
            .find(|generated| generated.name == name)
            .unwrap_or_else(|| panic!("the expansion states {name}"));
        let stated = statement(&ast::Decl::Lemma(ours.clone()));
        let line = format!("lemma {name}");
        let theirs = hand
            .iter()
            .find(|declaration| statement(declaration).starts_with(&line))
            .unwrap_or_else(|| panic!("the hand-written file states {name}"));
        assert_eq!(
            stated,
            statement(theirs),
            "{name} is not the hand-written statement"
        );
    }
}

/// The payload-free expansion is the whole hand file and nothing else: nineteen definitions, the
/// script's proofs and the six laws.
#[test]
fn the_nullary_expansion_writes_the_whole_hand_written_block() {
    let block = kernel::data::expand(&nullary_declaration(), &std::collections::BTreeSet::new())
        .expect("the payload-free shape expands with its proofs");
    assert_eq!(block.len(), 115, "the hand file's declaration count");
    let proved = block
        .iter()
        .filter(|declaration| {
            matches!(declaration, ast::Decl::Lemma(lemma) if matches!(lemma.body, ast::LemmaBody::Proof(_)))
        })
        .count();
    assert_eq!(
        proved, 93,
        "every lemma the hand file proves is proved here, and its three defs are carried"
    );
}

/// The payload-free acceptance file checks: one `data` declaration of no parameters and nothing
/// else, and the expansion splices 115 declarations in its place under names nothing in the
/// generator spells.
#[test]
fn the_generated_nat_checks() {
    let scratch = Scratch::new("data-generated-nat");
    let main = installed_file(&scratch, &generated_nat(), "nat");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("nat.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 115 checked, 0 refused")),
        "{text}"
    );
    for line in [
        "ok   def   Count",
        "ok   def   Count_stop",
        "ok   def   Count_step",
        "ok   def   Count_rank",
        "ok   lemma Count_stop_mem",
        "ok   lemma Count_inj",
        "ok   lemma Count_disjoint",
        "ok   lemma Count_rank_c",
        "ok   lemma Count_cases",
        "ok   lemma Count_induction",
    ] {
        assert!(text.contains(line), "`{line}` is not reported: {text}");
    }
    assert!(!text.contains("FAIL"), "{text}");
}

/// The payload-free acceptance file certifies: Lean takes the same 95 theorems under the other
/// names, so the module is the shape's and not a transcription of `tests/data/nat.ledger`.
#[test]
#[ignore = "runs Lean: the release gate runs it with `--run-ignored` and `LEDGER_LEAN`"]
fn the_generated_nat_certifies() {
    let scratch = Scratch::new("data-generated-nat-certify");
    let main = installed_file(&scratch, &generated_nat(), "nat");
    let out = scratch.join("lean");
    let pin = pin();
    let (code, text) = run(&[
        "certify",
        &main.display().to_string(),
        "--emit-lean",
        &out.display().to_string(),
        "--lean-root",
        &pin,
    ]);
    assert_eq!(code, 0, "{text}");
    let module = std::fs::read_to_string(out.join("nat.lean"))
        .unwrap_or_else(|error| panic!("the fixture writes nat.lean: {error}: {text}"));
    for law in [
        "theorem Count_stop_mem",
        "theorem Count_inj",
        "theorem Count_disjoint",
        "theorem Count_rank_c",
        "theorem Count_cases",
        "theorem Count_induction",
    ] {
        assert!(module.contains(law), "`{law}` is not emitted: {module}");
    }
}

/// A declaration's text up to its proof, so two proofs are compared by what they prove.
fn statement(declaration: &ast::Decl) -> String {
    declaration
        .to_string()
        .split("\n  proof:")
        .next()
        .expect("a declaration precedes its proof")
        .to_owned()
}

/// The acceptance file checks: one `data` declaration and nothing else, and the expansion splices
/// 254 declarations in its place — the thirteen definitions, the hand file's 228 proofs and the six
/// laws, each reported under its own name.
#[test]
fn the_generated_tree_checks() {
    let scratch = Scratch::new("data-generated");
    let main = installed_file(&scratch, &generated(), "tree");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("tree.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 257 checked, 0 refused")),
        "{text}"
    );
    for line in [
        "ok   def   Label",
        "ok   def   Tree",
        "ok   def   Tree_leaf",
        "ok   def   Tree_node",
        "ok   def   Tree_rank",
        "ok   lemma Tree_leaf_mem",
        "ok   lemma Leaf_ok",
        "ok   lemma Tree_rank_c",
        "ok   lemma Tree_inj",
        "ok   lemma Tree_cases",
        "ok   lemma Tree_induction",
    ] {
        assert!(text.contains(line), "`{line}` is not reported: {text}");
    }
    assert!(!text.contains("FAIL"), "{text}");
}

/// The second datatype of the shape checks too, at the same 254 declarations and with the generator
/// unchanged: only `tip` and `fork` differ from `leaf` and `node`, so the expansion reads the shape
/// and not the hand file's names. The laws' own names follow the declaration's, as `Tree`'s do.
#[test]
fn the_generated_bin_checks() {
    let scratch = Scratch::new("data-generated-bin");
    let main = installed_file(&scratch, &generated_bin(), "bin");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    let file = main
        .parent()
        .expect("the root has a directory")
        .join("bin.ledger")
        .display()
        .to_string();
    assert!(
        text.contains(&format!("{file}: 257 checked, 0 refused")),
        "{text}"
    );
    for line in [
        "ok   def   Bin",
        "ok   def   Bin_tip",
        "ok   def   Bin_fork",
        "ok   def   Bin_rank",
        "ok   lemma Bin_tip_mem",
        "ok   lemma Bin_inj",
        "ok   lemma Bin_disjoint",
        "ok   lemma Bin_rank_c",
        "ok   lemma Bin_cases",
        "ok   lemma Bin_induction",
    ] {
        assert!(text.contains(line), "`{line}` is not reported: {text}");
    }
    assert!(!text.contains("FAIL"), "{text}");
}

/// A generated name is introduced where its `data` declaration stands, so a line above the
/// declaration that names one is refused, naming the name and the declaration. A use below the
/// declaration is the ordinary forward use: the block is spliced before the order reads it.
#[test]
fn a_use_of_a_generated_name_above_the_declaration_is_refused() {
    let scratch = Scratch::new("data-forward");
    let file = scratch.join("tree.ledger");
    let text = std::fs::read_to_string(generated()).expect("the acceptance file is in the tree");
    std::fs::write(
        &file,
        text.replace(
            "data Tree(A) = leaf | node(Tree(A), A, Tree(A))",
            "def Uses = Tree_leaf\n\ndata Tree(A) = leaf | node(Tree(A), A, Tree(A))",
        ),
    )
    .expect("the file is written");
    let main = installed_file(&scratch, &file.display().to_string(), "tree");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    assert!(
        text.contains(
            "FAIL def   Uses: Tree_leaf comes before its declaration: `data Tree(A) = leaf | \
             node(Tree(A), A, Tree(A))` introduces it below this line"
        ),
        "{text}"
    );
    assert!(text.contains("257 checked, 1 refused"), "{text}");
}

/// The same line below the declaration is a forward use of a declaration already written, and the
/// expansion's block sits where the declaration stood, so it checks.
#[test]
fn a_use_of_a_generated_name_below_the_declaration_checks() {
    let scratch = Scratch::new("data-forward-below");
    let file = scratch.join("tree.ledger");
    let text = std::fs::read_to_string(generated()).expect("the acceptance file is in the tree");
    std::fs::write(&file, format!("{text}\ndef Uses = Tree_leaf\n")).expect("the file is written");
    let main = installed_file(&scratch, &file.display().to_string(), "tree");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("258 checked, 0 refused"), "{text}");
    assert!(text.contains("ok   def   Uses"), "{text}");
}

/// A declared sort's three rules, cited from the `data` file that declares it: a constructor of one
/// field is injective, two constructors are disjoint, and the sort's principle is instantiated at a
/// statement, with its hole named and with no hole written, at a base and a step the file proves.
#[test]
fn the_rules_a_declared_sort_is_decided_by_check() {
    let scratch = Scratch::new("data-rules");
    let file = tree("data/derived_principle.ledger");
    let main = installed_file(&scratch, &file, "derived");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 0, "{text}");
    for lemma in [
        "Count_step_inj",
        "Count_stop_step_apart",
        "Count_apart",
        "Count_every_step",
        "Count_rooted",
    ] {
        assert!(text.contains(&format!("ok   lemma {lemma}")), "{text}");
    }
    assert!(
        text.contains("derived.ledger: 120 checked, 0 refused"),
        "{text}"
    );
}

/// The principle cited at one given for a sort of two, and at a term: each refusal names the
/// argument it read, so neither passes for the other's reason.
#[test]
fn the_principle_refuses_a_wrong_count_and_a_term() {
    let scratch = Scratch::new("data-rules-refused");
    let file = tree("data/derived_principle_refused.ledger");
    let main = installed_file(&scratch, &file, "derived");
    let (code, text) = run(&["check", &main.display().to_string()]);
    assert_eq!(code, 1, "{text}");
    for reason in [
        "Count declares 2 constructor(s), so its principle reads one given each, and this line \
         cites 1",
        "data_induction takes a statement for P",
    ] {
        assert!(text.contains(reason), "{reason}: {text}");
    }
}

/// The three rules are rules: the list the parser reads and `ledger rules` prints carries them, so a
/// step spells them the way it spells every other rule.
#[test]
fn the_rules_a_declared_sort_is_decided_by_are_listed() {
    let (code, text) = run(&["rules"]);
    assert_eq!(code, 0, "{text}");
    for rule in ["data_inj", "data_disjoint", "data_induction"] {
        assert!(text.contains(&format!("{rule} ")), "{text}");
    }
    assert_eq!(text.lines().count(), 68, "{text}");
}
