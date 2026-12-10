//! `Tree(Z)` as a code set: `docs/plan/datatype.md` §1's encoding with a relational label and a
//! level field, corrected by both of that section's measurements. `check` runs the fixture installed
//! in a crate root, so its `use` lines resolve, and `certify` runs the same tree under the pin.

mod harness;

use std::path::{Path, PathBuf};

use harness::{Scratch, copy_tree, library, run, tree};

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

/// A path of the repository, for the pin.
fn at(path: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
        .display()
        .to_string()
}

/// A file installed as `std/<module>.ledger` in a copy of the library, so its `use` lines resolve.
fn installed_file(scratch: &Scratch, file: &str, module: &str) -> PathBuf {
    let root = scratch.join("std");
    let source = Path::new(&library("main.ledger"))
        .parent()
        .expect("the library has a directory")
        .to_path_buf();
    copy_tree(&source, &root);
    std::fs::copy(file, root.join(format!("{module}.ledger"))).expect("the file is installed");
    let main = root.join("main.ledger");
    let mut text = std::fs::read_to_string(&main).expect("the root is read");
    text.push_str(&format!("\nmod {module};\n"));
    std::fs::write(&main, text).expect("the root is written");
    main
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
        text.contains(&format!("{file}: 276 checked, 0 refused")),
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
    // `Rank_append` is the address-block instance: `Card_append_at` read at the `Int` element sort.
    assert!(text.contains("ok   lemma Rank_append"), "{text}");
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
    assert!(text.contains("ok   lemma Block_apart"), "{text}");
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
    assert!(text.contains("ok   lemma Pow_two_between"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_finite"), "{text}");
    assert!(text.contains("ok   lemma Node_in_power"), "{text}");
    assert!(text.contains("ok   lemma Kid_shift_in"), "{text}");
    assert!(text.contains("ok   lemma Kid_shift_out"), "{text}");
    assert!(text.contains("ok   lemma Kids_root"), "{text}");
    assert!(text.contains("ok   lemma Kids_left_card"), "{text}");
    assert!(text.contains("ok   lemma Kids_right_card"), "{text}");
    assert!(text.contains("ok   lemma One_card"), "{text}");
    assert!(text.contains("ok   lemma Arity_at"), "{text}");
    assert!(text.contains("ok   lemma Node_ok_arity"), "{text}");
    assert!(text.contains("ok   lemma Ok_payload_at"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_range"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_payload"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_unique"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_length"), "{text}");
    assert!(text.contains("ok   lemma Tree_rank_unique"), "{text}");
    assert!(text.contains("ok   lemma Two_cancel"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_unique"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_of_double"), "{text}");
    assert!(text.contains("ok   lemma Unshift_source_level"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_levels"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kid_in"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kid_out"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kids"), "{text}");
    assert!(text.contains("ok   lemma Unshift_kids_card"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_arity"), "{text}");
    assert!(text.contains("ok   lemma Pow_two_half_at"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_closure"), "{text}");
    assert!(text.contains("ok   lemma Ok_unshift_root"), "{text}");
    assert!(text.contains("ok   lemma Root_tag_one"), "{text}");
    assert!(text.contains("ok   lemma Card_zero_empty"), "{text}");
    assert!(text.contains("ok   lemma Zero_kids"), "{text}");
    assert!(text.contains("ok   lemma Root_only"), "{text}");
    assert!(text.contains("ok   lemma Leaf_law"), "{text}");
    assert!(text.contains("ok   lemma Block_case"), "{text}");
    assert!(text.contains("ok   lemma Node_law"), "{text}");
    assert!(text.contains("ok   lemma Node_branch"), "{text}");
    assert!(text.contains("ok   lemma Tree_cases"), "{text}");
    assert!(text.contains("ok   lemma Kids_rank"), "{text}");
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
        "theorem Rank_append",
        "theorem Domain_node",
        "theorem Tree_rank_c",
        "theorem Tree_rank_unique",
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
    let source = "data Tree(A) = leaf | node(Tree(A), A, Tree(A))\n";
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

/// The expansion is the whole hand file and nothing else: thirteen definitions, the script's proofs
/// and the six laws, so a file declaring the datatype alone holds every law the hand file proves.
#[test]
fn the_expansion_writes_the_whole_hand_written_block() {
    let block = kernel::data::expand(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape expands with its proofs");
    assert_eq!(block.len(), 276, "the hand file's declaration count");
    let proofs = block
        .iter()
        .filter(|declaration| {
            matches!(declaration, ast::Decl::Lemma(lemma) if matches!(lemma.body, ast::LemmaBody::Proof(_)))
        })
        .count();
    assert_eq!(
        proofs, 252,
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

/// The statement the generator emits for one of the six laws, with its proof left out.
fn stated(name: &str) -> ast::Lemma {
    let stated = kernel::data::statements(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape states its lemmas");
    stated
        .into_iter()
        .find(|lemma| lemma.name == name)
        .unwrap_or_else(|| panic!("the generator states {name}"))
}

/// The script is the hand file's proofs, so a declaration it carries states what the hand file's
/// declaration states: the two texts differ in no name, and in no step.
#[test]
fn the_proof_script_states_what_the_hand_written_file_states() {
    let block = kernel::data::expand(&declaration(), &std::collections::BTreeSet::new())
        .expect("the tree shape expands");
    let hand = hand();
    for declaration in &block {
        let Some(name) = declaration.name() else {
            continue;
        };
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
/// 276 declarations in its place — the thirteen definitions, the hand file's 257 proofs and the six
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
        text.contains(&format!("{file}: 276 checked, 0 refused")),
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

/// The second datatype of the shape checks too, at the same 276 declarations and with the generator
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
        text.contains(&format!("{file}: 276 checked, 0 refused")),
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

/// A use site is ordered around the block it names whether it is written below the declaration or
/// above it: the splice is what the order reads, so a forward use is the ordinary forward use.
#[test]
fn a_use_of_a_generated_name_may_come_before_the_declaration() {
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
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("277 checked, 0 refused"), "{text}");
    assert!(text.contains("ok   def   Uses"), "{text}");
}
