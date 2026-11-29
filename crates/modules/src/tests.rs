//! The tree, exercised as data: no files, no language, just paths and names.

use crate::layout::{Layout, Source};
use crate::path::{Module, Named, Start};

fn use_path(start: Start, segments: &[&str]) -> Named {
    Named {
        start,
        segments: segments.iter().map(|segment| segment.to_string()).collect(),
    }
}

fn source(path: &str, provides: &[&str], declares: &[&str], uses: Vec<Named>) -> Source {
    Source {
        path: path.to_owned(),
        provides: provides.iter().map(|name| name.to_string()).collect(),
        declares: declares.iter().map(|name| name.to_string()).collect(),
        uses,
    }
}

fn flat() -> Layout {
    Layout::build(
        "main.ledger",
        vec![
            source(
                "main.ledger",
                &["Root"],
                &["order", "ring"],
                vec![use_path(Start::Crate, &["order", "Le"])],
            ),
            source("order.ledger", &["Le", "Nonneg"], &["integer"], vec![]),
            source("order/integer.ledger", &["Divides"], &[], vec![]),
            source("ring.ledger", &["Ring"], &[], vec![]),
        ],
    )
    .expect("the tree is well formed")
}

#[test]
fn a_mod_finds_the_file_beside_it() {
    let layout = flat();
    let modules: Vec<String> = layout
        .modules()
        .map(|(module, path)| format!("{module} = {path}"))
        .collect();
    assert_eq!(
        modules,
        [
            "crate = main.ledger",
            "crate::order = order.ledger",
            "crate::ring = ring.ledger",
            "crate::order::integer = order/integer.ledger",
        ]
    );
}

#[test]
fn a_directory_module_keeps_its_children_in_its_directory() {
    let layout = Layout::build(
        "main.ledger",
        vec![
            source("main.ledger", &[], &["order"], vec![]),
            source("order/mod.ledger", &["Le"], &["integer"], vec![]),
            source("order/integer.ledger", &["Divides"], &[], vec![]),
        ],
    )
    .expect("the tree is well formed");
    assert_eq!(layout.file_of(&Module::root()), Some("main.ledger"));
    assert_eq!(
        layout.file_of(&Module::root().child("order").child("integer")),
        Some("order/integer.ledger")
    );
}

#[test]
fn a_crate_path_resolves_to_a_qualified_symbol() {
    let layout = flat();
    let resolved = layout
        .resolve(
            &Module::root(),
            &use_path(Start::Crate, &["order", "integer", "Divides"]),
        )
        .expect("the symbol is declared");
    assert_eq!(resolved.symbol, "Divides");
    assert_eq!(resolved.module.to_string(), "crate::order::integer");
}

#[test]
fn self_and_super_start_where_the_line_is() {
    let layout = flat();
    let integer = Module::root().child("order").child("integer");
    let resolved = layout
        .resolve(&integer, &use_path(Start::Up(1), &["Nonneg"]))
        .expect("the parent declares it");
    assert_eq!(resolved.module.to_string(), "crate::order");
    let resolved = layout
        .resolve(
            &Module::root().child("order"),
            &use_path(Start::This, &["Le"]),
        )
        .expect("the module declares it");
    assert_eq!(resolved.module.to_string(), "crate::order");
}

#[test]
fn a_use_may_not_walk_above_the_root() {
    let layout = flat();
    let error = layout
        .resolve(&Module::root(), &use_path(Start::Up(1), &["Le"]))
        .expect_err("there is nothing above the root");
    assert!(error.contains("above the crate root"), "{error}");
}

#[test]
fn a_use_naming_nothing_is_refused() {
    let layout = flat();
    let error = layout
        .resolve(
            &Module::root(),
            &use_path(Start::Crate, &["order", "Missing"]),
        )
        .expect_err("order declares no Missing");
    assert!(error.contains("declares no Missing"), "{error}");
}

#[test]
fn a_dangling_mod_is_reported() {
    let errors = Layout::build(
        "main.ledger",
        vec![source("main.ledger", &[], &["order"], vec![])],
    )
    .expect_err("order.ledger is missing");
    assert!(
        errors[0].message.contains("finds neither"),
        "{:?}",
        errors[0]
    );
}

#[test]
fn a_file_no_mod_reaches_is_an_orphan() {
    let errors = Layout::build(
        "main.ledger",
        vec![
            source("main.ledger", &[], &[], vec![]),
            source("stray.ledger", &["Stray"], &[], vec![]),
        ],
    )
    .expect_err("stray.ledger is not declared");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("no `mod` reaches")),
        "{errors:?}"
    );
}

#[test]
fn two_files_for_one_module_are_reported() {
    let errors = Layout::build(
        "main.ledger",
        vec![
            source("main.ledger", &[], &["order"], vec![]),
            source("order.ledger", &["Le"], &[], vec![]),
            source("order/mod.ledger", &["Le"], &[], vec![]),
        ],
    )
    .expect_err("two files hold crate::order");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("finds both")),
        "{errors:?}"
    );
}

#[test]
fn a_use_that_takes_a_name_twice_is_refused() {
    let errors = Layout::build(
        "main.ledger",
        vec![
            source(
                "main.ledger",
                &["Le"],
                &["order"],
                vec![use_path(Start::Crate, &["order", "Le"])],
            ),
            source("order.ledger", &["Le"], &[], vec![]),
        ],
    )
    .expect_err("Le is declared here and imported");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("already a name here")),
        "{errors:?}"
    );
}

#[test]
fn a_resolved_use_is_bound_in_the_file_that_carries_it() {
    let layout = flat();
    let bound: Vec<&String> = layout
        .imports("main.ledger")
        .map(|(short, _)| short)
        .collect();
    assert_eq!(bound, vec!["Le"]);
}
