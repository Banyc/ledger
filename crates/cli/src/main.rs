use std::path::Path;
use std::process::ExitCode;

use ast::Decl;
use clap::{Parser, Subcommand};
use kernel::primitives::{self, Primitive};

mod check;
mod output;
mod position;
mod renumber;
mod report;
mod structure;
mod verify;

#[derive(Parser)]
#[command(
    name = "ledger",
    about = "Check a proof script written in the ledger language"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    #[command(
        long_about = "Check a file, or every module the tree of a `main.ledger` declares.\n\n\
                      `main.ledger` is a crate root: every module its `mod` lines reach is checked,\n\
                      and a file's `use` lines bind the names it may cite from the files they\n\
                      name. Any other file is checked alone, and its `use` lines are not resolved."
    )]
    Check {
        files: Vec<std::path::PathBuf>,
        #[arg(long)]
        quiet: bool,
        #[arg(
            long,
            value_enum,
            require_equals = true,
            num_args = 0..=1,
            default_missing_value = "summary",
            help = "Print what each lemma stands on, with its imports grouped by system; \
                    `--audit=full` names every import",
            long_help = "Print, per lemma, the primitives it stands on, its `given` premises, and \
                         its imports grouped by the system their `source:` names. Few imports are \
                         named; more are counted per system, and `--audit=full` names every one."
        )]
        audit: Option<output::Audit>,
    },
    #[command(
        long_about = "Number every lemma's steps from one and rewrite the numbers its\n\
                      justifications name, in place: a step's statement and every comment, blank\n\
                      line and spacing stay as they are. A reference to a number no step and\n\
                      no premise carries names the step before it, so closing a gap by citing\n\
                      the gap closes to the step above. A file the parser refuses is refused and\n\
                      not rewritten."
    )]
    Renumber {
        files: Vec<std::path::PathBuf>,
    },
    Show {
        file: std::path::PathBuf,
    },
    Rules,
    Primitives {
        files: Vec<std::path::PathBuf>,
        #[arg(
            long,
            help = "Print the pins and the unbacked, backed and attributed names, instead of the \
                    registry: a name a `from:` backs is a definition, and an import is attributed"
        )]
        certify: bool,
    },
    Structure {
        root: std::path::PathBuf,
    },
    #[command(
        long_about = "Write a ledger tree from a Lean tree: one file per `.lean` file, under\n\
                      `<out>/lean`, and one `predicate` plus one `_attributed` import per\n\
                      `theorem`, `lemma` or `axiom`, citing `lean:<module>.<declaration>`.\n\n\
                      A module file holds no proof: a statement stands in for the Lean one and the\n\
                      import attributes it. `<lean>` is the Lean source root, so a path below it\n\
                      is the module path: `<lean>/New/Main.lean` is module `New.Main`.\n\n\
                      `<out>/main.ledger` declares `mod lean;` and every directory below it\n\
                      declares its own children, so one root reaches the whole tree; after\n\
                      writing, `ledger structure <out>/main.ledger` must be clean, and a tree it\n\
                      refuses fails the run. `<out>` may be any directory: a predicate, a symbol,\n\
                      a carrier and an import are trusted by their kind, not by where they\n\
                      stand.\n\
                      Every file is parsed and checked before any is written, so a file the\n\
                      parser or the kernel refuses writes no tree; a tree the structure check\n\
                      refuses is the one on disk, and its lines name the files. The emitted tree is\n\
                      not committed, and `tests/machinery/generated` is one sample of the shape."
    )]
    Gen {
        #[arg(long, help = "the Lean source root whose paths are module paths")]
        lean: std::path::PathBuf,
        #[arg(long, help = "the directory `<out>/lean` is written under")]
        out: std::path::PathBuf,
    },
    /// Print what the tree under a crate root proves here and what it attributes, per file, per
    /// module, and in total
    Report {
        root: std::path::PathBuf,
    },
    #[command(
        long_about = "Elaborate a ledger tree, write the Lean source, and have Lean check it.\n\n\
                      One file per module, at the module's path under `--emit-lean`: module\
                      `A.B` is `A/B.lean`, and the emitted file imports the prelude that\
                      imports Mathlib and the pin's Lean base. The surface's\
                      left-associative `||`, `&&`, `|`, `&`, `+` and `-` are grouped explicitly\
                      into Lean's right-associative forms, every coercion is written, and a\
                      value parameter becomes a theorem binder.\n\n\
                      Every numbered step is a named hypothesis, so a Lean message names the\
                      `.ledger` file, line and step. `--emit-lean` alone writes the tree and calls\
                      no Lean; `certify` without it runs Lean against the pin, `--lean-root`\
                      names the package a `from:` resolves against, and a missing or mismatched pin\
                      exits 2 with the pin it wanted. `--core`, which prints the elaborated terms,\
                      is refused rather than printed as Lean text."
    )]
    Certify {
        files: Vec<std::path::PathBuf>,
        #[arg(long, help = "the directory the Lean tree is written under")]
        emit_lean: Option<std::path::PathBuf>,
        #[arg(long, help = "the Lake package a `from:` resolves against")]
        lean_root: Option<std::path::PathBuf>,
        #[arg(long, help = "print what each lemma stands on")]
        audit: bool,
        #[arg(long, help = "print the elaborated terms; version two")]
        core: bool,
    },
    /// Resolve every citation under a crate root against the Lean sources it names
    Verify {
        root: std::path::PathBuf,
        #[arg(
            long,
            help = "the Lean source root whose module paths the citations name"
        )]
        lean: std::path::PathBuf,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Command::Gen { lean, out } => match generate::emit(&lean, &out) {
            Ok(report) => {
                for skip in &report.skipped {
                    println!(
                        "skipped {}: {} ({})",
                        skip.module,
                        skip.declaration,
                        skip.reason.detail()
                    );
                }
                match structure::run(&out) {
                    Ok(_) => {
                        println!("{}", report.summary());
                        ExitCode::SUCCESS
                    }
                    Err(structure::Failure::Refused(errors)) => {
                        for error in errors {
                            eprintln!("{error}");
                        }
                        ExitCode::from(1)
                    }
                    Err(structure::Failure::Unreadable(message)) => fail(&message),
                }
            }
            Err(failure @ generate::Failure::Refused(_)) => {
                eprintln!("{}", failure.message());
                ExitCode::from(1)
            }
            Err(failure) => fail(failure.message()),
        },
        Command::Structure { root } => match structure::run(&root) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(structure::Failure::Refused(errors)) => {
                for error in errors {
                    eprintln!("{error}");
                }
                ExitCode::from(1)
            }
            Err(structure::Failure::Unreadable(message)) => fail(&message),
        },
        Command::Report { root } => match report::run(&root) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(structure::Failure::Refused(errors)) => {
                for error in errors {
                    eprintln!("{error}");
                }
                ExitCode::from(1)
            }
            Err(structure::Failure::Unreadable(message)) => fail(&message),
        },
        Command::Verify { root, lean } => match verify::run(&root, &lean) {
            Ok(report) => {
                for line in &report.lines {
                    println!("{line}");
                }
                println!("{}", report.summary());
                if report.unresolved == 0 {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Err(structure::Failure::Refused(errors)) => {
                for error in errors {
                    eprintln!("{error}");
                }
                ExitCode::from(1)
            }
            Err(structure::Failure::Unreadable(message)) => fail(&message),
        },
        Command::Rules => {
            let width = ast::Rule::ALL
                .iter()
                .map(|rule| rule.spelling().len())
                .max()
                .unwrap_or(0);
            for rule in ast::Rule::ALL {
                println!("{:<width$} blocks: {}", rule.spelling(), rule.blocks());
            }
            ExitCode::SUCCESS
        }
        Command::Primitives { files, certify } => {
            if certify {
                return certified(&files);
            }
            for primitive in Primitive::ALL {
                let reads: Vec<String> =
                    primitive.sorts().iter().map(ToString::to_string).collect();
                line(&primitive.id().to_string(), primitive.kind(), &reads);
            }
            for file in &files {
                let declarations = match read(file) {
                    Ok(declarations) => declarations,
                    Err(message) => return fail(&message),
                };
                for declared in primitives::declared(&declarations) {
                    let reads: Vec<String> =
                        declared.sorts.iter().map(ToString::to_string).collect();
                    line(&declared.id, declared.kind, &reads);
                }
            }
            ExitCode::SUCCESS
        }
        Command::Certify {
            files,
            emit_lean,
            lean_root,
            audit,
            core,
        } => {
            let request = certify::Request {
                roots: &files,
                out: emit_lean.as_deref(),
                lean_root: lean_root.as_deref(),
                audit,
                core,
                run: audit || emit_lean.is_none() || lean_root.is_some(),
            };
            match certify::run(&request) {
                Ok(report) => {
                    if emit_lean.is_some() {
                        for module in &report.modules {
                            println!("{}", module.display());
                        }
                    }
                    if audit {
                        for file in &files {
                            match check::certified(file, output::Audit::Summary) {
                                Ok(()) => {}
                                Err(structure::Failure::Refused(errors)) => {
                                    for error in &errors {
                                        eprintln!("{error}");
                                    }
                                    return ExitCode::from(1);
                                }
                                Err(structure::Failure::Unreadable(message)) => {
                                    return fail(&message);
                                }
                            }
                        }
                    }
                    ExitCode::SUCCESS
                }
                Err(certify::Failure::Refused(refusals)) => {
                    for refusal in &refusals {
                        eprintln!("{refusal}");
                    }
                    ExitCode::from(1)
                }
                Err(failure) => fail(&failure.message()),
            }
        }
        Command::Renumber { files } => {
            let mut failed = false;
            for file in &files {
                match renumber::run(file) {
                    Ok(lemmas) => println!("{}: {lemmas} lemma(s) numbered", file.display()),
                    Err(message) => {
                        eprintln!("{message}");
                        failed = true;
                    }
                }
            }
            if failed {
                ExitCode::from(2)
            } else {
                ExitCode::SUCCESS
            }
        }
        Command::Show { file } => match read(&file).map(|declarations| render(&declarations)) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(message) => fail(&message),
        },
        Command::Check {
            files,
            quiet,
            audit,
        } => {
            let mut refused = false;
            for file in &files {
                match read(file) {
                    Ok(declarations) => {
                        if check::root(file) {
                            match check::tree(file, quiet, audit) {
                                Ok(tree_refused) => refused |= tree_refused,
                                Err(structure::Failure::Refused(errors)) => {
                                    for error in errors {
                                        eprintln!("{error}");
                                    }
                                    refused = true;
                                }
                                Err(structure::Failure::Unreadable(message)) => {
                                    return fail(&message);
                                }
                            }
                        } else {
                            let checked = kernel::replayed(&declarations, file, &[]);
                            refused |= output::print(
                                &file.display().to_string(),
                                &checked.reports,
                                &checked.declarations,
                                quiet,
                                audit,
                                output::Backend::Check,
                            );
                        }
                    }
                    Err(message) => {
                        eprintln!("{message}");
                        return ExitCode::from(2);
                    }
                }
            }
            if refused {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
    }
}

/// `primitives --certify`: the pins a run trusts, then each file's names and the count of each kind,
/// so a tree of unbacked names and attributed statements cannot read as proved theorems.
fn certified(files: &[std::path::PathBuf]) -> ExitCode {
    let pin = match certify::lean::pin() {
        Ok(pin) => pin,
        Err(failure) => return fail(&failure.message()),
    };
    println!("lean: {}", pin.toolchain);
    println!("mathlib: {}", pin.mathlib);
    println!("translation: {}", certify::TRANSLATION_VERSION);
    for file in files {
        let declarations = match read(file) {
            Ok(declarations) => declarations,
            Err(message) => return fail(&message),
        };
        output::trust(
            &file.display().to_string(),
            &primitives::declared(&declarations),
        );
    }
    ExitCode::SUCCESS
}

/// One line of the trusted base, in the shape both halves of it print: the enum, then what a file
/// adds. An import reads no sort, since it is a statement rather than a function.
fn line(id: &str, kind: impl std::fmt::Display, reads: &[String]) {
    let reads = if reads.is_empty() {
        "nothing".to_owned()
    } else {
        reads.join(", ")
    };
    println!("{id:<16} kind: {kind:<8} reads: {reads}");
}

fn read(path: &Path) -> Result<Vec<Decl>, String> {
    let text = crate::read_text(path)?;
    crate::parse_text(path, &text)
}

pub(crate) fn read_text(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

pub(crate) fn parse_text(path: &Path, text: &str) -> Result<Vec<Decl>, String> {
    parse::parse_file(text).map_err(|error| {
        let line = position::line(text, error.offset);
        let column = position::column(text, error.offset);
        format!("{}:{line}:{column}: {}", path.display(), error.message)
    })
}

fn render(declarations: &[Decl]) -> String {
    ast::render(declarations)
}

fn fail(message: &str) -> ExitCode {
    eprintln!("{message}");
    ExitCode::from(2)
}
