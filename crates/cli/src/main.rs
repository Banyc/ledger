use std::path::Path;
use std::process::ExitCode;

use ast::Decl;
use clap::{Parser, Subcommand};
use kernel::primitives::{self, Primitive};

mod output;
mod structure;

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
    Show {
        file: std::path::PathBuf,
    },
    Rules,
    Primitives {
        files: Vec<std::path::PathBuf>,
    },
    Structure {
        root: std::path::PathBuf,
    },
    #[command(
        long_about = "Write a ledger file per Lean module: one file per `.lean` file, under\n\
                      `<out>/develop`, and one `predicate` plus one `_attributed` import per\n\
                      `theorem` or `lemma`, citing `lean:<module>.<declaration>`.\n\n\
                      The file holds no proof: a statement stands in for the Lean one and the\n\
                      import attributes it. `<lean>` is the Lean source root, so a path below it\n\
                      is the module path: `<lean>/New/Main.lean` is module `New.Main`.\n\n\
                      `<out>` must sit under a directory named `assumptions`, since a predicate\n\
                      and an import are declared there and nowhere else: `--out assumptions`\n\
                      writes `assumptions/develop/New/Main.ledger`. Every file is parsed and\n\
                      checked before any is written, so a refused tree leaves nothing on disk;\n\
                      the emitted tree is not committed, and `tests/machinery/generated` is one\n\
                      sample of the shape."
    )]
    Gen {
        #[arg(long, help = "the Lean source root whose paths are module paths")]
        lean: std::path::PathBuf,
        #[arg(long, help = "the directory `<out>/develop` is written under")]
        out: std::path::PathBuf,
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
                println!("{}", report.summary());
                ExitCode::SUCCESS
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
        Command::Rules => {
            for rule in ast::Rule::ALL {
                println!("{:<16} blocks: {}", rule.spelling(), rule.blocks());
            }
            ExitCode::SUCCESS
        }
        Command::Primitives { files } => {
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
                        let reports = kernel::check_file(&declarations, file);
                        refused |= output::print(
                            &file.display().to_string(),
                            &reports,
                            &declarations,
                            quiet,
                            audit,
                        );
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
    let text =
        std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    parse::parse_file(&text).map_err(|error| {
        let line = text[..error.offset].lines().count().max(1);
        let column = error.offset.saturating_sub(
            text[..error.offset]
                .rfind('\n')
                .map_or(0, |previous| previous + 1),
        );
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
