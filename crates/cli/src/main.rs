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
        #[arg(long)]
        audit: bool,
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
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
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
