use std::path::Path;
use std::process::ExitCode;

use ast::Decl;
use clap::{Parser, Subcommand};

mod output;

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
    },
    Show {
        file: std::path::PathBuf,
    },
    Rules,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Command::Rules => {
            for rule in ast::Rule::ALL {
                println!("{:<16} blocks: {}", rule.spelling(), rule.blocks());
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
        Command::Check { files, quiet } => {
            let mut refused = false;
            for file in &files {
                match read(file) {
                    Ok(declarations) => {
                        let reports = kernel::check_file(&declarations);
                        refused |= output::print(&file.display().to_string(), &reports, quiet);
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
    let mut text = String::new();
    for declaration in declarations {
        text.push_str(&declaration.to_string());
        text.push('\n');
    }
    text
}

fn fail(message: &str) -> ExitCode {
    eprintln!("{message}");
    ExitCode::from(2)
}
