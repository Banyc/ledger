//! The Lean runner: it reads the pin files, calls Lean on the emitted tree, and maps Lean's position
//! back to the `.ledger` file, line and step that wrote it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use kernel::{Refusal, Site};

use crate::emit::{self, Marker};
use crate::{Failure, Report};

/// The directory `LEDGER_LEAN` names, when it names one: the pin the release gate points at.
fn environment_pin() -> Option<PathBuf> {
    match std::env::var_os("LEDGER_LEAN") {
        Some(root) if !root.is_empty() => Some(PathBuf::from(root)),
        _ => None,
    }
}

/// The pin files: `LEDGER_LEAN` names the directory when it is set, so the release gate can point
/// at a provisioned tree, and `crates/certify/lean` is the default pin.
pub fn pin_directory() -> PathBuf {
    environment_pin().unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"))
}

/// The Mathlib package inside the pin: the Lake package a `from: lean:Mathlib...` clause resolves
/// against, because the pin's own build holds `Test` alone.
pub fn mathlib_package() -> PathBuf {
    pin_directory().join(".lake/packages/mathlib")
}

/// Where Lake writes a package's artefacts, under the package's root: the directory the runner
/// prepends to `LEAN_PATH` and the one a `from:` resolves an `.olean` in, so a clause resolves an
/// artefact in the tree an import reads it from.
pub(crate) const ARTEFACTS: &str = ".lake/build/lib/lean";

struct Pins {
    directory: PathBuf,
    toolchain: String,
    mathlib: String,
    wanted: String,
}

/// The pins a run trusts: the Lean revision and the Mathlib commit, as `primitives --certify`
/// prints them beside the translation's version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    pub toolchain: String,
    pub mathlib: String,
}

/// Read the three pin files, so the counts a reader sees name the Lean and Mathlib they belong to.
pub fn pin() -> Result<Pin, Failure> {
    let pins = read_pins()?;
    Ok(Pin {
        toolchain: pins.toolchain,
        mathlib: pins.mathlib,
    })
}

/// Run Lean over the emitted tree, in the directory `LEDGER_LEAN` names or the default pin.
pub fn check(report: &Report, lean_root: Option<&Path>) -> Result<(), Failure> {
    let pins = read_pins()?;
    let environment = environment_pin().unwrap_or_else(|| pins.directory.clone());
    if !environment.is_dir() {
        return Err(Failure::Unreadable(format!(
            "{}: the Lean environment is not a directory, and {} pins {}",
            environment.display(),
            pins.directory.display(),
            pins.toolchain
        )));
    }
    check_toolchain(&environment, &pins)?;

    let root = canonical(&report.root);
    let modules: Vec<PathBuf> = report
        .modules
        .iter()
        .map(|module| canonical(module))
        .collect();
    let markers = markers(&modules)?;

    let lean = lean_binary(&environment);
    let base = environment_lean_path(&environment);
    let oleans = Oleans::new(&root);
    let mut search: Vec<PathBuf> = vec![oleans.0.clone(), root.clone()];
    if let Some(tree) = lean_root {
        search.push(tree.join(ARTEFACTS));
    }
    if !base.is_empty() {
        search.extend(std::env::split_paths(&base));
    }
    let lean_path = std::env::join_paths(search)
        .map_err(|error| Failure::Unreadable(format!("LEAN_PATH: {error}")))?;

    let names = names(&root, &modules);
    let imports = imports(&modules);
    for index in order(&names, &imports) {
        let module = &modules[index];
        let relative = module
            .strip_prefix(&root)
            .unwrap_or(module)
            .with_extension("olean");
        let target = oleans.0.join(relative);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|error| Failure::Unreadable(format!("{}: {error}", parent.display())))?;
        }
        let output = Command::new(&lean)
            .current_dir(&environment)
            .env("LEAN_PATH", &lean_path)
            .arg("-R")
            .arg(&root)
            .arg("-o")
            .arg(&target)
            .arg(module)
            .output()
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", lean.display())))?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let errors = messages(&stdout, &stderr);
        if !errors.is_empty() {
            return Err(Failure::Refused(
                errors
                    .into_iter()
                    .map(|error| site(&error, &markers))
                    .collect(),
            ));
        }
        if !output.status.success() {
            let text = format!("{stdout}{stderr}");
            return Err(Failure::Refused(vec![Refusal {
                site: Site {
                    unit: "Lean".to_owned(),
                    path: Vec::new(),
                },
                reason: if text.trim().is_empty() {
                    format!("Lean exited with {}", output.status)
                } else {
                    text.trim().to_owned()
                },
            }]));
        }
    }
    Ok(())
}

/// The directory a run writes its `.olean`s into, removed when the run ends, however it ends.
struct Oleans(PathBuf);

impl Oleans {
    fn new(root: &Path) -> Oleans {
        let path = std::env::temp_dir().join(format!(
            "ledger-certify-olean-{}-{}",
            std::process::id(),
            root.file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("tree")
        ));
        let _ = std::fs::remove_dir_all(&path);
        Oleans(path)
    }
}

impl Drop for Oleans {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Each emitted file's Lean module name, and where it sits in the report.
fn names(root: &Path, modules: &[PathBuf]) -> BTreeMap<String, usize> {
    modules
        .iter()
        .enumerate()
        .filter_map(|(index, module)| {
            let relative = module.strip_prefix(root).ok()?;
            let name = relative
                .with_extension("")
                .to_string_lossy()
                .replace(std::path::MAIN_SEPARATOR, ".");
            Some((name, index))
        })
        .collect()
}

/// The emitted modules each emitted module imports, by report index.
fn imports(modules: &[PathBuf]) -> Vec<Vec<String>> {
    modules
        .iter()
        .map(|module| {
            std::fs::read_to_string(module)
                .map(|text| {
                    text.lines()
                        .filter_map(|line| line.strip_prefix("import "))
                        .map(|name| name.trim().to_owned())
                        .collect()
                })
                .unwrap_or_default()
        })
        .collect()
}

/// The emitted modules in dependency order, so an imported module's olean exists before it is read.
fn order(names: &BTreeMap<String, usize>, imports: &[Vec<String>]) -> Vec<usize> {
    fn visit(
        name: &str,
        names: &BTreeMap<String, usize>,
        imports: &[Vec<String>],
        state: &mut [u8],
        out: &mut Vec<usize>,
    ) {
        let Some(&index) = names.get(name) else {
            return;
        };
        match state[index] {
            1 | 2 => return,
            _ => state[index] = 1,
        }
        for import in &imports[index] {
            if let Some(&other) = names.get(import)
                && other != index
            {
                visit(import, names, imports, state, out);
            }
        }
        state[index] = 2;
        out.push(index);
    }

    let mut state = vec![0; imports.len()];
    let mut out = Vec::new();
    for name in names.keys() {
        visit(name, names, imports, &mut state, &mut out);
    }
    out
}

fn read_pins() -> Result<Pins, Failure> {
    let directory = pin_directory();
    let toolchain_path = directory.join("lean-toolchain");
    let manifest_path = directory.join("lake-manifest.json");
    let lakefile = directory.join("lakefile.toml");
    for path in [&toolchain_path, &manifest_path, &lakefile] {
        if !path.is_file() {
            return Err(Failure::Unreadable(format!(
                "{}: the pin file is missing, and certify does not skip a missing toolchain or \
                 Mathlib",
                path.display()
            )));
        }
    }
    let toolchain = std::fs::read_to_string(&toolchain_path)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", toolchain_path.display())))?
        .trim()
        .to_owned();
    let wanted = toolchain_version(&toolchain).to_owned();
    let manifest = std::fs::read_to_string(&manifest_path)
        .map_err(|error| Failure::Unreadable(format!("{}: {error}", manifest_path.display())))?;
    let mathlib = mathlib_rev(&manifest).ok_or_else(|| {
        Failure::Unreadable(format!(
            "{}: no Mathlib revision, and {} pins one",
            manifest_path.display(),
            toolchain_path.display()
        ))
    })?;
    Ok(Pins {
        directory,
        toolchain,
        mathlib,
        wanted,
    })
}

/// The Mathlib revision the manifest pins, read from the package named `mathlib`.
fn mathlib_rev(manifest: &str) -> Option<String> {
    let at = manifest.find("mathlib4")?;
    let rest = &manifest[at..];
    let start = rest.find("\"rev\": \"")? + "\"rev\": \"".len();
    let rest = &rest[start..];
    let end = rest.find('"')?;
    Some(rest[..end].to_owned())
}

fn check_toolchain(environment: &Path, pins: &Pins) -> Result<(), Failure> {
    let pinned = pins.directory.join("lean-toolchain");
    let named = environment.join("lean-toolchain");
    let toolchain = std::fs::read_to_string(&named).map_err(|error| {
        Failure::Unreadable(format!(
            "{}: {error}, and {} pins {}",
            named.display(),
            pinned.display(),
            pins.toolchain
        ))
    })?;
    if toolchain_version(&toolchain) != pins.wanted {
        return Err(Failure::Unreadable(format!(
            "{}: {}, and {} pins {}",
            named.display(),
            toolchain.trim(),
            pinned.display(),
            pins.toolchain
        )));
    }
    if !environment.join(".lake").is_dir() {
        return Err(Failure::Unreadable(format!(
            "{}: no `.lake`, and certify builds none; {} pins Lean {} and Mathlib {}",
            environment.display(),
            pinned.display(),
            pins.toolchain,
            pins.mathlib
        )));
    }
    let output = Command::new("lake")
        .current_dir(environment)
        .args(["env", "lean", "--version"])
        .output()
        .map_err(|error| {
            Failure::Unreadable(format!(
                "lake: {error}, and {} pins {}",
                pinned.display(),
                pins.toolchain
            ))
        })?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.status.success() {
        return Err(Failure::Unreadable(format!(
            "{}: lake could not report Lean's version ({}), and {} pins {}; Mathlib {}",
            environment.display(),
            output.status,
            pinned.display(),
            pins.toolchain,
            pins.mathlib
        )));
    }
    let actual = version(&text).ok_or_else(|| {
        Failure::Unreadable(format!(
            "{}: lake reported no Lean version, and {} pins {}",
            environment.display(),
            pinned.display(),
            pins.toolchain
        ))
    })?;
    if actual != pins.wanted {
        return Err(Failure::Unreadable(format!(
            "{}: Lean {actual}, and {} pins {}",
            environment.display(),
            pinned.display(),
            pins.toolchain
        )));
    }
    Ok(())
}

/// The version a toolchain file names: `leanprover/lean4:v4.35.0` is `4.35.0`, the form
/// `lean env lean --version` prints, so the pin and the environment compare as one spelling.
fn toolchain_version(text: &str) -> &str {
    let text = text.trim();
    text.rsplit(':')
        .next()
        .unwrap_or(text)
        .trim_start_matches('v')
}

fn version(text: &str) -> Option<String> {
    let start = text.find("version ")? + "version ".len();
    let rest = &text[start..];
    let end = rest
        .find(|character: char| !(character.is_ascii_digit() || character == '.'))
        .unwrap_or(rest.len());
    Some(rest[..end].to_owned())
}

fn lean_binary(environment: &Path) -> PathBuf {
    let found = Command::new("lake")
        .current_dir(environment)
        .args(["env", "sh", "-c", "command -v lean"])
        .output();
    if let Ok(output) = found
        && output.status.success()
    {
        let path = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        if !path.is_empty() {
            return PathBuf::from(path);
        }
    }
    PathBuf::from("lean")
}

fn environment_lean_path(environment: &Path) -> String {
    let found = Command::new("lake")
        .current_dir(environment)
        .args(["env", "printenv", "LEAN_PATH"])
        .output();
    if let Ok(output) = found
        && output.status.success()
    {
        return String::from_utf8_lossy(&output.stdout).trim().to_owned();
    }
    environment.join(ARTEFACTS).to_string_lossy().into_owned()
}

fn canonical(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// One Lean message: where it points, and what it says.
struct Error {
    file: PathBuf,
    line: usize,
    message: String,
}

fn messages(stdout: &str, stderr: &str) -> Vec<Error> {
    let mut errors: Vec<Error> = Vec::new();
    for line in stdout.lines().chain(stderr.lines()) {
        if let Some(error) = parse(line) {
            let seen = errors.iter().any(|held| {
                held.file == error.file && held.line == error.line && held.message == error.message
            });
            if !seen {
                errors.push(error);
            }
        } else if let Some(last) = errors.last_mut() {
            last.message.push('\n');
            last.message.push_str(line);
        }
    }
    errors
}

fn parse(line: &str) -> Option<Error> {
    let mut parts = line.splitn(4, ':');
    let file = parts.next()?;
    let number = parts.next()?.parse::<usize>().ok()?;
    let third = parts.next()?;
    let fourth = parts.next();
    let (severity, message) = match third.parse::<usize>() {
        Ok(_column) => {
            let rest = fourth?.trim_start();
            let (severity, message) = rest.split_once(": ")?;
            (severity_named(severity)?, message)
        }
        Err(_) => {
            let text = third.trim();
            let (head, rest) = text
                .split_once(": ")
                .map_or((text, None), |(head, rest)| (head, Some(rest)));
            match severity_named(head) {
                Some(severity) => (
                    severity,
                    rest.unwrap_or_else(|| fourth.unwrap_or("").trim_start()),
                ),
                None => ("error", text),
            }
        }
    };
    if severity != "error" {
        return None;
    }
    if message.is_empty() {
        return None;
    }
    Some(Error {
        file: PathBuf::from(file),
        line: number,
        message: message.to_owned(),
    })
}

/// A severity token with Lean's diagnostic code dropped: Lean 4.35 writes `error(code):` for the
/// messages it classifies and `error:` for the rest, and both are one severity.
fn severity_named(text: &str) -> Option<&str> {
    let name = text.split_once('(').map_or(text, |(name, _)| name);
    matches!(name, "error" | "warning" | "info").then_some(name)
}

fn markers(modules: &[PathBuf]) -> Result<BTreeMap<PathBuf, Vec<Marker>>, Failure> {
    let mut found: BTreeMap<PathBuf, Vec<Marker>> = BTreeMap::new();
    for module in modules {
        let text = std::fs::read_to_string(module)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", module.display())))?;
        let lines: Vec<Marker> = text
            .lines()
            .enumerate()
            .filter_map(|(index, line)| emit::marker_at(line, index + 1))
            .collect();
        found.insert(canonical(module), lines);
    }
    Ok(found)
}

fn site(error: &Error, markers: &BTreeMap<PathBuf, Vec<Marker>>) -> Refusal {
    let file = canonical(&error.file);
    let at = markers
        .get(&file)
        .into_iter()
        .flatten()
        .filter(|marker| marker.line <= error.line)
        .max_by_key(|marker| marker.line);
    match at {
        Some(marker) => Refusal {
            site: Site {
                unit: format!("{}:{}", marker.source.display(), marker.source_line),
                path: if marker.step == 0 {
                    Vec::new()
                } else {
                    vec![marker.step]
                },
            },
            reason: error.message.clone(),
        },
        None => Refusal {
            site: Site {
                unit: format!("{}:{}", error.file.display(), error.line),
                path: Vec::new(),
            },
            reason: error.message.clone(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory the tests write an environment into, removed by the caller.
    fn environment(name: &str, toolchain: &str) -> PathBuf {
        let path =
            std::env::temp_dir().join(format!("ledger-certify-pin-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a scratch directory");
        std::fs::write(path.join("lean-toolchain"), toolchain).expect("a toolchain");
        path
    }

    #[test]
    fn a_mismatched_toolchain_is_refused_with_the_pin() {
        let pins = read_pins().expect("the pin");
        let fake = environment("mismatched", "leanprover/lean4:v4.30.0");
        let failure = check_toolchain(&fake, &pins).expect_err("the environment is not the pin");
        let message = failure.message();
        assert!(message.contains("v4.30.0"), "{message}");
        assert!(message.contains(&pins.toolchain), "{message}");
        let _ = std::fs::remove_dir_all(&fake);
    }

    #[test]
    fn an_environment_without_a_lake_is_refused_with_the_pin() {
        let pins = read_pins().expect("the pin");
        let fake = environment("unbuilt", &pins.toolchain);
        let failure = check_toolchain(&fake, &pins).expect_err("the environment is not the pin");
        let message = failure.message();
        assert!(message.contains("no `.lake`"), "{message}");
        assert!(message.contains("Mathlib"), "{message}");
        let _ = std::fs::remove_dir_all(&fake);
    }

    #[test]
    fn a_positioned_error_reads_back() {
        let error = parse("out/A.lean:12:4: error: type mismatch").expect("an error");
        assert_eq!(error.file, PathBuf::from("out/A.lean"));
        assert_eq!(error.line, 12);
        assert_eq!(error.message, "type mismatch");
    }

    #[test]
    fn a_parser_error_reads_back() {
        let error = parse("out/A.lean:3: unexpected token").expect("an error");
        assert_eq!(error.line, 3);
        assert_eq!(error.message, "unexpected token");
    }

    #[test]
    fn a_warning_is_not_an_error() {
        assert!(parse("out/A.lean:3:4: warning: unused variable").is_none());
    }

    #[test]
    fn a_classified_error_reads_back() {
        let error =
            parse("out/A.lean:25:15: error(lean.unknownIdentifier): Unknown identifier `h5`")
                .expect("an error");
        assert_eq!(error.line, 25);
        assert_eq!(error.message, "Unknown identifier `h5`");
    }

    #[test]
    fn a_classified_warning_is_not_an_error() {
        assert!(
            parse("out/A.lean:3:4: warning(linter.unusedVariables): unused variable").is_none()
        );
    }

    #[test]
    fn a_message_names_the_step_that_wrote_it() {
        let mut markers = BTreeMap::new();
        markers.insert(
            PathBuf::from("/tmp/out/A.lean"),
            vec![
                Marker {
                    line: 3,
                    source: PathBuf::from("A.ledger"),
                    source_line: 1,
                    step: 0,
                },
                Marker {
                    line: 8,
                    source: PathBuf::from("A.ledger"),
                    source_line: 4,
                    step: 2,
                },
            ],
        );
        let error = Error {
            file: PathBuf::from("/tmp/out/A.lean"),
            line: 9,
            message: "type mismatch".to_owned(),
        };
        assert_eq!(
            site(&error, &markers).to_string(),
            "A.ledger:4 step 2: type mismatch"
        );
    }
}
