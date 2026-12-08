//! The Lean runner: it reads the pin files, calls Lean on the emitted tree, and maps Lean's position
//! back to the `.ledger` file, line and step that wrote it. A module whose olean the pin's cache
//! already holds, under the key of its own source and every module it imports, is not compiled.

mod cache;

use std::collections::BTreeMap;
use std::io::Write;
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
/// against, because the pin's own build holds its own module alone.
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
    manifest: String,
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

impl Pins {
    fn pin(&self) -> Pin {
        Pin {
            toolchain: self.toolchain.clone(),
            mathlib: self.mathlib.clone(),
        }
    }
}

/// Read the three pin files, so the counts a reader sees name the Lean and Mathlib they belong to.
pub fn pin() -> Result<Pin, Failure> {
    Ok(read_pins()?.pin())
}

/// Run Lean over the emitted tree, in the directory `LEDGER_LEAN` names or the default pin.
pub fn check(report: &Report, lean_root: Option<&Path>) -> Result<(), Failure> {
    let pins = read_pins()?;
    let environment = pins.directory.as_path();
    check_toolchain(&pins)?;

    let root = canonical(&report.root);
    let modules: Vec<PathBuf> = report
        .modules
        .iter()
        .map(|module| canonical(module))
        .collect();
    let markers = markers(&modules)?;

    let lean = lean_binary(environment);
    let base = environment_lean_path(environment);
    let identity = cache::identity(&pins, added(lean_root, &base).as_deref())?;
    let cache = cache::directory(environment);
    let names = names(&root, &modules);
    let imports = imports(&modules);
    let entries = entries(&identity, &cache, &modules, &names, &imports)?;
    let oleans = Oleans::new(&cache)?;

    let mut search: Vec<PathBuf> = vec![oleans.directory.clone(), root.clone()];
    if let Some(tree) = lean_root {
        search.push(tree.join(ARTEFACTS));
    }
    if !base.is_empty() {
        search.extend(std::env::split_paths(&base));
    }
    let lean_path = std::env::join_paths(search)
        .map_err(|error| Failure::Unreadable(format!("LEAN_PATH: {error}")))?;

    let mut stats = Stats::new();
    for entry in &entries {
        if entry.reused {
            stats.reused += 1;
        } else {
            let temporary = oleans.temporary(&entry.key);
            let output = Command::new(&lean)
                .current_dir(environment)
                .env("LEAN_PATH", &lean_path)
                .arg("-R")
                .arg(&root)
                .arg("-o")
                .arg(&temporary)
                .arg(&entry.module)
                .output()
                .map_err(|error| Failure::Unreadable(format!("{}: {error}", lean.display())))?;
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            let errors = messages(&stdout, &stderr);
            if !errors.is_empty() {
                let _ = std::fs::remove_file(&temporary);
                return Err(Failure::Refused(
                    errors
                        .into_iter()
                        .map(|error| site(&error, &markers))
                        .collect(),
                ));
            }
            if !output.status.success() {
                let _ = std::fs::remove_file(&temporary);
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
            if let Some(parent) = entry.olean.parent() {
                std::fs::create_dir_all(parent).map_err(|error| {
                    Failure::Unreadable(format!("{}: {error}", parent.display()))
                })?;
            }
            std::fs::rename(&temporary, &entry.olean).map_err(|error| {
                Failure::Unreadable(format!("{}: {error}", entry.olean.display()))
            })?;
            stats.compiled += 1;
        }
        oleans.place(&entry.name, &entry.olean)?;
    }
    Ok(())
}

/// The directory a run's imports resolve in, and why it is one: Lean maps a module to the first
/// search path entry holding its root package's directory (`Lean/Util/Path.lean`,
/// `SearchPath.findWithExt`), so one entry per cached olean would let a module claim its siblings'.
struct Oleans {
    directory: PathBuf,
    lock: PathBuf,
    held: std::fs::File,
}

/// The prefix a run's directory and its lock share: `.run-<pid>-<n>` and `.run-<pid>-<n>.lock`, named
/// for the process and the run within it, and claimed by creating the lock and then holding it, so two
/// runs of one process take two directories.
const RUN: &str = ".run-";

impl Oleans {
    /// A run's directory inside the cache, so the olean a compile writes and the entry it is renamed
    /// into are on one filesystem, and a lock beside it the kernel releases when the process dies, so a
    /// run a kill ended can be told from a live one and removed.
    fn new(cache: &Path) -> Result<Oleans, Failure> {
        std::fs::create_dir_all(cache)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", cache.display())))?;
        sweep(cache);
        for run in 0.. {
            let token = format!("{}-{run}", std::process::id());
            let lock = cache.join(format!("{RUN}{token}.lock"));
            let mut held = match std::fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&lock)
            {
                Ok(held) => held,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => {
                    return Err(Failure::Unreadable(format!("{}: {error}", lock.display())));
                }
            };
            held.write_all(token.as_bytes())
                .and_then(|()| held.lock())
                .map_err(|error| Failure::Unreadable(format!("{}: {error}", lock.display())))?;
            if !owns(&lock, &token) {
                continue;
            }
            let directory = cache.join(format!("{RUN}{token}"));
            std::fs::create_dir_all(&directory).map_err(|error| {
                Failure::Unreadable(format!("{}: {error}", directory.display()))
            })?;
            return Ok(Oleans {
                directory,
                lock,
                held,
            });
        }
        unreachable!("a run of this process always finds a free directory")
    }

    /// Where a compile writes its olean before the run renames it into its entry: inside the run's own
    /// directory, so a concurrent run reads a whole olean or none of it, and so the sweep that removes a
    /// killed run removes its half-written oleans too.
    fn temporary(&self, key: &str) -> PathBuf {
        self.directory.join(format!("{key}.olean"))
    }

    /// Put one module's olean where the run's imports read it: a copy, not a hard link, because `link(2)`
    /// of a path another run renames over answers `ENOENT` (btrfs and tmpfs here), and only a rename
    /// installs an olean, so the copy reads one whole entry whenever it lands.
    fn place(&self, name: &str, olean: &Path) -> Result<(), Failure> {
        let placed = cache::olean(&self.directory, name);
        if let Some(parent) = placed.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|error| Failure::Unreadable(format!("{}: {error}", parent.display())))?;
        }
        std::fs::copy(olean, &placed)
            .map(|_| ())
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", placed.display())))
    }
}

impl Drop for Oleans {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
        // The file goes while this still holds it: unlocked first, the freed path could be another
        // run's lock by the time the removal lands, and the removal would delete that run's.
        let _ = std::fs::remove_file(&self.lock);
        let _ = self.held.unlock();
    }
}

/// Remove what a run a kill ended left: a run holds an exclusive lock on the `.lock` beside its
/// directory for its lifetime, and the kernel drops it however the process dies, so a lock this can take
/// names a run that is not there. Best effort, which is all it claims.
fn sweep(cache: &Path) {
    let Ok(entries) = std::fs::read_dir(cache) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(tag) = name
            .to_str()
            .and_then(|name| name.strip_prefix(RUN))
            .and_then(|name| name.strip_suffix(".lock"))
        else {
            continue;
        };
        let Ok(held) = std::fs::OpenOptions::new().write(true).open(entry.path()) else {
            continue;
        };
        if held.try_lock().is_err() {
            continue;
        }
        let _ = std::fs::remove_dir_all(cache.join(format!("{RUN}{tag}")));
        let _ = std::fs::remove_file(entry.path());
    }
}

/// Whether the lock this run wrote `token` into is the file `path` names: a sweep can take the lock
/// between the create and the lock and leave the name to the next run, and a run that went on would
/// then share a directory with it.
fn owns(path: &Path, token: &str) -> bool {
    std::fs::read_to_string(path).is_ok_and(|found| found == token)
}

/// The artefact directory `lean_root` supplies that the pin's own search path does not answer: a tree
/// the pin answers, and a directory that is not there, supply no module a key omits.
fn added(lean_root: Option<&Path>, base: &str) -> Option<PathBuf> {
    let tree = canonical(&lean_root?.join(ARTEFACTS));
    let searched = std::env::split_paths(base).any(|path| canonical(&path) == tree);
    (tree.is_dir() && !searched).then_some(tree)
}

/// The cache outcomes of one run, printed when it ends however it ends, because
/// `LEDGER_CACHE_STATS=1` is how a test reads `0 compiled` off a second run of one tree.
struct Stats {
    compiled: usize,
    reused: usize,
    asked: bool,
}

impl Stats {
    fn new() -> Stats {
        Stats {
            compiled: 0,
            reused: 0,
            asked: std::env::var("LEDGER_CACHE_STATS").is_ok_and(|value| value == "1"),
        }
    }
}

impl Drop for Stats {
    fn drop(&mut self) {
        if self.asked {
            eprintln!(
                "ledger cache: {} compiled, {} reused",
                self.compiled, self.reused
            );
        }
    }
}

/// One emitted module's cache entry: the key it was named by, the module it is compiled from and
/// its Lean name, the olean the key resolves to, and whether that olean is already there.
struct Entry {
    key: String,
    name: String,
    module: PathBuf,
    olean: PathBuf,
    reused: bool,
}

/// Resolve every emitted module's entry, imports first: a module's key names the keys of the modules
/// it imports, so a module is reusable only when they are too. A cycle — which Lean refuses — leaves
/// the import out of the key; an entry's directory is made when the module is compiled.
fn entries(
    identity: &str,
    cache: &Path,
    modules: &[PathBuf],
    names: &BTreeMap<String, usize>,
    imports: &[Vec<String>],
) -> Result<Vec<Entry>, Failure> {
    let mut keys: Vec<Option<String>> = vec![None; modules.len()];
    let mut reusable = vec![false; modules.len()];
    let mut found = Vec::new();
    for (name, index) in order(names, imports) {
        let module = &modules[index];
        let source = std::fs::read(module)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", module.display())))?;
        let imported: Vec<&str> = imports[index]
            .iter()
            .filter_map(|import| names.get(import).and_then(|other| keys[*other].as_deref()))
            .collect();
        let key = cache::key(identity, &name, &source, &imported);
        let olean = cache::olean(&cache.join(&key), &name);
        reusable[index] = olean.is_file()
            && imports[index]
                .iter()
                .all(|import| names.get(import).is_none_or(|other| reusable[*other]));
        keys[index] = Some(key.clone());
        found.push(Entry {
            key,
            name,
            module: module.clone(),
            olean,
            reused: reusable[index],
        });
    }
    Ok(found)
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

/// The emitted modules in dependency order, so an imported module's olean exists before it is read:
/// each Lean name with where it sits in the report.
fn order(names: &BTreeMap<String, usize>, imports: &[Vec<String>]) -> Vec<(String, usize)> {
    fn visit(
        name: &str,
        names: &BTreeMap<String, usize>,
        imports: &[Vec<String>],
        state: &mut [u8],
        out: &mut Vec<(String, usize)>,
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
        out.push((name.to_owned(), index));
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
        manifest,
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

/// The pin as a directory Lean can run in: `read_pins` has read the pin files, so this reads none
/// of them again; it checks the directory is built and that `lake` reports the Lean the pin names.
fn check_toolchain(pins: &Pins) -> Result<(), Failure> {
    let environment = pins.directory.as_path();
    if !environment.join(".lake").is_dir() {
        return Err(Failure::Unreadable(format!(
            "{}: no `.lake`, and certify builds none; the pin names Lean {} and Mathlib {}",
            environment.display(),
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
                "lake: {error}, and the pin at {} names Lean {}",
                environment.display(),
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
            "{}: lake could not report Lean's version ({}), and the pin names Lean {}; Mathlib {}",
            environment.display(),
            output.status,
            pins.toolchain,
            pins.mathlib
        )));
    }
    let actual = version(&text).ok_or_else(|| {
        Failure::Unreadable(format!(
            "{}: lake reported no Lean version, and the pin names Lean {}",
            environment.display(),
            pins.toolchain
        ))
    })?;
    if actual != pins.wanted {
        return Err(Failure::Unreadable(format!(
            "{}: Lean {actual}, and the pin names {}",
            environment.display(),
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

    /// The pin, read from a scratch directory the caller removes: a test can then leave it unbuilt.
    fn unbuilt(name: &str) -> Pins {
        let mut pins = read_pins().expect("the pin");
        let directory =
            std::env::temp_dir().join(format!("ledger-certify-pin-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("a scratch directory");
        pins.directory = directory;
        pins
    }

    #[test]
    fn an_environment_without_a_lake_is_refused_with_the_pin() {
        let pins = unbuilt("unbuilt");
        let failure = check_toolchain(&pins).expect_err("the pin is not built");
        let message = failure.message();
        assert!(message.contains("no `.lake`"), "{message}");
        assert!(message.contains(&pins.toolchain), "{message}");
        assert!(message.contains(&pins.mathlib), "{message}");
        let _ = std::fs::remove_dir_all(&pins.directory);
    }

    /// A run a kill ended leaves its directory and its lock; the next run removes both, and a live run's
    /// it leaves alone, because the lock is what tells them apart.
    #[test]
    fn a_killed_runs_directory_is_swept_and_a_live_runs_is_kept() {
        let cache = std::env::temp_dir().join(format!("ledger-certify-run-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cache);
        std::fs::create_dir_all(cache.join(".run-1-0")).expect("a killed run");
        std::fs::write(cache.join(".run-1-0.lock"), b"").expect("a lock");
        std::fs::create_dir_all(cache.join(".run-2-0")).expect("a live run");
        let held = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(cache.join(".run-2-0.lock"))
            .expect("a lock");
        held.lock().expect("a lock");

        let run = Oleans::new(&cache).expect("a run");
        assert!(!cache.join(".run-1-0").exists(), "a killed run's directory");
        assert!(!cache.join(".run-1-0.lock").exists(), "a killed run's lock");
        assert!(cache.join(".run-2-0").exists(), "a live run's directory");
        let own = run.directory.clone();
        drop(run);
        assert!(!own.exists(), "a run removes its own directory");
        assert_eq!(
            std::fs::read_dir(&cache).expect("a cache").count(),
            2,
            "only the live run is left"
        );
        drop(held);
        let _ = std::fs::remove_dir_all(&cache);
    }

    /// A run holds its lock by the file its path names: a sweep that takes the lock between the create
    /// and the lock leaves the name to the next run of the process, so a run that went on would write
    /// its temporaries into that run's directory.
    #[test]
    fn a_run_owns_the_lock_it_wrote_its_token_into() {
        let cache = std::env::temp_dir().join(format!("ledger-certify-own-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cache);
        std::fs::create_dir_all(&cache).expect("a cache");
        let lock = cache.join(format!("{RUN}7-0.lock"));
        let token = format!("{}-7", std::process::id());
        let mut held = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&lock)
            .expect("a lock");
        held.write_all(token.as_bytes()).expect("a token");
        held.lock().expect("a lock");
        assert!(owns(&lock, &token), "the path names the lock the run wrote");
        std::fs::remove_file(&lock).expect("a swept lock");
        assert!(!owns(&lock, &token), "a swept lock's path is no run's");
        let other = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&lock)
            .expect("another run's lock");
        assert!(
            !owns(&lock, &token),
            "a swept name another run holds is no run's token"
        );
        drop(other);
        drop(held);
        let _ = std::fs::remove_dir_all(&cache);
    }

    /// `lean_root` is an input to a key only when it adds a directory the pin's own search path does
    /// not have: a tree the pin answers, and one that is not there, supply no module a key omits.
    #[test]
    fn a_lean_root_is_an_input_only_when_it_adds_a_directory() {
        let directory =
            std::env::temp_dir().join(format!("ledger-certify-added-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        let tree = directory.join(ARTEFACTS);
        std::fs::create_dir_all(&tree).expect("a build");
        let base = std::env::join_paths([&tree]).expect("a search path");
        assert_eq!(added(None, ""), None);
        assert_eq!(added(Some(&directory), &base.to_string_lossy()), None);
        assert_eq!(added(Some(&directory), ""), Some(canonical(&tree)));
        std::fs::remove_dir_all(&tree).expect("a build");
        assert_eq!(added(Some(&directory), ""), None);
        let _ = std::fs::remove_dir_all(&directory);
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
