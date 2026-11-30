//! The Lean side read as declaration shapes: a module is a path below the tree root, and a
//! declaration is a line at column 0 that says `theorem` or `lemma`, its name, and the binders
//! before its top-level `:`. No Lean is parsed.

use std::path::{Path, PathBuf};

/// One Lean module: the components of its path below the root, and its declarations in the order
/// the file writes them.
pub struct Module {
    pub components: Vec<String>,
    pub declarations: Vec<Declaration>,
}

impl Module {
    /// The module path as Lean writes it, dots between the components.
    pub fn path(&self) -> String {
        self.components.join(".")
    }
}

/// One declaration: its Lean name and what its binders say about the statement.
pub struct Declaration {
    pub name: String,
    pub binders: Result<Mapped, Unmapped>,
}

/// The sorts a declaration's parameter binders take, and how many hypothesis binders were dropped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mapped {
    pub sorts: Vec<Sort>,
    pub dropped: usize,
}

/// A ledger number sort, which is the only kind of Lean binder type the generator can carry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Int,
    Rat,
    Real,
    Complex,
}

impl Sort {
    /// The ledger sort name, as `predicate` writes its arguments.
    pub fn name(self) -> &'static str {
        match self {
            Sort::Int => "Int",
            Sort::Rat => "Rat",
            Sort::Real => "Real",
            Sort::Complex => "Complex",
        }
    }

    /// The ledger set term whose elements have this sort, as `all x in …` writes its domain.
    pub fn set(self) -> &'static str {
        match self {
            Sort::Int => "Z",
            Sort::Rat => "Rat",
            Sort::Real => "Real",
            Sort::Complex => "Complex",
        }
    }
}

/// Why a declaration's binders did not become a predicate of known arity: a type is neither a
/// ledger sort nor a proposition, a type may be a function or an implication, or the signature
/// itself could not be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unmapped {
    NoSort { binder: String },
    AmbiguousBinder { binder: String },
    AmbiguousSignature { detail: String },
}

/// Every `.lean` file under `root`, in path order, so one tree in gives one tree out.
pub fn tree(root: &Path) -> Result<Vec<Module>, String> {
    let mut files = Vec::new();
    walk(root, &mut files)?;
    files.sort();
    let mut modules = Vec::new();
    for file in &files {
        let relative = file
            .strip_prefix(root)
            .map_err(|error| format!("{}: {error}", file.display()))?;
        let mut components: Vec<String> = relative
            .components()
            .map(|component| component.as_os_str().to_string_lossy().into_owned())
            .collect();
        let stem = components
            .last_mut()
            .ok_or_else(|| format!("{}: no file name", file.display()))?;
        stem.truncate(stem.len() - ".lean".len());
        let text = std::fs::read_to_string(file)
            .map_err(|error| format!("{}: {error}", file.display()))?;
        modules.push(Module {
            components,
            declarations: declarations(&text),
        });
    }
    Ok(modules)
}

/// Every declaration the text holds, in file order.
pub(crate) fn declarations(text: &str) -> Vec<Declaration> {
    let mut found = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        if let Some(name) = declared(line) {
            let after = offset + (name.as_ptr() as usize - line.as_ptr() as usize) + name.len();
            found.push(Declaration {
                name: name.to_owned(),
                binders: signature(&text[after..]),
            });
        }
        offset += line.len();
    }
    found
}

/// The name a declaration line states, if the line is one: `theorem` or `lemma` at column 0, then
/// whitespace, then a name that ends where Lean ends it.
fn declared(line: &str) -> Option<&str> {
    let rest = line
        .strip_prefix("theorem")
        .or_else(|| line.strip_prefix("lemma"))?;
    if !rest.starts_with(char::is_whitespace) && !rest.is_empty() {
        return None;
    }
    let name = rest.trim_start();
    let end = name
        .find(|c: char| c.is_whitespace() || matches!(c, ':' | '(' | '[' | '{'))
        .unwrap_or(name.len());
    Some(&name[..end])
}

/// The binders of one declaration, from the end of its name to its top-level `:`. A binder whose
/// type is a ledger sort is a parameter; one whose type is a proposition is a dropped hypothesis;
/// anything else is reported rather than guessed.
pub(crate) fn signature(rest: &str) -> Result<Mapped, Unmapped> {
    let bytes = rest.as_bytes();
    let mut depth = 0usize;
    let mut colon = None;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'{' | b'[' => depth += 1,
            b')' | b'}' | b']' => {
                if depth == 0 {
                    return Err(ambiguous("unbalanced binder delimiter"));
                }
                depth -= 1;
            }
            b':' if depth == 0 => {
                if bytes.get(i + 1) == Some(&b'=') {
                    return Err(ambiguous("no statement type before `:=`"));
                }
                colon = Some(i);
                break;
            }
            b'\n' if depth == 0 => {
                if blank_line_after(bytes, i + 1) {
                    return Err(ambiguous("no top-level `:` before the body"));
                }
            }
            b'-' if depth == 0 && bytes.get(i + 1) == Some(&b'-') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if depth == 0 && bytes.get(i + 1) == Some(&b'-') => {
                let Some(end) = rest[i + 2..].find("-/") else {
                    return Err(ambiguous("unclosed block comment"));
                };
                i += end + 4;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let Some(colon) = colon else {
        return Err(ambiguous("no top-level `:`"));
    };
    binders(&rest[..colon])
}

/// Whether the text from `at` begins a line that is empty or only the end of the file.
fn blank_line_after(bytes: &[u8], at: usize) -> bool {
    let mut i = at;
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r') {
        i += 1;
    }
    i >= bytes.len() || bytes[i] == b'\n'
}

/// Walk the binder region and collect each group's contribution. An explicit `(…)`, implicit `{…}`
/// and instance `[…]` group all count, in the order they are written.
fn binders(region: &str) -> Result<Mapped, Unmapped> {
    let bytes = region.as_bytes();
    let mut mapped = Mapped {
        sorts: Vec::new(),
        dropped: 0,
    };
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b if b.is_ascii_whitespace() => i += 1,
            b'-' if bytes.get(i + 1) == Some(&b'-') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'-') => {
                let Some(end) = region[i + 2..].find("-/") else {
                    return Err(ambiguous("unclosed block comment"));
                };
                i += end + 4;
            }
            b'(' | b'{' | b'[' => {
                let close = match bytes[i] {
                    b'(' => b')',
                    b'{' => b'}',
                    _ => b']',
                };
                let (inner, after) = group(region, i, close)?;
                match binder(inner, bytes[i])? {
                    Binder::Parameters { sort, count } => {
                        mapped.sorts.extend(std::iter::repeat_n(sort, count));
                    }
                    Binder::Hypotheses(count) => mapped.dropped += count,
                }
                i = after;
            }
            _ => {
                if let Some(end) = bare_binder(&region[i..]) {
                    return Err(Unmapped::NoSort {
                        binder: excerpt(&region[i..i + end]),
                    });
                }
                return Err(ambiguous(&format!(
                    "`{}` is not a binder group",
                    excerpt(&region[i..])
                )));
            }
        }
    }
    Ok(mapped)
}

/// The text between the opening delimiter at `start` and its matching close.
fn group(region: &str, start: usize, close: u8) -> Result<(&str, usize), Unmapped> {
    let bytes = region.as_bytes();
    let mut depth = 0usize;
    let mut i = start;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'{' | b'[' => depth += 1,
            b')' | b'}' | b']' => {
                if depth == 0 {
                    return Err(ambiguous("unbalanced binder delimiter"));
                }
                depth -= 1;
                if depth == 0 {
                    if bytes[i] != close {
                        return Err(ambiguous("mismatched binder delimiter"));
                    }
                    return Ok((&region[start + 1..i], i + 1));
                }
            }
            _ => {}
        }
        i += 1;
    }
    Err(ambiguous("unclosed binder group"))
}

/// What one binder group contributes: an arity of one sort, or dropped hypotheses.
enum Binder {
    Parameters { sort: Sort, count: usize },
    Hypotheses(usize),
}

/// Classify one binder group: `open` is the delimiter that introduced it.
fn binder(inner: &str, open: u8) -> Result<Binder, Unmapped> {
    if open == b'[' {
        return hypothesis_or_ambiguous(inner);
    }
    let Some(colon) = top_level_colon(inner) else {
        return hypothesis_or_ambiguous(inner);
    };
    let names = inner[..colon].trim();
    if names.is_empty() {
        return Err(ambiguous("binder group has no name"));
    }
    let names: Vec<&str> = names.split_whitespace().collect();
    if names
        .iter()
        .any(|name| name.contains(['(', ')', '{', '}', '[', ']', ':']))
    {
        return Err(ambiguous("binder names are not identifiers"));
    }
    let ty = inner[colon + 1..].trim();
    let sort = match sort_of(ty) {
        Some(sort) => Some(sort),
        None => match proposition(ty) {
            Proposition::Yes => None,
            Proposition::No => {
                return Err(Unmapped::NoSort {
                    binder: excerpt(ty),
                });
            }
            Proposition::Ambiguous => {
                return Err(Unmapped::AmbiguousBinder {
                    binder: excerpt(ty),
                });
            }
        },
    };
    Ok(match sort {
        Some(sort) => Binder::Parameters {
            sort,
            count: names.len(),
        },
        None => Binder::Hypotheses(names.len()),
    })
}

/// An instance binder carries its type as the whole group, since Lean writes no `:` there.
fn hypothesis_or_ambiguous(inner: &str) -> Result<Binder, Unmapped> {
    let ty = inner.trim();
    if sort_of(ty).is_some() {
        return Err(ambiguous("a sort in an instance binder"));
    }
    match proposition(ty) {
        Proposition::Yes => Ok(Binder::Hypotheses(1)),
        Proposition::No => Err(Unmapped::NoSort {
            binder: excerpt(ty),
        }),
        Proposition::Ambiguous => Err(Unmapped::AmbiguousBinder {
            binder: excerpt(ty),
        }),
    }
}

/// The length of an unparenthesized binder name at the start of `text`, which Lean writes without
/// a type: the type is inferred, so it is no ledger sort.
fn bare_binder(text: &str) -> Option<usize> {
    let mut end = 0;
    for (at, c) in text.char_indices() {
        if c.is_alphanumeric() || c == '_' || c == '.' {
            end = at + c.len_utf8();
        } else {
            break;
        }
    }
    (end > 0).then_some(end)
}

/// The first `:` in a binder group that is not nested inside another group.
fn top_level_colon(inner: &str) -> Option<usize> {
    let bytes = inner.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'{' | b'[' => depth += 1,
            b')' | b'}' | b']' => depth = depth.saturating_sub(1),
            b':' if depth == 0 => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

/// The ledger sort a Lean binder type denotes. The type is matched after whitespace and one
/// leading `(` or `{` are removed.
fn sort_of(ty: &str) -> Option<Sort> {
    let ty = ty.trim();
    let ty = ty
        .strip_prefix('(')
        .or_else(|| ty.strip_prefix('{'))
        .unwrap_or(ty)
        .trim();
    match ty {
        "ℕ" | "ℤ" | "Nat" | "Int" => Some(Sort::Int),
        "ℚ" | "Rat" => Some(Sort::Rat),
        "ℝ" | "Real" => Some(Sort::Real),
        "ℂ" | "Complex" => Some(Sort::Complex),
        _ => None,
    }
}

/// Whether a non-sort binder type reads as a proposition, as a function type, or as neither.
enum Proposition {
    Yes,
    No,
    Ambiguous,
}

/// The textual marks that only a proposition carries.
const PROPOSITION_MARKS: [&str; 18] = [
    "=", "<", ">", "≤", "≥", "≠", "∣", "∈", "⊆", "→", "↔", "∧", "∨", "¬", "True", "False",
    "Nonempty", "Exists",
];

fn proposition(ty: &str) -> Proposition {
    let arrow = ty.contains('→');
    let marked = PROPOSITION_MARKS.iter().any(|mark| ty.contains(mark)) || head_is_predicate(ty);
    match (arrow, marked) {
        (true, true) if has_non_arrow_mark(ty) => Proposition::Yes,
        (true, _) => Proposition::Ambiguous,
        (false, true) => Proposition::Yes,
        (false, false) => Proposition::No,
    }
}

/// The proposition marks other than the arrow itself, which alone does not settle a binder.
fn has_non_arrow_mark(ty: &str) -> bool {
    PROPOSITION_MARKS
        .iter()
        .filter(|mark| **mark != "→")
        .any(|mark| ty.contains(mark))
        || head_is_predicate(ty)
}

/// A predicate name convention: `IsNat`, `NeZero`, and their kin read as propositions.
fn head_is_predicate(ty: &str) -> bool {
    let head = ty
        .trim_start_matches(|c: char| c == '(' || c == '{' || c.is_whitespace())
        .split(|c: char| c.is_whitespace() || matches!(c, '(' | '{' | '['))
        .next()
        .unwrap_or("");
    let head = head.rsplit('.').next().unwrap_or(head);
    let mut chars = head.chars();
    let first = chars.next();
    let second = chars.next();
    matches!(
        (first, second),
        (Some('I'), Some('s')) | (Some('N'), Some('e'))
    )
}

/// A short single-line form of text, for a skip message.
fn excerpt(text: &str) -> String {
    let joined = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut out: String = joined.chars().take(48).collect();
    if joined.chars().count() > 48 {
        out.push_str("...");
    }
    out
}

fn ambiguous(detail: &str) -> Unmapped {
    Unmapped::AmbiguousSignature {
        detail: detail.to_owned(),
    }
}

fn walk(directory: &Path, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|error| format!("{}: {error}", directory.display()))?
            .path();
        if path.is_dir() {
            walk(&path, found)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "lean")
        {
            found.push(path);
        }
    }
    Ok(())
}
