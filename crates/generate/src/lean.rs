//! The Lean side read as declaration shapes: a module is a path below the tree root, and a
//! declaration is a head at column 0 that says `theorem` or `lemma` behind its attributes and
//! modifiers, its name, and the binders before its top-level `:`. No Lean is parsed.

use std::collections::BTreeSet;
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
    pub binders: Result<Mapped, Unread>,
}

/// The sorts a declaration's parameter binders take, and how many hypothesis binders were dropped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mapped {
    pub sorts: Vec<Sort>,
    pub dropped: usize,
}

/// A ledger sort a binder type denotes: one of the four number sorts, or the opaque sort that names
/// a parameter of a type the generator does not read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Int,
    Rat,
    Real,
    Complex,
    Any,
}

impl Sort {
    /// The ledger sort name, as `predicate` writes its arguments.
    pub fn name(self) -> &'static str {
        match self {
            Sort::Int => "Int",
            Sort::Rat => "Rat",
            Sort::Real => "Real",
            Sort::Complex => "Complex",
            Sort::Any => "Any",
        }
    }

    /// The ledger set term whose elements have this sort, as `all x in …` writes its domain.
    pub fn set(self) -> &'static str {
        match self {
            Sort::Int => "Z",
            Sort::Rat => "Rat",
            Sort::Real => "Real",
            Sort::Complex => "Complex",
            Sort::Any => "Any",
        }
    }
}

/// Why a declaration's binders did not map: the text before the statement's `:` is not a list of
/// binder groups — a group is unbalanced, a `:=` stands before any type, or no top-level `:` closes
/// the signature — so neither an arity nor a hypothesis count can be claimed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unread {
    pub detail: String,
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

/// A declaration's keyword: the ways a Lean file names something a citation can point at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Theorem,
    Lemma,
    Def,
}

/// Every declaration the text holds, in file order.
pub(crate) fn declarations(text: &str) -> Vec<Declaration> {
    let stripped = without_comments(text);
    let mut found = Vec::new();
    for (kind, name, after) in heads(&stripped) {
        if kind == Kind::Def {
            continue;
        }
        found.push(Declaration {
            name,
            binders: signature(&text[after..]),
        });
    }
    found
}

/// Every declaration name the text holds, whatever its keyword: what a citation may point at in
/// this file, read by the same scan `declarations` reads, so a name the generator cites is a name
/// the verifier finds.
pub fn declared_names(text: &str) -> BTreeSet<String> {
    heads(&without_comments(text))
        .into_iter()
        .map(|(_, name, _)| name)
        .collect()
}

/// Every declaration head the text holds, in file order: the keyword, the name, and the offset just
/// past the name. `text` is a text whose comments are blanked, so a prose line inside a doc comment
/// that begins `theorem` names nothing.
fn heads(text: &str) -> Vec<(Kind, String, usize)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        match head(text, at) {
            Some((kind, name, after)) => {
                found.push((kind, name, after));
                at = next_line(bytes, after);
            }
            None => at = next_line(bytes, at),
        }
    }
    found
}

/// The words that may stand between a line's first column and the keyword, so `protected theorem`
/// and `public noncomputable lemma` are declarations and their names are read.
const MODIFIERS: [&str; 8] = [
    "private",
    "protected",
    "public",
    "noncomputable",
    "nonrec",
    "partial",
    "unsafe",
    "scoped",
];

/// The declaration head that starts at `at`, a line's first column: the attributes and modifiers
/// before the keyword, the keyword, and the name; an indented `theorem` is inside a proof.
fn head(text: &str, at: usize) -> Option<(Kind, String, usize)> {
    let bytes = text.as_bytes();
    if bytes.get(at).is_none_or(u8::is_ascii_whitespace) {
        return None;
    }
    let mut i = at;
    loop {
        if bytes.get(i..)?.starts_with(b"@[") {
            i = after_attribute(text, i)?;
        } else {
            let end = word_end(bytes, i);
            let word = &text[i..end];
            // A word ends where Lean ends it, so `theorem.` and `lemma)` are prose, not a keyword.
            if !text[end..].starts_with(char::is_whitespace) {
                return None;
            }
            if let Some(kind) = kind(word) {
                let (name, after) = name_after(text, end)?;
                return Some((kind, name, after));
            }
            if !MODIFIERS.contains(&word) {
                return None;
            }
            i = end;
        }
        i = skip_whitespace(bytes, i)?;
    }
}

/// The keyword a word states, if it is one.
fn kind(word: &str) -> Option<Kind> {
    match word {
        "theorem" => Some(Kind::Theorem),
        "lemma" => Some(Kind::Lemma),
        "def" => Some(Kind::Def),
        _ => None,
    }
}

/// The name after a keyword that ends at `at`, and the offset just past it. A dot stays in the
/// name, since Lean writes a namespaced declaration's full name.
fn name_after(text: &str, at: usize) -> Option<(String, usize)> {
    let rest = &text[at..];
    let trimmed = rest.trim_start();
    let end = trimmed
        .find(|c: char| c.is_whitespace() || matches!(c, ':' | '(' | '[' | '{'))
        .unwrap_or(trimmed.len());
    let name = trimmed.get(..end).filter(|name| !name.is_empty())?;
    Some((name.to_owned(), at + (rest.len() - trimmed.len()) + end))
}

/// The offset just past the `@[` attribute that starts at `at`, its brackets balanced, so an
/// attribute written across two lines is one head and not a declaration on its own.
fn after_attribute(text: &str, at: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut i = at + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The offset of the first byte at or after `at` that is not whitespace.
fn skip_whitespace(bytes: &[u8], at: usize) -> Option<usize> {
    let mut i = at;
    while bytes.get(i).is_some_and(u8::is_ascii_whitespace) {
        i += 1;
    }
    (i < bytes.len()).then_some(i)
}

/// The offset just past the word that starts at `at`: letters, digits and `_`.
fn word_end(bytes: &[u8], at: usize) -> usize {
    let mut end = at;
    while bytes
        .get(end)
        .is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
    {
        end += 1;
    }
    end
}

/// The offset of the line after the one holding `at`.
fn next_line(bytes: &[u8], at: usize) -> usize {
    match bytes
        .get(at..)
        .and_then(|rest| rest.iter().position(|byte| *byte == b'\n'))
    {
        Some(offset) => at + offset + 1,
        None => bytes.len(),
    }
}

/// The text with every comment blanked to spaces, its newlines kept, so an offset in the result is
/// the same offset in the text: `--` to the end of its line, and a `/- … -/` block, which Lean
/// nests. A doc comment's prose is a line no reader of the tree takes for a declaration.
fn without_comments(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut blanked = vec![b' '; bytes.len()];
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\n' {
            blanked[i] = b'\n';
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"--") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"/-") {
            let mut depth = 0usize;
            while i < bytes.len() {
                if bytes[i..].starts_with(b"/-") {
                    depth += 1;
                    i += 2;
                } else if bytes[i..].starts_with(b"-/") {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if bytes[i] == b'\n' {
                        blanked[i] = b'\n';
                    }
                    i += 1;
                }
            }
            continue;
        }
        blanked[i] = bytes[i];
        i += 1;
    }
    String::from_utf8(blanked).expect("a blanked copy of UTF-8 is UTF-8")
}

/// The binders of one declaration, from the end of its name to its top-level `:`. A binder whose
/// type is a ledger sort is a parameter of that sort; one whose type is a proposition is a dropped
/// hypothesis; any other type, written or inferred, is a parameter of the opaque sort.
pub(crate) fn signature(rest: &str) -> Result<Mapped, Unread> {
    let bytes = rest.as_bytes();
    let mut depth = 0usize;
    let mut colon = None;
    let mut i = 0;
    while i < bytes.len() {
        if let Some(open) = opening(bytes, i) {
            depth += 1;
            i += open.len();
            continue;
        }
        if let Some(close) = closing_at(bytes, i) {
            if depth == 0 {
                return Err(unread("unbalanced binder delimiter"));
            }
            depth -= 1;
            i += close.len();
            continue;
        }
        match bytes[i] {
            b':' if depth == 0 => {
                if bytes.get(i + 1) == Some(&b'=') {
                    return Err(unread("no statement type before `:=`"));
                }
                colon = Some(i);
                break;
            }
            b'\n' if depth == 0 => {
                if blank_line_after(bytes, i + 1) {
                    return Err(unread("no top-level `:` before the body"));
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
                    return Err(unread("unclosed block comment"));
                };
                i += end + 4;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let Some(colon) = colon else {
        return Err(unread("no top-level `:`"));
    };
    binders(&rest[..colon])
}

/// The delimiter pairs a binder group can be written with: explicit `(…)`, implicit `{…}`,
/// instance `[…]`, and Lean's strict-implicit `⦃…⦄`. One table, so the scan and the group reader
/// cannot disagree about which characters open and close a group.
const DELIMITERS: [(&str, &str); 4] = [("(", ")"), ("{", "}"), ("[", "]"), ("⦃", "⦄")];

/// The opening delimiter that starts at `at`, if one does.
fn opening(bytes: &[u8], at: usize) -> Option<&'static str> {
    DELIMITERS
        .iter()
        .find(|(open, _)| bytes[at..].starts_with(open.as_bytes()))
        .map(|(open, _)| *open)
}

/// The closing delimiter that starts at `at`, if one does.
fn closing_at(bytes: &[u8], at: usize) -> Option<&'static str> {
    DELIMITERS
        .iter()
        .find(|(_, close)| bytes[at..].starts_with(close.as_bytes()))
        .map(|(_, close)| *close)
}

/// The closing delimiter that matches `open`.
fn closing(open: &str) -> &'static str {
    DELIMITERS
        .iter()
        .find(|(candidate, _)| *candidate == open)
        .map(|(_, close)| *close)
        .expect("a delimiter has a close")
}

/// Whether the text from `at` begins a line that is empty or only the end of the file.
fn blank_line_after(bytes: &[u8], at: usize) -> bool {
    let mut i = at;
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r') {
        i += 1;
    }
    i >= bytes.len() || bytes[i] == b'\n'
}

/// Walk the binder region and collect each group's contribution. An explicit `(…)`, implicit `{…}`,
/// instance `[…]` and strict-implicit `⦃…⦄` group all count, in the order they are written.
fn binders(region: &str) -> Result<Mapped, Unread> {
    let bytes = region.as_bytes();
    let mut mapped = Mapped {
        sorts: Vec::new(),
        dropped: 0,
    };
    let mut i = 0;
    while i < bytes.len() {
        if let Some(open) = opening(bytes, i) {
            let (inner, after) = group(region, i)?;
            match binder(inner, open)? {
                Binder::Parameters { sort, count } => {
                    mapped.sorts.extend(std::iter::repeat_n(sort, count));
                }
                Binder::Hypotheses(count) => mapped.dropped += count,
            }
            i = after;
            continue;
        }
        match bytes[i] {
            b if b.is_ascii_whitespace() => i += 1,
            b'-' if bytes.get(i + 1) == Some(&b'-') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'-') => {
                let Some(end) = region[i + 2..].find("-/") else {
                    return Err(unread("unclosed block comment"));
                };
                i += end + 4;
            }
            _ => {
                let Some(end) = bare_binder(&region[i..]) else {
                    return Err(unread(&format!(
                        "`{}` is not a binder group",
                        excerpt(&region[i..])
                    )));
                };
                // A name with no group writes no type, so its type is inferred: `Any`.
                mapped.sorts.push(Sort::Any);
                i += end;
            }
        }
    }
    Ok(mapped)
}

/// The text between the opening delimiter at `start` and its matching close.
fn group(region: &str, start: usize) -> Result<(&str, usize), Unread> {
    let bytes = region.as_bytes();
    let open = opening(bytes, start).expect("a group starts with an opening delimiter");
    let close = closing(open);
    let inner = start + open.len();
    let mut depth = 0usize;
    let mut i = inner;
    while i < bytes.len() {
        if let Some(nested) = opening(bytes, i) {
            depth += 1;
            i += nested.len();
            continue;
        }
        if let Some(found) = closing_at(bytes, i) {
            if depth == 0 {
                if found != close {
                    return Err(unread("mismatched binder delimiter"));
                }
                return Ok((&region[inner..i], i + found.len()));
            }
            depth -= 1;
            i += found.len();
            continue;
        }
        i += 1;
    }
    Err(unread("unclosed binder group"))
}

/// What one binder group contributes: an arity of one sort, or dropped hypotheses.
enum Binder {
    Parameters { sort: Sort, count: usize },
    Hypotheses(usize),
}

/// Classify one binder group: `open` is the delimiter that introduced it. An instance binder
/// carries its type as the whole group, since Lean writes no `:` there; any other group carries
/// `names : type`, or `names` alone, whose type is inferred.
fn binder(inner: &str, open: &str) -> Result<Binder, Unread> {
    if open == "[" {
        return Ok(classified(inner.trim(), 1));
    }
    match top_level_colon(inner) {
        Some(colon) => {
            let names = names(&inner[..colon])?;
            Ok(classified(inner[colon + 1..].trim(), names))
        }
        None => {
            let names = names(inner)?;
            Ok(classified("", names))
        }
    }
}

/// How many binders a group names, in the text before its `:` or its whole body when it writes no
/// type.
fn names(text: &str) -> Result<usize, Unread> {
    let text = text.trim();
    if text.is_empty() {
        return Err(unread("binder group has no name"));
    }
    let names: Vec<&str> = text.split_whitespace().collect();
    if names
        .iter()
        .any(|name| name.contains(['(', ')', '{', '}', '[', ']', ':']))
    {
        return Err(unread("binder names are not identifiers"));
    }
    Ok(names.len())
}

/// One binder group's contribution from its type text: a number sort is arity, a proposition is a
/// dropped hypothesis, and any other type — including none at all, so an inferred one — is the
/// opaque sort. A default value written after `:=` is not part of the type.
fn classified(ty: &str, count: usize) -> Binder {
    let ty = ty.split_once(":=").map_or(ty, |(ty, _)| ty.trim());
    if let Some(sort) = sort_of(ty) {
        return Binder::Parameters { sort, count };
    }
    if is_proposition(ty) {
        return Binder::Hypotheses(count);
    }
    Binder::Parameters {
        sort: Sort::Any,
        count,
    }
}

/// The length of an unparenthesized binder name at the start of `text`, which Lean writes without
/// a type: the type is inferred, so it is the opaque sort.
fn bare_binder(text: &str) -> Option<usize> {
    let mut end = 0;
    for (at, c) in text.char_indices() {
        if c.is_alphanumeric() || c.is_numeric() || matches!(c, '_' | '.' | '\'' | '!' | '?') {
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
        if let Some(open) = opening(bytes, i) {
            depth += 1;
            i += open.len();
            continue;
        }
        if let Some(close) = closing_at(bytes, i) {
            depth = depth.saturating_sub(1);
            i += close.len();
            continue;
        }
        if bytes[i] == b':' && depth == 0 {
            return Some(i);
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

/// The textual marks that only a proposition carries. A binder whose type carries one is a
/// hypothesis about its arguments, and is dropped from the arity.
const PROPOSITION_MARKS: [&str; 18] = [
    "=", "<", ">", "≤", "≥", "≠", "∣", "∈", "⊆", "→", "↔", "∧", "∨", "¬", "True", "False",
    "Nonempty", "Exists",
];

/// Whether a binder type reads as a proposition.
fn is_proposition(ty: &str) -> bool {
    PROPOSITION_MARKS.iter().any(|mark| ty.contains(mark)) || head_is_predicate(ty)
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

fn unread(detail: &str) -> Unread {
    Unread {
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
