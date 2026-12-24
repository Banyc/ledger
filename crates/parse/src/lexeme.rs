use winnow::ModalResult;
use winnow::error::{ContextError, ErrMode};

use ast::{Ratio, Source};

/// The one refusal every parser here raises: no consumption, no commitment, so an enclosing
/// alternative can try another shape at the same offset.
pub fn refuse<T>() -> ModalResult<T> {
    Err(ErrMode::Backtrack(ContextError::new()))
}

/// Words that cannot be an identifier, so the grammar never needs a lookahead for them.
pub const KEYWORDS: [&str; 57] = [
    "def",
    "lemma",
    "example",
    "axiom",
    "symbol",
    "predicate",
    "opaque",
    "carrier",
    "Type",
    "given",
    "prove",
    "proof",
    "source",
    "by",
    "end",
    "intro",
    "suppose",
    "witness",
    "mod",
    "use",
    "crate",
    "self",
    "super",
    "from",
    "all",
    "some",
    "in",
    "false",
    "true",
    "power_set",
    "pair_set",
    "pair",
    "Z",
    "Rat",
    "Real",
    "Complex",
    "Any",
    "i",
    "Seq",
    "Set",
    "nil",
    "cons",
    "product",
    "length",
    "nth",
    "append",
    "repeat",
    "gfold",
    "powers",
    "of_fn",
    "the",
    "cond",
    "fold",
    "let",
    "data",
    "quotient",
    "sort",
];

/// Skip whitespace and `#` comments.
pub fn ws(input: &mut &str) -> ModalResult<()> {
    loop {
        let rest = input.trim_start();
        *input = rest;
        match rest.strip_prefix('#') {
            Some(after) => {
                let end = after.find('\n').unwrap_or(after.len());
                *input = &after[end..];
            }
            None => return Ok(()),
        }
    }
}

fn boundary(rest: &str) -> bool {
    rest.chars()
        .next()
        .is_none_or(|c| !(c.is_alphanumeric() || c == '_'))
}

/// A word with a boundary after it.
pub fn keyword(input: &mut &str, word: &str) -> ModalResult<()> {
    ws(input)?;
    match input.strip_prefix(word) {
        Some(rest) if boundary(rest) => {
            *input = rest;
            Ok(())
        }
        _ => refuse(),
    }
}

/// Punctuation: no boundary check, since symbols are never a prefix of an identifier.
pub fn symbol(input: &mut &str, text: &str) -> ModalResult<()> {
    ws(input)?;
    match input.strip_prefix(text) {
        Some(rest) => {
            *input = rest;
            Ok(())
        }
        None => refuse(),
    }
}

pub fn ident(input: &mut &str) -> ModalResult<String> {
    ws(input)?;
    let taken: String = input
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    let starts = taken
        .chars()
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_');
    if !starts || KEYWORDS.contains(&taken.as_str()) {
        return refuse();
    }
    *input = &input[taken.len()..];
    Ok(taken)
}

/// A module component: an identifier, or the one keyword a path may name. `data` is a declaration
/// keyword and a module name at once, and after `mod` or a `::` it names no declaration, so the
/// library's own directory is reachable (`std/data/mod.ledger`).
pub fn component(input: &mut &str) -> ModalResult<String> {
    ws(input)?;
    if keyword(input, "data").is_ok() {
        return Ok("data".to_owned());
    }
    ident(input)
}

pub fn decimal(input: &mut &str) -> ModalResult<u32> {
    ws(input)?;
    let digits: String = input.chars().take_while(char::is_ascii_digit).collect();
    if digits.is_empty() {
        return refuse();
    }
    let value = digits
        .parse()
        .map_err(|_| ErrMode::Cut(ContextError::new()))?;
    *input = &input[digits.len()..];
    Ok(value)
}

pub fn integer(input: &mut &str) -> ModalResult<i64> {
    ws(input)?;
    let negative = input.strip_prefix('-').is_some();
    if negative {
        *input = &input[1..];
    }
    let digits: String = input.chars().take_while(char::is_ascii_digit).collect();
    if digits.is_empty() {
        return refuse();
    }
    let value: i64 = digits
        .parse()
        .map_err(|_| ErrMode::Cut(ContextError::new()))?;
    *input = &input[digits.len()..];
    Ok(if negative { -value } else { value })
}

/// A rational literal: an optional sign, digits, `/`, and a positive denominator. One token, so
/// `/` is never an operator.
pub fn ratio(input: &mut &str) -> ModalResult<Ratio> {
    ws(input)?;
    let negative = input.strip_prefix('-').is_some();
    if negative {
        *input = &input[1..];
    }
    let digits = |input: &mut &str| -> ModalResult<i128> {
        let taken: String = input.chars().take_while(char::is_ascii_digit).collect();
        if taken.is_empty() {
            return refuse();
        }
        let value = taken
            .parse()
            .map_err(|_| ErrMode::Cut(ContextError::new()))?;
        *input = &input[taken.len()..];
        Ok(value)
    };
    let numerator = digits(input)?;
    if symbol(input, "/").is_err() {
        return refuse();
    }
    let denominator = digits(input)?;
    let value = if negative { -numerator } else { numerator };
    match Ratio::new(value, denominator) {
        Some(ratio) => Ok(ratio),
        None => refuse(),
    }
}

/// How much of `origin` the parser has read when `rest` is what is left: an offset is measured
/// from the start of the whole text, so a token's position and a refusal's are read the same way.
pub(crate) fn consumed(origin: &str, rest: &str) -> usize {
    origin.len() - rest.len()
}

/// A source: `<system>:<identifier>`, and nothing else. One token with exactly one colon, so a
/// citation is greppable and checkable against the system it names; free prose and a second colon
/// are refused. `origin` is the whole text, so the token's offset is where the parser found it.
pub fn source(input: &mut &str, origin: &str) -> ModalResult<Source> {
    ws(input)?;
    let offset = consumed(origin, input);
    let token: String = input.chars().take_while(|c| !c.is_whitespace()).collect();
    let Some((system, identifier)) = token.split_once(':') else {
        return refuse();
    };
    let named = system
        .chars()
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
        && system.chars().all(|c| c.is_alphanumeric() || c == '_')
        && !KEYWORDS.contains(&system);
    if !named || identifier.is_empty() || identifier.contains(':') {
        return refuse();
    }
    *input = &input[token.len()..];
    Ok(Source {
        system: system.to_owned(),
        identifier: identifier.to_owned(),
        offset,
    })
}

/// An identifier-shaped word, keywords included: a rule's spelling is a keyword.
pub fn word(input: &mut &str) -> ModalResult<String> {
    ws(input)?;
    let taken: String = input
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    if !taken
        .chars()
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_')
    {
        return refuse();
    }
    *input = &input[taken.len()..];
    Ok(taken)
}

/// `name::name::…`, and nothing for a word that writes no `::`: a sort written by the module path that
/// declares it and its own name, which is how a sort a keyword already reads (`Seq`) is written at a
/// use site. Components are words, so a path may name the `data` module.
pub fn qualified(input: &mut &str) -> ModalResult<Option<String>> {
    let before = *input;
    let Ok(first) = word(input) else {
        return Ok(None);
    };
    let mut path = first;
    let mut segments = 1;
    while symbol(input, "::").is_ok() {
        match word(input) {
            Ok(segment) => {
                path.push_str("::");
                path.push_str(&segment);
                segments += 1;
            }
            Err(_) => {
                *input = before;
                return Ok(None);
            }
        }
    }
    if segments < 2 {
        *input = before;
        return Ok(None);
    }
    Ok(Some(path))
}
