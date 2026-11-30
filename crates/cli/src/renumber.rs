//! `ledger renumber`: a lemma's steps numbered from one, and every number a justification names
//! rewritten to the step it names. The text is rewritten in place, so a comment, a blank line and a
//! line's own spacing survive: the numbers are the only thing this verb decides.

use std::collections::BTreeMap;
use std::path::Path;

/// Number every lemma of one file, and say how many lemmas it holds. A file the parser refuses is
/// refused before anything is written, so a rewrite never lands on text that is not a script.
pub fn run(file: &Path) -> Result<usize, String> {
    let text = crate::read_text(file)?;
    let declarations = crate::parse_text(file, &text)?;
    let numbered = renumber(&text);
    if numbered != text {
        std::fs::write(file, &numbered).map_err(|error| format!("{}: {error}", file.display()))?;
    }
    Ok(declarations
        .iter()
        .filter(|declaration| matches!(declaration, ast::Decl::Lemma(_)))
        .count())
}

/// The file's text with every lemma's step labels renumbered and every reference mapped.
fn renumber(text: &str) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out: Vec<String> = Vec::with_capacity(lines.len());
    let mut cursor = 0;
    for (begin, end) in sections(&lines) {
        out.extend(lines[cursor..begin].iter().map(|line| (*line).to_owned()));
        cursor = end;
        let section = &lines[begin..end];
        // A step is numbered after the premises it reads, and a premise keeps its number, so `cites`
        // adds the premises to the label table as themselves.
        let mut map: BTreeMap<u32, u32> = BTreeMap::new();
        let mut next = section
            .iter()
            .filter_map(|line| given(line))
            .max()
            .unwrap_or(0)
            + 1;
        for line in section {
            if let Some((_, was)) = label(line) {
                map.insert(was, next);
                next += 1;
            }
        }
        let mut cites = map.clone();
        for line in section {
            if let Some(number) = given(line) {
                cites.insert(number, number);
            }
        }
        for line in section {
            match label(line) {
                Some((indent, was)) => {
                    let statement = &line[indent..][format!("{was}. ").len()..];
                    out.push(format!(
                        "{}{}. {}",
                        " ".repeat(indent),
                        map[&was],
                        references(statement, &cites)
                    ));
                }
                None => out.push((*line).to_owned()),
            }
        }
    }
    out.extend(lines[cursor..].iter().map(|line| (*line).to_owned()));
    out.join("\n")
}

/// The half-open line range of each section: a top-level declaration, and the lines under it.
fn sections(lines: &[&str]) -> Vec<(usize, usize)> {
    let mut starts: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| boundary(line))
        .map(|(index, _)| index)
        .collect();
    starts.push(lines.len());
    starts.windows(2).map(|pair| (pair[0], pair[1])).collect()
}

fn boundary(line: &str) -> bool {
    !line.is_empty() && !line.starts_with(' ') && !line.starts_with('#')
}

/// A step line's indentation and its number: the leading spaces, the digits, `. `.
fn label(line: &str) -> Option<(usize, u32)> {
    let indent = line.len() - line.trim_start_matches(' ').len();
    let trimmed = &line[indent..];
    let digits: String = trimmed.chars().take_while(char::is_ascii_digit).collect();
    if digits.is_empty() || !trimmed[digits.len()..].starts_with(". ") {
        return None;
    }
    Some((indent, digits.parse().ok()?))
}

/// A premise line's number: `given 7: ...`.
fn given(line: &str) -> Option<u32> {
    let rest = line.trim_start_matches(' ').strip_prefix("given ")?;
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    if digits.is_empty() || !rest[digits.len()..].starts_with(':') {
        return None;
    }
    digits.parse().ok()
}

/// Rewrite the numbers in the parenthesised list after ` by `, which are the rows the justification
/// names. A number no step and no premise carries names the step before it, so closing a gap by
/// citing the gap closes to the step above.
fn references(statement: &str, map: &BTreeMap<u32, u32>) -> String {
    let Some(at) = statement.find(" by ") else {
        return statement.to_owned();
    };
    let tail = &statement[at + 4..];
    let Some(open) = tail.find('(') else {
        return statement.to_owned();
    };
    let mut depth = 0usize;
    let mut close = None;
    for (index, character) in tail[open..].char_indices() {
        match character {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(open + index);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(close) = close else {
        return statement.to_owned();
    };
    let arguments: Vec<String> = split(&tail[open + 1..close])
        .into_iter()
        .map(|argument| numbered(&argument, map))
        .collect();
    format!(
        "{}{}{}{}",
        &statement[..at + 4],
        &tail[..open + 1],
        arguments.join(","),
        &tail[close..]
    )
}

/// One argument with the number it names mapped, and its own spacing kept. A premise's number is
/// mapped to itself, so a step mislabelled with it is numbered as the step it is, and a citation of
/// the premise still names the premise.
fn numbered(argument: &str, map: &BTreeMap<u32, u32>) -> String {
    let trimmed = argument.trim();
    let Ok(number) = trimmed.parse::<u32>() else {
        return argument.to_owned();
    };
    let Some((_, now)) = map.range(..=number).next_back() else {
        return argument.to_owned();
    };
    let start = argument.find(trimmed).expect("the trimmed argument");
    format!(
        "{}{}{}",
        &argument[..start],
        now,
        &argument[start + trimmed.len()..]
    )
}

/// A parenthesis list split at its top-level commas, with each piece's own spacing kept.
fn split(arguments: &str) -> Vec<String> {
    let mut pieces = vec![String::new()];
    let mut depth = 0usize;
    for character in arguments.chars() {
        match character {
            '(' | '{' => depth += 1,
            ')' | '}' => depth -= 1,
            ',' if depth == 0 => {
                pieces.push(String::new());
                continue;
            }
            _ => {}
        }
        pieces.last_mut().expect("a piece is open").push(character);
    }
    pieces
}

#[cfg(test)]
mod tests {
    use super::renumber;

    /// A reference to a number no step and no premise carries names the step before it, and the
    /// labels restart after the givens, so a closed gap leaves a proof numbered from one.
    #[test]
    fn a_gap_is_closed_and_its_reference_follows() {
        let text = "lemma G(a):\n  given 1: 0 < a\n  prove: 0 = 0\n  proof:\n    7. 0 = 0 by eq_refl\n    9. 0 = 0 by hypothesis(8)\n";
        assert_eq!(
            renumber(text),
            "lemma G(a):\n  given 1: 0 < a\n  prove: 0 = 0\n  proof:\n    2. 0 = 0 by eq_refl\n    3. 0 = 0 by hypothesis(2)\n"
        );
    }

    /// Everything that is not a number survives: a comment, a blank line, and the spacing of a
    /// lemma's header.
    #[test]
    fn the_text_around_the_numbers_is_untouched() {
        let text = "# a note\n\nlemma L(\n    P/0):\n  prove: P || !P\n  proof:\n    4. P || !P by classical(3)\n\nuse crate::a::B;\n";
        assert_eq!(
            renumber(text),
            "# a note\n\nlemma L(\n    P/0):\n  prove: P || !P\n  proof:\n    1. P || !P by classical(3)\n\nuse crate::a::B;\n"
        );
    }

    /// A `given` keeps its number, so a citation of one names the same premise after the rewrite,
    /// even where a mislabelled step carries that number.
    #[test]
    fn a_citation_of_a_given_is_not_a_step() {
        let text = "lemma G(a, b):\n  given 1: 0 < a\n  given 2: 0 < b\n  prove: 0 < a && 0 < b\n  proof:\n    1. 0 < a by arith(1)\n    2. 0 < b by arith(2)\n    3. 0 < a && 0 < b by and_intro(1, 2)\n";
        assert_eq!(
            renumber(text),
            "lemma G(a, b):\n  given 1: 0 < a\n  given 2: 0 < b\n  prove: 0 < a && 0 < b\n  proof:\n    3. 0 < a by arith(1)\n    4. 0 < b by arith(2)\n    5. 0 < a && 0 < b by and_intro(1, 2)\n"
        );
    }

    /// A numbered file is the same text: the verb is idempotent, so running it twice is running it.
    #[test]
    fn a_numbered_file_is_unchanged() {
        let text = "lemma L:\n  prove: 0 = 0\n  proof:\n    1. 0 = 0 by eq_refl\n";
        assert_eq!(renumber(text), text);
        assert_eq!(renumber(&renumber(text)), text);
    }
}
