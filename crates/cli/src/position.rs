//! Where a byte offset sits in the text it was read from: one rule, so a verb that reports a
//! citation and a refusal that reports a parse error name the same line of the same file.

/// The 1-based line the byte `offset` sits on. A newline ends the line it is on, so an offset just
/// past one is on the next: a token at a line's first column is on its own line.
pub fn line(text: &str, offset: usize) -> usize {
    text[..offset].matches('\n').count() + 1
}

/// The 0-based column of `offset` on the line `line` names.
pub fn column(text: &str, offset: usize) -> usize {
    offset.saturating_sub(
        text[..offset]
            .rfind('\n')
            .map_or(0, |previous| previous + 1),
    )
}
