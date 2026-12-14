//! The surface grammar: text in, [`ast`] out. Nothing is typed or checked here, so a file that
//! parses may still be refused by the kernel.

pub mod decl;
pub mod formula;
pub mod lexeme;
pub mod qualify;

pub use decl::{ParseError, parse_file};
