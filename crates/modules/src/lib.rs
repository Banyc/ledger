//! Where a module lives and what a `use` path means: the file tree of a crate, as Rust lays it out.
//! Nothing here reads a file or knows a language — a caller hands over the paths and what each file
//! declares, and this crate answers which module it is, what a `mod` reaches, and what a `use` names.

mod error;
mod layout;
mod path;
#[cfg(test)]
mod tests;

pub use error::Error;
pub use layout::{Layout, ROOT, Resolved, Source, WIRING};
pub use path::{Module, Named, Start};
