//! `ledger gen --lean`: a Lean tree read into a ledger tree, one file per Lean module and one
//! attributed declaration per `theorem` or `lemma`. Nothing here reads a proof, and nothing here
//! invents a name: a module path and a declaration name come from the file they sit in.

mod lean;
mod ledger;
#[cfg(test)]
mod tests;

pub use lean::Module;
pub use ledger::{Failure, Reason, Report, Skip, emit};
