//! `ledger gen --lean`: one ledger file per Lean module and one attributed declaration per
//! `theorem`, `lemma` or `axiom`, its predicate carrying the binder sorts. Nothing reads a proof or
//! invents a name: a module path and a declaration name come from the file they sit in.

pub mod lean;
mod ledger;
#[cfg(test)]
mod tests;

pub use lean::Module;
pub use ledger::{Failure, Reason, Report, SYSTEM, Skip, emit};
