//! The kernel: the closed rule list, the sorted check, and the replay of a proof script. `Def` is a
//! macro and is unfolded before anything is compared, so a definition never adds an assumption; a
//! definition by structural recursion is its equations, and a rewrite, so it adds none either.

pub mod arith;
pub mod block;
pub mod check;
pub mod datatype;
pub mod env;
pub mod function;
pub mod linear;
pub mod nlinarith;
pub mod notations;
pub mod primitives;
pub mod quotient;
pub mod rational;
pub mod reduce;
pub mod relation;
pub mod ring;
pub mod schedule;
pub mod scheme;
pub mod site;
pub mod sort;
pub mod subst;

// The rules are the replay's alone: a certificate may read `block` and `schedule`, and may not name
// a rule, because the two backends must not share a bug it would take two reviews to find.
pub(crate) mod rules;

pub use check::{
    Kind, Parameter, Replayed, Report, Resolved, check_file, check_file_with, replayed,
};
pub use site::{Refusal, Site};
