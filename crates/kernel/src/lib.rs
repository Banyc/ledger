//! The kernel: the closed rule list, the sorted check, and the replay of a proof script. `Def` is a
//! macro and is unfolded before anything is compared, so a definition never adds an assumption.

pub mod arith;
pub mod check;
pub mod env;
pub mod linear;
pub mod primitives;
pub mod rational;
pub mod ring;
pub mod rules;
pub mod site;
pub mod sort;
pub mod subst;

pub use check::{Kind, Report, check_file, under_assumptions};
pub use site::{Refusal, Site};
