//! `arith`: `Int` constraints, decided by the solver in `linear.rs` over `i64` (`arith.rs`).

use crate::sort::Sort;

pub fn sorts() -> Vec<Sort> {
    vec![Sort::Int]
}
