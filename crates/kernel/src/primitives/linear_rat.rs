//! `rat_arith`: `Rat` constraints over the exact scalar in `rational.rs`, and a `Complex` equality
//! read as its two rational coordinates (`rules/arithmetic.rs`).

use crate::sort::Sort;

pub fn sorts() -> Vec<Sort> {
    vec![Sort::Rat, Sort::Complex]
}
