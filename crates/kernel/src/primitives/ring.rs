//! `ring`: polynomial constraints over `Int`, decided by the solver in `ring.rs`.

use crate::sort::Sort;

pub fn sorts() -> Vec<Sort> {
    vec![Sort::Int]
}
