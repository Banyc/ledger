//! `well_ordering`: the one axiom, checked in `rules/order.rs`.

use crate::sort::Sort;

pub fn sorts() -> Vec<Sort> {
    vec![Sort::Set(Box::new(Sort::Int))]
}
