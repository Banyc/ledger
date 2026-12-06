//! The index-reading former's two laws: its length at a non-negative count, and the entry it reads
//! at an index inside that count. The pinned `powSeq` is `List.ofFn` over the fold, so each law is
//! the theorem of that name, and `(by simp)` is the universe membership each set argument owes.

use ast::Term;

/// The five arguments of the index-reading former a step's equation names, and the index its read
/// law states: one shape, so the two laws read the sequence the same way.
pub(super) struct Powered {
    pub carrier: Term,
    pub op: Term,
    pub identity: Term,
    pub head: Term,
    pub count: Term,
    pub index: Option<Term>,
}

/// The membership each of the four set arguments owes to the pinned law: a subset of one power set
/// is in the next, so `simp` closes it wherever Lean reads it.
const UNIVERSE: &str = "(by simp)";

pub(super) fn powers_length(
    carrier: &str,
    op: &str,
    identity: &str,
    head: &str,
    count: &str,
    guard: &str,
) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.PowSeq_length {carrier} {UNIVERSE} {op} {UNIVERSE} {identity} \
         {UNIVERSE} {head} {UNIVERSE} {count} (Set.mem_univ {count}) {guard}"
    )]
}

pub(super) fn powers_nth(
    carrier: &str,
    op: &str,
    identity: &str,
    head: &str,
    count: &str,
    index: &str,
    guard: &str,
) -> Vec<String> {
    vec![format!(
        "exact Test.Seq.PowSeq_nth {carrier} {UNIVERSE} {op} {UNIVERSE} {identity} \
         {UNIVERSE} {head} {UNIVERSE} {count} (Set.mem_univ {count}) {index} {guard}"
    )]
}
