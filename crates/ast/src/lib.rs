//! The wire language: what a `.ledger` source says, before anything is sorted or checked. A name
//! is a `String`; a step's number is the number the file wrote. The kernel is the only reader that
//! validates, so a node here may describe an ill-sorted statement.

pub mod alias;
pub mod decl;
pub mod formula;
pub mod numeral;
pub mod sort;
pub mod term;

#[cfg(test)]
mod tests;

pub use decl::{
    Argument, Arm, Body, Carrier, Clause, Clauses, Constructor, Data, Decl, Decreasing, Def,
    Equation, Field, FoldShape, Function, Given, IndexConstraint, IndexParam, IndexResolution,
    Justification, Lemma, LemmaBody, Measure, Opaque, Param, Path, Predicate, PrimitiveId, Proof,
    Quotient, QuotientCanon, QuotientObligation, Recursion, Ref, Relation, RelationClause,
    RelationDecrease, Rule, SortAlias, SortName, Source, Start, Step, Supplied, Symbol, Value,
    constructor_field_vars, constructor_fresh_vars, materialize_data, normalize_indexed, render,
    resolve_multi_constraints, supplied,
};
pub use decl::{NONPOSITIVE, SUCCESSOR};
pub use decl::{POWER, SEQUENCE};
pub use formula::{Atom, Bind, Formula};
pub use term::{FBind, FoldBind, FormulaLet, MatchArm, Ratio, TBind, Term, TermLet};

/// An identifier as written. Interning is a parser concern, not a wire-format one.
pub type Name = String;
