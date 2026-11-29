//! The trusted base: the two oracles and the one axiom the rule list relies on, named once.

mod linear_int;
mod linear_rat;
mod well_ordering;

use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter};

use ast::{Justification, PrimitiveId, Proof, Rule};

use crate::sort::Sort;

/// What a primitive is. A `decision` can be wrong by being incomplete, an `axiom` cannot be wrong
/// by being silent, and the two are trusted differently.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Decision,
    Axiom,
}

impl Display for Kind {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Decision => write!(f, "decision"),
            Kind::Axiom => write!(f, "axiom"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primitive {
    /// Every integer constraint the premises' limits entail follows.
    Arith,
    /// Every rational constraint the premise limits entail follows, coordinates for `Complex`.
    RatArith,
    /// A set inside `Z>=0` that has an element has a least one.
    WellOrdering,
}

impl Primitive {
    /// Every primitive, in id order, which is the order the verb prints.
    pub const ALL: [Primitive; 3] = [
        Primitive::Arith,
        Primitive::RatArith,
        Primitive::WellOrdering,
    ];

    /// The one rule that reads this primitive.
    pub fn rule(self) -> Rule {
        match self {
            Primitive::Arith => Rule::Arith,
            Primitive::RatArith => Rule::RatArith,
            Primitive::WellOrdering => Rule::WellOrdering,
        }
    }

    /// The primitive's id: the rule's own spelling, so the two are never spelled twice.
    pub fn id(self) -> PrimitiveId {
        self.rule()
            .primitive()
            .expect("a primitive is the rule that reads it")
    }

    pub fn kind(self) -> Kind {
        match self {
            Primitive::Arith | Primitive::RatArith => Kind::Decision,
            Primitive::WellOrdering => Kind::Axiom,
        }
    }

    /// The sorts the primitive reads, which is what `well_sorted` must have settled first.
    pub fn sorts(self) -> Vec<Sort> {
        match self {
            Primitive::Arith => linear_int::sorts(),
            Primitive::RatArith => linear_rat::sorts(),
            Primitive::WellOrdering => well_ordering::sorts(),
        }
    }
}

/// The primitives the proof's own steps read, in id order: a citation's trust is its own lemma's.
pub fn read_by(proof: &Proof) -> BTreeSet<PrimitiveId> {
    let mut read = BTreeSet::new();
    collect(proof, &mut read);
    read
}

fn collect(proof: &Proof, read: &mut BTreeSet<PrimitiveId>) {
    for step in &proof.steps {
        match &step.justification {
            Justification::Rule { rule, .. } | Justification::Block { rule, .. } => {
                read.extend(rule.primitive());
            }
            Justification::Cite { .. } => {}
        }
        if let Justification::Block { blocks, .. } = &step.justification {
            for block in blocks {
                collect(block, read);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use ast::Rule;

    use super::Primitive;

    #[test]
    fn every_primitive_a_rule_reads_is_registered() {
        let read: BTreeSet<_> = Rule::ALL
            .iter()
            .filter_map(|rule| rule.primitive())
            .collect();
        let registered: BTreeSet<_> = Primitive::ALL
            .iter()
            .map(|primitive| primitive.id())
            .collect();
        assert_eq!(read, registered);
    }

    #[test]
    fn no_primitive_is_read_by_two_rules() {
        let readers = Rule::ALL.iter().filter_map(|rule| rule.primitive()).count();
        assert_eq!(readers, Primitive::ALL.len());
    }
}
