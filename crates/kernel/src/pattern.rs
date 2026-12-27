//! Nested field patterns of a match arm: their meaning as terms, the binders they introduce, their
//! validation against the field sorts, and the pattern matrix that decides exhaustiveness and
//! overlap over the clauses of each sort.

use std::collections::BTreeMap;

use ast::decl::Pattern;
use ast::{Clauses, Name, SortName, Term};

use crate::datatype::Datatypes;

/// The outcome of matching one pattern against a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Matched {
    Yes,
    No,
    /// The value is not built by a constructor at some nested position, so the pattern cannot be
    /// decided without reducing the value further.
    Unknown,
}

/// The clauses a field sort names, when it has any a pattern can name: a declared sort's, the
/// sequence's, the product's or the integer's.
pub fn clauses_of(datatypes: &Datatypes, sort: &SortName) -> Option<Clauses> {
    match sort {
        SortName::Applied(name, arguments) => datatypes
            .sort(name)
            .map(|declaration| Clauses::declared(&crate::datatype::at(declaration, arguments))),
        _ => datatypes.clauses(sort),
    }
}

fn wrong_sort(name: &str, sort: &SortName) -> String {
    format!(
        "{name} is no constructor of {sort}, and a constructor pattern at {sort} is written for one"
    )
}

/// Validate one field pattern against the sort the field carries, recursively.
pub fn validate_pattern(
    datatypes: &Datatypes,
    sort: &SortName,
    pattern: &Pattern,
) -> Result<(), String> {
    match pattern {
        Pattern::Wild | Pattern::Name(_) => Ok(()),
        Pattern::Ctor(name, fields) => {
            let Some(clauses) = clauses_of(datatypes, sort) else {
                return Err(wrong_sort(name, sort));
            };
            let Some(index) = clauses.position(name) else {
                return Err(wrong_sort(name, sort));
            };
            let clause = clauses.clause(index);
            if clause.fields.len() != fields.len() {
                return Err(format!(
                    "{name} carries {} field(s), and this pattern writes {}",
                    clause.fields.len(),
                    fields.len()
                ));
            }
            for (field, written) in fields.iter().zip(&clause.fields) {
                validate_pattern(datatypes, &written.sort, field)?;
            }
            Ok(())
        }
    }
}

/// Validate one arm's top-level field patterns against the clause of its constructor.
pub fn validate_arm(
    datatypes: &Datatypes,
    clauses: &Clauses,
    constructor: &str,
    fields: &[Pattern],
) -> Result<usize, String> {
    let Some(index) = clauses.position(constructor) else {
        return Err(format!(
            "{constructor} is no constructor of {}, and an arm is written for one",
            clauses.name()
        ));
    };
    let clause = clauses.clause(index);
    if clause.fields.len() != fields.len() {
        return Err(format!(
            "{constructor} carries {} field(s), and this arm binds {}",
            clause.fields.len(),
            fields.len()
        ));
    }
    for (written, field) in fields.iter().zip(&clause.fields) {
        validate_pattern(datatypes, &field.sort, written)?;
    }
    Ok(index)
}

/// The term a field pattern stands for, with each binder read as the variable of its name.
pub fn term_with_sort(
    datatypes: &Datatypes,
    sort: &SortName,
    pattern: &Pattern,
) -> Result<Term, String> {
    match pattern {
        Pattern::Wild => Ok(Term::Var("_".to_owned())),
        Pattern::Name(name) => Ok(Term::Var(name.clone())),
        Pattern::Ctor(name, _) => {
            let clauses = clauses_of(datatypes, sort).ok_or_else(|| wrong_sort(name, sort))?;
            term(datatypes, &clauses, pattern)
        }
    }
}

/// The term a pattern stands for under the clauses of its own sort.
pub fn term(datatypes: &Datatypes, clauses: &Clauses, pattern: &Pattern) -> Result<Term, String> {
    match pattern {
        Pattern::Wild => Ok(Term::Var("_".to_owned())),
        Pattern::Name(name) => Ok(Term::Var(name.clone())),
        Pattern::Ctor(name, fields) => {
            let Some(index) = clauses.position(name) else {
                return Err(format!(
                    "{name} is no constructor of {}, and a pattern is written for one",
                    clauses.name()
                ));
            };
            let clause = clauses.clause(index);
            let mut terms = Vec::with_capacity(fields.len());
            for (written, field) in fields.iter().zip(&clause.fields) {
                terms.push(term_with_sort(datatypes, &field.sort, written)?);
            }
            Ok(clauses.applied(index, terms))
        }
    }
}

/// The term an arm's whole pattern writes: its constructor applied to the field-pattern terms.
pub fn arm_term(
    datatypes: &Datatypes,
    clauses: &Clauses,
    constructor: &str,
    fields: &[Pattern],
) -> Result<Term, String> {
    let Some(index) = clauses.position(constructor) else {
        return Err(format!(
            "{constructor} is no constructor of {}, and an arm is written for one",
            clauses.name()
        ));
    };
    let clause = clauses.clause(index);
    let mut terms = Vec::with_capacity(fields.len());
    for (written, field) in fields.iter().zip(&clause.fields) {
        terms.push(term_with_sort(datatypes, &field.sort, written)?);
    }
    Ok(clauses.applied(index, terms))
}

fn bindings_in(
    datatypes: &Datatypes,
    sort: &SortName,
    pattern: &Pattern,
    into: &mut Vec<(Name, SortName)>,
) -> Result<(), String> {
    match pattern {
        Pattern::Wild => Ok(()),
        Pattern::Name(name) => {
            into.push((name.clone(), sort.clone()));
            Ok(())
        }
        Pattern::Ctor(name, fields) => {
            let Some(clauses) = clauses_of(datatypes, sort) else {
                return Err(wrong_sort(name, sort));
            };
            let Some(index) = clauses.position(name) else {
                return Err(wrong_sort(name, sort));
            };
            let clause = clauses.clause(index);
            for (written, field) in fields.iter().zip(&clause.fields) {
                bindings_in(datatypes, &field.sort, written, into)?;
            }
            Ok(())
        }
    }
}

/// Every leaf binder of an arm's field patterns with the sort it binds, left to right.
pub fn bindings_of_arm(
    datatypes: &Datatypes,
    clauses: &Clauses,
    constructor: &str,
    fields: &[Pattern],
) -> Result<Vec<(Name, SortName)>, String> {
    let Some(index) = clauses.position(constructor) else {
        return Err(format!(
            "{constructor} is no constructor of {}, and an arm is written for one",
            clauses.name()
        ));
    };
    let clause = clauses.clause(index);
    let mut into = Vec::new();
    for (written, field) in fields.iter().zip(&clause.fields) {
        bindings_in(datatypes, &field.sort, written, &mut into)?;
    }
    Ok(into)
}

/// The leaf values a pattern matches, left to right, written into `out`. `No` when the value is
/// another constructor at some position, `Unknown` when it is no constructor at a nested position.
pub fn match_values(
    datatypes: &Datatypes,
    clauses: &Clauses,
    pattern: &Pattern,
    value: &Term,
    out: &mut Vec<Term>,
) -> Matched {
    match pattern {
        Pattern::Wild => Matched::Yes,
        Pattern::Name(_) => {
            out.push(value.clone());
            Matched::Yes
        }
        Pattern::Ctor(name, fields) => {
            let Some(index) = clauses.position(name) else {
                return Matched::No;
            };
            let clause = clauses.clause(index);
            let Some((value_index, values)) = clauses.of_term(value) else {
                return Matched::Unknown;
            };
            if value_index != index {
                return Matched::No;
            }
            if values.len() != fields.len() {
                return Matched::No;
            }
            for (subpattern, (value, field)) in fields.iter().zip(values.iter().zip(&clause.fields))
            {
                match subpattern {
                    Pattern::Wild => {}
                    Pattern::Name(_) => out.push(value.clone()),
                    Pattern::Ctor(..) => {
                        let Some(subclauses) = clauses_of(datatypes, &field.sort) else {
                            return Matched::Unknown;
                        };
                        match match_values(datatypes, &subclauses, subpattern, value, out) {
                            Matched::Yes => {}
                            Matched::No => return Matched::No,
                            Matched::Unknown => return Matched::Unknown,
                        }
                    }
                }
            }
            Matched::Yes
        }
    }
}

/// Match all top-level field patterns of an arm against an outer clause's fields, collecting the
/// leaf values in the order of the arm's flat binders.
pub fn match_arm_values(
    datatypes: &Datatypes,
    clauses: &Clauses,
    constructor: &str,
    fields: &[Pattern],
    values: &[Term],
) -> (Matched, Vec<Term>) {
    let Some(index) = clauses.position(constructor) else {
        return (Matched::No, Vec::new());
    };
    let clause = clauses.clause(index);
    if clause.fields.len() != fields.len() || values.len() != fields.len() {
        return (Matched::No, Vec::new());
    }
    let mut out = Vec::new();
    for ((pattern, field), value) in fields.iter().zip(&clause.fields).zip(values.iter()) {
        let Some(subclauses) = clauses_of(datatypes, &field.sort) else {
            if matches!(pattern, Pattern::Name(_)) {
                out.push(value.clone());
                continue;
            }
            if matches!(pattern, Pattern::Wild) {
                continue;
            }
            return (Matched::Unknown, Vec::new());
        };
        match match_values(datatypes, &subclauses, pattern, value, &mut out) {
            Matched::Yes => {}
            Matched::No => return (Matched::No, Vec::new()),
            Matched::Unknown => return (Matched::Unknown, Vec::new()),
        }
    }
    (Matched::Yes, out)
}

/// The shape of an arm as the coverage checker reads it.
pub struct ArmShape<'a> {
    pub constructor: &'a str,
    pub fields: &'a [Pattern],
}

/// Why an arm set is not a total disjoint case split.
pub enum ArmError {
    /// A refusal whose message is already fixed.
    Refused(String),
    /// A witness no arm covers; a flat arm set keeps the older arm-count refusal.
    Missing {
        witness: String,
        flat: bool,
        arms: usize,
    },
}

fn arm_text(constructor: &str, fields: &[Pattern]) -> String {
    if fields.is_empty() {
        constructor.to_owned()
    } else {
        format!("{constructor}({})", Pattern::fields_text(fields))
    }
}

fn pattern_overlap(
    datatypes: &Datatypes,
    sort: &SortName,
    left: &Pattern,
    right: &Pattern,
) -> bool {
    match (left, right) {
        (Pattern::Wild | Pattern::Name(_), _) | (_, Pattern::Wild | Pattern::Name(_)) => true,
        (Pattern::Ctor(a, af), Pattern::Ctor(b, bf)) => {
            if a != b {
                return false;
            }
            let Some(clauses) = clauses_of(datatypes, sort) else {
                return false;
            };
            let Some(index) = clauses.position(a) else {
                return false;
            };
            let clause = clauses.clause(index);
            af.iter()
                .zip(bf)
                .zip(&clause.fields)
                .all(|((left, right), field)| pattern_overlap(datatypes, &field.sort, left, right))
        }
    }
}

fn arms_overlap(
    datatypes: &Datatypes,
    clauses: &Clauses,
    left: &ArmShape<'_>,
    right: &ArmShape<'_>,
) -> bool {
    if left.constructor != right.constructor {
        return false;
    }
    let Some(index) = clauses.position(left.constructor) else {
        return false;
    };
    let clause = clauses.clause(index);
    left.fields
        .iter()
        .zip(right.fields)
        .zip(&clause.fields)
        .all(|((left, right), field)| pattern_overlap(datatypes, &field.sort, left, right))
}

fn missing_columns(
    datatypes: &Datatypes,
    columns: &[Option<Clauses>],
    rows: &[Vec<Pattern>],
) -> Option<Vec<Pattern>> {
    if columns.is_empty() {
        return if rows.is_empty() {
            Some(Vec::new())
        } else {
            None
        };
    }
    if rows.is_empty() {
        return Some(vec![Pattern::Wild; columns.len()]);
    }
    let first = &columns[0];
    let all_binders = rows
        .iter()
        .all(|row| matches!(row.first(), Some(Pattern::Wild | Pattern::Name(_)) | None));
    if all_binders || first.is_none() {
        let tails: Vec<Vec<Pattern>> = rows.iter().map(|row| row[1..].to_vec()).collect();
        let witness = missing_columns(datatypes, &columns[1..], &tails)?;
        let mut out = vec![Pattern::Wild];
        out.extend(witness);
        return Some(out);
    }
    let clauses = first.as_ref()?;
    for index in 0..clauses.count() {
        let clause = clauses.clause(index);
        let arity = clause.fields.len();
        let mut specialized = Vec::new();
        for row in rows {
            let Some(first_pattern) = row.first() else {
                continue;
            };
            let head = match first_pattern {
                Pattern::Wild | Pattern::Name(_) => vec![Pattern::Wild; arity],
                Pattern::Ctor(name, fields) if clauses.position(name) == Some(index) => {
                    fields.clone()
                }
                Pattern::Ctor(..) => continue,
            };
            let mut next = head;
            next.extend(row[1..].iter().cloned());
            specialized.push(next);
        }
        let mut sub_columns: Vec<Option<Clauses>> = clause
            .fields
            .iter()
            .map(|field| clauses_of(datatypes, &field.sort))
            .collect();
        sub_columns.extend(columns[1..].iter().cloned());
        if let Some(mut witness) = missing_columns(datatypes, &sub_columns, &specialized) {
            let field_witness: Vec<Pattern> = witness.drain(..arity).collect();
            let mut out = vec![Pattern::Ctor(clause.name.clone(), field_witness)];
            out.extend(witness);
            return Some(out);
        }
    }
    None
}

/// Validate every arm, refuse overlapping arms, and find whether some value is uncovered.
pub fn check_arms(
    datatypes: &Datatypes,
    clauses: &Clauses,
    arms: &[ArmShape<'_>],
) -> Result<(), ArmError> {
    // The old duplicate message is kept for a nullary constructor written twice: a nullary
    // constructor is one arm, and no pattern splits it.
    let mut seen = BTreeMap::new();
    for arm in arms {
        let Some(index) = clauses.position(arm.constructor) else {
            return Err(ArmError::Refused(format!(
                "{} is no constructor of {}, and an arm is written for one",
                arm.constructor,
                clauses.name()
            )));
        };
        if let Some(previous) = seen.insert(arm.constructor, index)
            && previous == index
            && clauses.clause(index).fields.is_empty()
        {
            return Err(ArmError::Refused(format!(
                "{} is written twice, and one constructor of {} is one arm",
                arm.constructor,
                clauses.name()
            )));
        }
        validate_arm(datatypes, clauses, arm.constructor, arm.fields).map_err(ArmError::Refused)?;
    }
    for (position, left) in arms.iter().enumerate() {
        for right in &arms[position + 1..] {
            if arms_overlap(datatypes, clauses, left, right) {
                return Err(ArmError::Refused(format!(
                    "match on {} has overlapping patterns: {} and {}",
                    clauses.name(),
                    arm_text(left.constructor, left.fields),
                    arm_text(right.constructor, right.fields)
                )));
            }
        }
    }
    let flat = arms
        .iter()
        .all(|arm| arm.fields.iter().all(Pattern::is_flat));
    let rows: Vec<Vec<Pattern>> = arms
        .iter()
        .map(|arm| {
            vec![Pattern::Ctor(
                arm.constructor.to_owned(),
                arm.fields.to_vec(),
            )]
        })
        .collect();
    let columns = vec![Some(clauses.clone())];
    if let Some(witness) = missing_columns(datatypes, &columns, &rows) {
        let text = witness
            .first()
            .map(Pattern::text)
            .unwrap_or_else(|| "_".to_owned());
        return Err(ArmError::Missing {
            witness: text,
            flat,
            arms: arms.len(),
        });
    }
    Ok(())
}
