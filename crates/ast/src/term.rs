use std::cmp::Ordering;
use std::fmt::{self, Display, Formatter};

use crate::Name;
use crate::decl::{Pattern, SortName};
use crate::formula::{Atom, Bind, Formula};

/// A rational literal: `num/den`, reduced, with a positive denominator. The one form a `Rat`
/// constant takes, so `2/4` and `1/2` are the same term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ratio {
    num: i128,
    den: i128,
}

impl Ratio {
    pub const ZERO: Ratio = Ratio { num: 0, den: 1 };
    pub const ONE: Ratio = Ratio { num: 1, den: 1 };

    /// The literal `num/den`, reduced, or `None` when the denominator is zero.
    pub fn new(num: i128, den: i128) -> Option<Ratio> {
        if den == 0 {
            return None;
        }
        let sign = if den < 0 { -1 } else { 1 };
        let (num, den) = (num.checked_mul(sign)?, den.checked_mul(sign)?);
        let divisor = gcd(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Some(Ratio {
            num: num / divisor,
            den: den / divisor,
        })
    }

    /// An `Int` as the `Rat` it embeds to: the tower's one conversion from a numeral.
    pub fn integer(value: i64) -> Ratio {
        Ratio::new(i128::from(value), 1).expect("a denominator of one is never zero")
    }

    pub fn num(&self) -> i128 {
        self.num
    }

    pub fn den(&self) -> i128 {
        self.den
    }
}

fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        let next = left % right;
        left = right;
        right = next;
    }
    left.max(1)
}

impl Ord for Ratio {
    fn cmp(&self, other: &Ratio) -> Ordering {
        compare(self.num, self.den, other.num, other.den)
    }
}

impl PartialOrd for Ratio {
    fn partial_cmp(&self, other: &Ratio) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Compare `left_num/left_den` and `right_num/right_den` without ever multiplying them together,
/// so no comparison can overflow.
fn compare(left_num: i128, left_den: i128, right_num: i128, right_den: i128) -> Ordering {
    let (left_whole, left_rest) = (left_num.div_euclid(left_den), left_num.rem_euclid(left_den));
    let (right_whole, right_rest) = (
        right_num.div_euclid(right_den),
        right_num.rem_euclid(right_den),
    );
    if left_whole != right_whole {
        return left_whole.cmp(&right_whole);
    }
    match (left_rest, right_rest) {
        (0, 0) => Ordering::Equal,
        (0, _) => Ordering::Less,
        (_, 0) => Ordering::Greater,
        _ => compare(left_den, left_rest, right_den, right_rest).reverse(),
    }
}

impl Display for Ratio {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Var(Name),
    Call(Name, Vec<Term>),
    Apply(Name, Vec<Term>),
    Int(i64),
    Rat(Ratio),
    Imag(Ratio),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    /// The number sets, `Any`, and a declared opaque sort's set constant, named as its sort is.
    Ints,
    Rats,
    Reals,
    Complexes,
    Any,
    Opaque(Name),
    Empty,
    Comprehend(Box<Bind>),
    Union(Box<Term>, Box<Term>),
    Inter(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Power(Box<Term>),
    /// `Set(w)`: the universe of `w`'s element sort, as a comprehension's base.
    Universe(Box<Term>),
    SUnion(Box<Term>),
    PairSet(Box<Term>, Box<Term>),
    Pair(Box<Term>, Box<Term>),
    Seq(Box<SortName>),
    Nil,
    Cons(Box<Term>, Box<Term>),
    Product(Box<Term>),
    Length(Box<Term>),
    Nth(Box<Term>, Box<Term>, Box<Term>),
    Append(Box<Term>, Box<Term>),
    Repeat(Box<Term>, Box<Term>),
    Gfold(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    Powers(Box<Term>, Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    OfFn(Box<Term>, Box<TBind>),
    Filter(Box<Term>, Box<FBind>),
    The(Box<FBind>, Box<Term>),
    /// `cond(c, a, b)` is `a` where `c` holds and `b` where it does not; its two laws are its reading.
    Cond(Box<Formula>, Box<Term>, Box<Term>),
    Fold(Box<Term>, Box<Term>, Box<FoldBind>),
    Match(Box<Term>, Vec<MatchArm>),
    Let(Box<TermLet>),
    Absurd,
}

/// A term's local abbreviation: the pattern's binders stand for the fields of `value` in `body`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TermLet {
    pub pattern: Pattern,
    pub value: Box<Term>,
    pub body: Box<Term>,
}

/// A formula's local abbreviation: the pattern's binders stand for the fields of `value` in `body`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FormulaLet {
    pub pattern: Pattern,
    pub value: Box<Term>,
    pub body: Box<Formula>,
}

impl Pattern {
    /// The term reading one binder of an irrefutable pattern out of `value`: a name binder is
    /// `value` itself, and a constructor pattern reads the binder through one `match`.
    pub fn binder_term(&self, value: &Term, binder: &Name) -> Option<Term> {
        match self {
            Pattern::Wild => None,
            Pattern::Name(name) => (name == binder).then(|| value.clone()),
            Pattern::Ctor(constructor, fields) => Some(Term::Match(
                value.clone().boxed(),
                vec![MatchArm {
                    constructor: constructor.clone(),
                    patterns: fields.clone(),
                    binders: self.binders(),
                    term: Term::Var(binder.clone()).boxed(),
                }],
            )),
        }
    }
}

/// One arm of a `match` term: the constructor it is written for, one field pattern per field of
/// that constructor in the declaration's order, the flat leaf binders the patterns introduce, and
/// the term the arm yields.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MatchArm {
    pub constructor: Name,
    pub patterns: Vec<Pattern>,
    pub binders: Vec<Name>,
    pub term: Box<Term>,
}

impl MatchArm {
    pub fn new(constructor: Name, patterns: Vec<Pattern>, term: Box<Term>) -> MatchArm {
        let binders = Pattern::field_binders(&patterns);
        MatchArm {
            constructor,
            patterns,
            binders,
            term,
        }
    }

    /// The arm with `name` renamed to `to`, skipping a binder that shadows `name` and one that is
    /// `to` itself, as a comprehension's binder does.
    pub(crate) fn rename(&self, name: &str, to: &Name) -> MatchArm {
        if self
            .binders
            .iter()
            .any(|binder| binder == name || binder == to)
        {
            self.clone()
        } else {
            MatchArm {
                constructor: self.constructor.clone(),
                patterns: self
                    .patterns
                    .iter()
                    .map(|pattern| pattern.rename(name, to))
                    .collect(),
                binders: self
                    .binders
                    .iter()
                    .map(|binder| {
                        if binder == name {
                            to.clone()
                        } else {
                            binder.clone()
                        }
                    })
                    .collect(),
                term: self.term.rename(name, to).boxed(),
            }
        }
    }
}

/// A term body over the index `var`: the entry `of_fn` reads at that index. The only term binder, so
/// every walk that renames one name to another, or substitutes a term for a free one, binds here.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TBind {
    pub var: Name,
    pub body: Box<Term>,
}

/// A formula body over the entry `var`: the entries of a sequence a `filter` keeps. The second term
/// binder, so every walk that renames one name to another, or substitutes a term for a free one,
/// binds here as a comprehension's binder does.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FBind {
    pub var: Name,
    pub body: Box<Formula>,
}

/// A fold's step body over its entry `entry` and its accumulator `acc`: the term a container's step
/// constructor combines its payload and the tail's fold as.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FoldBind {
    pub entry: Name,
    pub acc: Name,
    pub body: Box<Term>,
}

impl FoldBind {
    /// The body with `name` renamed to `to`, skipping a binder that shadows `name` and one that is
    /// `to` itself, as a comprehension's binder does.
    pub(crate) fn rename(&self, name: &str, to: &Name) -> FoldBind {
        if self.entry == name || self.acc == name || self.entry == *to || self.acc == *to {
            FoldBind {
                entry: self.entry.clone(),
                acc: self.acc.clone(),
                body: self.body.clone(),
            }
        } else {
            FoldBind {
                entry: self.entry.clone(),
                acc: self.acc.clone(),
                body: self.body.rename(name, to).boxed(),
            }
        }
    }
}

/// The name a description's uniqueness binder carries, under the name the description binds. `#` is
/// in no surface identifier and no invented name, so it captures nothing.
pub fn uniqueness(var: &str) -> Name {
    format!("{var}#the")
}

impl FBind {
    /// The statement a description's premise carries: the formula holds at one value of `set` and
    /// at no other. What `the_intro` reads, and the condition its emission tests.
    pub fn described(&self, set: &Term) -> Formula {
        let other = uniqueness(&self.var);
        let elsewhere = self.body.rename(&self.var, &other);
        let unique = Formula::All(Bind {
            var: other.clone(),
            set: set.clone(),
            body: Formula::Imply(
                elsewhere.boxed(),
                Formula::Atom(Atom::Eq(Term::Var(other), Term::Var(self.var.clone()))).boxed(),
            )
            .boxed(),
        });
        Formula::Some(Bind {
            var: self.var.clone(),
            set: set.clone(),
            body: Formula::And(self.body.clone(), unique.boxed()).boxed(),
        })
    }

    /// The body with `name` renamed to `to`, skipping a binder that shadows `name` and one that is
    /// `to` itself, as a comprehension's binder does.
    pub(crate) fn rename(&self, name: &str, to: &Name) -> FBind {
        if self.var == name || self.var == *to {
            FBind {
                var: self.var.clone(),
                body: self.body.clone(),
            }
        } else {
            FBind {
                var: self.var.clone(),
                body: self.body.rename(name, to).boxed(),
            }
        }
    }
}

impl TBind {
    /// The body with `name` renamed to `to`, skipping a binder that shadows `name` and one that is
    /// `to` itself, as a comprehension's binder does.
    pub(crate) fn rename(&self, name: &str, to: &Name) -> TBind {
        if self.var == name || self.var == *to {
            TBind {
                var: self.var.clone(),
                body: self.body.clone(),
            }
        } else {
            TBind {
                var: self.var.clone(),
                body: self.body.rename(name, to).boxed(),
            }
        }
    }
}

impl Term {
    /// A boxed copy, for the constructors that hold their operands.
    pub fn boxed(self) -> Box<Term> {
        Box::new(self)
    }

    /// The term with the free variable `name` renamed to `to`, skipping both a binder named
    /// `name` (it shadows the occurrence) and a binder named `to` (it would capture it). A
    /// comprehension's binder is a binder.
    pub fn rename(&self, name: &str, to: &Name) -> Term {
        match self {
            Term::Var(held) if held == name => Term::Var(to.clone()),
            Term::Var(held) => Term::Var(held.clone()),
            Term::Call(called, args) => Term::Call(
                called.clone(),
                args.iter().map(|arg| arg.rename(name, to)).collect(),
            ),
            Term::Apply(called, args) => Term::Apply(
                called.clone(),
                args.iter().map(|arg| arg.rename(name, to)).collect(),
            ),
            Term::Int(value) => Term::Int(*value),
            Term::Rat(value) => Term::Rat(*value),
            Term::Imag(value) => Term::Imag(*value),
            Term::Ints => Term::Ints,
            Term::Rats => Term::Rats,
            Term::Reals => Term::Reals,
            Term::Complexes => Term::Complexes,
            Term::Any => Term::Any,
            Term::Opaque(name) => Term::Opaque(name.clone()),
            Term::Empty => Term::Empty,
            Term::Add(left, right) => Term::Add(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Mul(left, right) => Term::Mul(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Sub(left, right) => Term::Sub(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Union(left, right) => Term::Union(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Inter(left, right) => Term::Inter(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Power(inner) => Term::Power(inner.rename(name, to).boxed()),
            Term::Universe(inner) => Term::Universe(inner.rename(name, to).boxed()),
            Term::SUnion(inner) => Term::SUnion(inner.rename(name, to).boxed()),
            Term::PairSet(left, right) => Term::PairSet(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Pair(left, right) => Term::Pair(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Comprehend(bind) => Term::Comprehend(Box::new(bind.rename(name, to))),
            Term::Seq(sort) => Term::Seq(sort.clone()),
            Term::Nil => Term::Nil,
            Term::Cons(head, tail) => {
                Term::Cons(head.rename(name, to).boxed(), tail.rename(name, to).boxed())
            }
            Term::Product(inner) => Term::Product(inner.rename(name, to).boxed()),
            Term::Length(inner) => Term::Length(inner.rename(name, to).boxed()),
            Term::Nth(list, index, fallback) => Term::Nth(
                list.rename(name, to).boxed(),
                index.rename(name, to).boxed(),
                fallback.rename(name, to).boxed(),
            ),
            Term::Append(left, right) => Term::Append(
                left.rename(name, to).boxed(),
                right.rename(name, to).boxed(),
            ),
            Term::Repeat(head, count) => Term::Repeat(
                head.rename(name, to).boxed(),
                count.rename(name, to).boxed(),
            ),
            Term::Gfold(carrier, op, identity, sequence) => Term::Gfold(
                carrier.rename(name, to).boxed(),
                op.rename(name, to).boxed(),
                identity.rename(name, to).boxed(),
                sequence.rename(name, to).boxed(),
            ),
            Term::Powers(carrier, op, identity, head, count) => Term::Powers(
                carrier.rename(name, to).boxed(),
                op.rename(name, to).boxed(),
                identity.rename(name, to).boxed(),
                head.rename(name, to).boxed(),
                count.rename(name, to).boxed(),
            ),
            Term::OfFn(count, index) => Term::OfFn(
                count.rename(name, to).boxed(),
                Box::new(index.rename(name, to)),
            ),
            Term::Filter(sequence, entry) => Term::Filter(
                sequence.rename(name, to).boxed(),
                Box::new(entry.rename(name, to)),
            ),
            Term::The(described, fallback) => Term::The(
                Box::new(described.rename(name, to)),
                fallback.rename(name, to).boxed(),
            ),
            Term::Cond(condition, first, second) => Term::Cond(
                condition.rename(name, to).boxed(),
                first.rename(name, to).boxed(),
                second.rename(name, to).boxed(),
            ),
            Term::Fold(sequence, identity, bind) => Term::Fold(
                sequence.rename(name, to).boxed(),
                identity.rename(name, to).boxed(),
                Box::new(bind.rename(name, to)),
            ),
            Term::Match(scrutinee, arms) => Term::Match(
                scrutinee.rename(name, to).boxed(),
                arms.iter().map(|arm| arm.rename(name, to)).collect(),
            ),
            Term::Let(bind) => Term::Let(Box::new(TermLet {
                pattern: bind.pattern.clone(),
                value: bind.value.rename(name, to).boxed(),
                body: if bind.pattern.contains_binder(name) || bind.pattern.contains_binder(to) {
                    bind.body.clone()
                } else {
                    bind.body.rename(name, to).boxed()
                },
            })),
            Term::Absurd => Term::Absurd,
        }
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.text())
    }
}

impl Term {
    fn text(&self) -> String {
        match self {
            Term::Var(name) => name.clone(),
            Term::Call(name, args) | Term::Apply(name, args) => {
                let list: Vec<String> = args.iter().map(Term::to_string).collect();
                format!("{name}({})", list.join(", "))
            }
            Term::Int(value) => value.to_string(),
            Term::Rat(ratio) => ratio.to_string(),
            Term::Imag(ratio) => format!("{ratio} i"),
            Term::Add(lhs, rhs) => format!("{} + {}", binary(lhs), binary(rhs)),
            Term::Mul(lhs, rhs) => format!("{} * {}", atom(lhs), atom(rhs)),
            Term::Ints => "Z".to_owned(),
            Term::Rats => "Rat".to_owned(),
            Term::Reals => "Real".to_owned(),
            Term::Complexes => "Complex".to_owned(),
            Term::Any => "Any".to_owned(),
            Term::Opaque(name) => name.clone(),
            Term::Empty => "{}".to_owned(),
            Term::Comprehend(bind) => format!("{{{}}}", bind),
            Term::Union(lhs, rhs) => format!("{} | {}", binary(lhs), binary(rhs)),
            Term::Inter(lhs, rhs) => format!("{} & {}", binary(lhs), binary(rhs)),
            Term::Sub(lhs, rhs) => format!("{} - {}", binary(lhs), binary(rhs)),
            Term::Power(inner) => format!("power_set({})", atom(inner)),
            Term::Universe(inner) => format!("Set({})", inner.text()),
            Term::SUnion(inner) => format!("s_union({})", atom(inner)),
            Term::PairSet(left, right) => {
                format!("pair_set({}, {})", left.text(), right.text())
            }
            Term::Pair(left, right) => format!("pair({}, {})", left.text(), right.text()),
            Term::Seq(sort) => format!("Seq {sort}"),
            Term::Nil => "nil".to_owned(),
            Term::Cons(head, tail) => match list(self) {
                Some(items) => {
                    let items: Vec<String> = items.iter().map(|item| item.text()).collect();
                    format!("[{}]", items.join(", "))
                }
                None => format!("cons({}, {})", head.text(), tail.text()),
            },
            Term::Product(inner) => format!("product({})", inner.text()),
            Term::Length(inner) => format!("length({})", inner.text()),
            Term::Nth(list, index, fallback) => format!(
                "nth({}, {}, {})",
                list.text(),
                index.text(),
                fallback.text()
            ),
            Term::Append(left, right) => format!("append({}, {})", left.text(), right.text()),
            Term::Repeat(head, count) => format!("repeat({}, {})", head.text(), count.text()),
            Term::Gfold(carrier, op, identity, sequence) => format!(
                "gfold({}, {}, {}, {})",
                carrier.text(),
                op.text(),
                identity.text(),
                sequence.text()
            ),
            Term::Powers(carrier, op, identity, head, count) => format!(
                "powers({}, {}, {}, {}, {})",
                carrier.text(),
                op.text(),
                identity.text(),
                head.text(),
                count.text()
            ),
            Term::OfFn(count, index) => format!(
                "of_fn({}, {}, {})",
                count.text(),
                index.var,
                index.body.text()
            ),
            Term::Filter(sequence, entry) => {
                format!("filter({}, {}, {})", sequence.text(), entry.var, entry.body)
            }
            Term::The(described, fallback) => format!(
                "the({}, {}, {})",
                described.var,
                described.body,
                fallback.text()
            ),
            Term::Cond(condition, first, second) => {
                format!("cond({}, {}, {})", condition, first.text(), second.text())
            }
            Term::Fold(sequence, identity, bind) => format!(
                "fold({}, {}, {}, {}, {})",
                sequence.text(),
                identity.text(),
                bind.entry,
                bind.acc,
                bind.body.text()
            ),
            Term::Absurd => "absurd".to_owned(),
            Term::Let(bind) => format!(
                "let {} = {} in {}",
                bind.pattern.text(),
                bind.value.text(),
                bind.body.text()
            ),
            Term::Match(scrutinee, arms) => {
                let mut text = format!("match {} with", scrutinee.text());
                for arm in arms {
                    let yielded = if matches!(&*arm.term, Term::Match(..)) {
                        format!("({})", arm.term.text())
                    } else {
                        arm.term.text()
                    };
                    if arm.patterns.is_empty() {
                        text.push_str(&format!(" | {} => {yielded}", arm.constructor));
                    } else {
                        text.push_str(&format!(
                            " | {}({}) => {yielded}",
                            arm.constructor,
                            Pattern::fields_text(&arm.patterns)
                        ));
                    }
                }
                text
            }
        }
    }
}

/// The elements of a cons spine that ends in `nil`, so the printer writes it as a list literal.
fn list(term: &Term) -> Option<Vec<&Term>> {
    let mut items = Vec::new();
    let mut held = term;
    loop {
        match held {
            Term::Nil => return Some(items),
            Term::Cons(head, tail) => {
                items.push(head.as_ref());
                held = tail.as_ref();
            }
            _ => return None,
        }
    }
}

fn binary(term: &Term) -> String {
    match term {
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Power(_)
        | Term::Universe(_)
        | Term::SUnion(_)
        | Term::PairSet(..)
        | Term::Pair(..)
        | Term::Seq(_)
        | Term::Nil
        | Term::Cons(..)
        | Term::Product(_)
        | Term::Length(_)
        | Term::Nth(..)
        | Term::Append(..)
        | Term::Repeat(..)
        | Term::Gfold(..)
        | Term::Powers(..)
        | Term::OfFn(..)
        | Term::Filter(..)
        | Term::The(..)
        | Term::Cond(..)
        | Term::Fold(..)
        | Term::Call(..)
        | Term::Apply(..)
        | Term::Absurd => term.text(),
        Term::Add(..)
        | Term::Sub(..)
        | Term::Mul(..)
        | Term::Union(..)
        | Term::Inter(..)
        | Term::Comprehend(_)
        | Term::Match(..)
        | Term::Let(_) => format!("({})", term.text()),
    }
}

fn atom(term: &Term) -> String {
    match term {
        Term::Var(_)
        | Term::Int(_)
        | Term::Rat(_)
        | Term::Imag(_)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Comprehend(_)
        | Term::Power(_)
        | Term::Universe(_)
        | Term::SUnion(_)
        | Term::PairSet(..)
        | Term::Pair(..)
        | Term::Seq(_)
        | Term::Nil
        | Term::Cons(..)
        | Term::Product(_)
        | Term::Length(_)
        | Term::Nth(..)
        | Term::Append(..)
        | Term::Repeat(..)
        | Term::Gfold(..)
        | Term::Powers(..)
        | Term::OfFn(..)
        | Term::Filter(..)
        | Term::The(..)
        | Term::Cond(..)
        | Term::Fold(..)
        | Term::Match(..)
        | Term::Call(..)
        | Term::Apply(..)
        | Term::Absurd => term.text(),
        Term::Add(..)
        | Term::Sub(..)
        | Term::Mul(..)
        | Term::Union(..)
        | Term::Inter(..)
        | Term::Let(_) => {
            format!("({})", term.text())
        }
    }
}
