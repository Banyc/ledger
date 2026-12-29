use ast::{
    Atom, Bind, FBind, FoldBind, Formula, FormulaLet, MatchArm, Ratio, TBind, Term, TermLet,
};
use winnow::combinator::{alt, delimited, opt};
use winnow::{ModalResult, Parser};

use crate::decl::sort_name;
use crate::lexeme::{ident, integer, keyword, qualified, ratio, refuse, symbol, word};
use ast::decl::Pattern;

/// A statement: `=>` is the loosest connective and right-associative.
pub fn formula(input: &mut &str) -> ModalResult<Formula> {
    formula_at(input, true)
}

/// A statement below the union level: `|` is a `match` arm's separator as well as the set union, so
/// a formula an arm yields writes a union in parentheses and this production stops before it.
pub fn formula_without_union(input: &mut &str) -> ModalResult<Formula> {
    formula_at(input, false)
}

fn formula_at(input: &mut &str, union: bool) -> ModalResult<Formula> {
    let lhs = disjunction(input, union)?;
    if symbol(input, "=>").is_err() {
        return Ok(lhs);
    }
    let rhs = formula_at(input, union)?;
    Ok(Formula::Imply(lhs.boxed(), rhs.boxed()))
}

fn conjunction(input: &mut &str, union: bool) -> ModalResult<Formula> {
    let mut lhs = unary(input, union)?;
    while symbol(input, "&&").is_ok() {
        let rhs = unary(input, union)?;
        lhs = Formula::And(lhs.boxed(), rhs.boxed());
    }
    Ok(lhs)
}

fn disjunction(input: &mut &str, union: bool) -> ModalResult<Formula> {
    let mut lhs = conjunction(input, union)?;
    while symbol(input, "||").is_ok() {
        let rhs = conjunction(input, union)?;
        lhs = Formula::Or(lhs.boxed(), rhs.boxed());
    }
    Ok(lhs)
}

fn unary(input: &mut &str, union: bool) -> ModalResult<Formula> {
    if symbol(input, "!").is_ok() {
        let inner = unary(input, union)?;
        return Ok(Formula::Not(inner.boxed()));
    }
    if keyword(input, "all").is_ok() {
        return Ok(Formula::All(bind(input, union)?));
    }
    if keyword(input, "some").is_ok() {
        return Ok(Formula::Some(bind(input, union)?));
    }
    if keyword(input, "let").is_ok() {
        let pattern = pattern(input)?;
        symbol(input, "=")?;
        let value = term_at(input, union)?;
        keyword(input, "in")?;
        let body = formula_at(input, union)?;
        return Ok(Formula::Let(Box::new(FormulaLet {
            pattern,
            value: value.boxed(),
            body: body.boxed(),
        })));
    }
    relation(input, union)
}

fn bind(input: &mut &str, union: bool) -> ModalResult<Bind> {
    let var = ident(input)?;
    keyword(input, "in")?;
    let set = term_at(input, union)?;
    symbol(input, ":")?;
    let body = formula_at(input, union)?;
    Ok(Bind {
        var,
        set,
        body: body.boxed(),
    })
}

/// A relationship over terms, or a call standing on its own. A call is written `P(t, ...)` and so is
/// a symbol's application, so one shape is read and the two are told apart where the name is known:
/// a relation makes a call an operand, and no relation leaves it the statement it is.
fn relation(input: &mut &str, union: bool) -> ModalResult<Formula> {
    if keyword(input, "false").is_ok() {
        return Ok(Formula::falsum());
    }
    let grouped = opt(delimited(
        |i: &mut &str| symbol(i, "("),
        |i: &mut &str| formula_at(i, union),
        |i: &mut &str| symbol(i, ")"),
    ))
    .parse_next(input)?;
    if let Some(inner) = grouped {
        return Ok(inner);
    }
    let lhs = term_at(input, union)?;
    let relation = opt(alt((
        |i: &mut &str| {
            symbol(i, "=")?;
            Ok(Atom::Eq(lhs.clone(), term_at(i, union)?))
        },
        |i: &mut &str| {
            symbol(i, "<")?;
            Ok(Atom::Lt(lhs.clone(), term_at(i, union)?))
        },
        |i: &mut &str| {
            keyword(i, "in")?;
            Ok(Atom::In(lhs.clone(), term_at(i, union)?))
        },
    )))
    .parse_next(input)?;
    match relation {
        Some(atom) => Ok(Formula::Atom(atom)),
        None => match lhs {
            Term::Var(name) => Ok(Formula::Atom(Atom::Call(name, Vec::new()))),
            Term::Call(name, arguments) => Ok(Formula::Atom(Atom::Call(name, arguments))),
            _ => refuse(),
        },
    }
}

/// `|`, `&`, `+`, `-` share one left-associative level; `*` binds tighter.
pub fn term(input: &mut &str) -> ModalResult<Term> {
    sum(input, true)
}

/// A term below the union level: `|` is a `match` arm's separator as well as the set union, so an arm's
/// body writes a union in parentheses and this production stops before it.
pub fn term_without_union(input: &mut &str) -> ModalResult<Term> {
    sum(input, false)
}

fn term_at(input: &mut &str, union: bool) -> ModalResult<Term> {
    sum(input, union)
}

fn sum(input: &mut &str, union: bool) -> ModalResult<Term> {
    let mut lhs = product(input, union)?;
    loop {
        let before = *input;
        let step: ModalResult<Term> = alt((
            |i: &mut &str| {
                if !union {
                    return crate::lexeme::refuse();
                }
                symbol(i, "|")?;
                Ok(Term::Union(lhs.clone().boxed(), product(i, union)?.boxed()))
            },
            |i: &mut &str| {
                symbol(i, "&")?;
                Ok(Term::Inter(lhs.clone().boxed(), product(i, union)?.boxed()))
            },
            |i: &mut &str| {
                symbol(i, "+")?;
                Ok(Term::Add(lhs.clone().boxed(), product(i, union)?.boxed()))
            },
            |i: &mut &str| {
                symbol(i, "-")?;
                Ok(Term::Sub(lhs.clone().boxed(), product(i, union)?.boxed()))
            },
        ))
        .parse_next(input);
        match step {
            Ok(step) => lhs = step,
            Err(_) => {
                *input = before;
                break;
            }
        }
    }
    Ok(lhs)
}

fn product(input: &mut &str, union: bool) -> ModalResult<Term> {
    let mut lhs = atom(input, union)?;
    while symbol(input, "*").is_ok() {
        lhs = Term::Mul(lhs.boxed(), atom(input, union)?.boxed());
    }
    Ok(lhs)
}

fn atom(input: &mut &str, union: bool) -> ModalResult<Term> {
    if keyword(input, "let").is_ok() {
        let pattern = pattern(input)?;
        symbol(input, "=")?;
        let value = term_at(input, union)?;
        keyword(input, "in")?;
        let body = term_at(input, union)?;
        return Ok(Term::Let(Box::new(TermLet {
            pattern,
            value: value.boxed(),
            body: body.boxed(),
        })));
    }
    if keyword(input, "absurd").is_ok() {
        return Ok(Term::Absurd);
    }
    if symbol(input, "{}").is_ok() {
        return Ok(Term::Empty);
    }
    if symbol(input, "{").is_ok() {
        let bind = bind(input, true)?;
        symbol(input, "}")?;
        return Ok(Term::Comprehend(Box::new(bind)));
    }
    {
        let before = *input;
        if keyword(input, "Set").is_ok() {
            if symbol(input, "(").is_ok() {
                let inner = term(input)?;
                symbol(input, ")")?;
                return Ok(Term::Universe(inner.boxed()));
            }
            *input = before;
        }
    }
    if keyword(input, "power_set").is_ok() {
        symbol(input, "(")?;
        let inner = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::Power(inner.boxed()));
    }
    if keyword(input, "s_union").is_ok() {
        symbol(input, "(")?;
        let inner = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::SUnion(inner.boxed()));
    }
    if keyword(input, "pair_set").is_ok() {
        let (first, second) = pair(input)?;
        return Ok(Term::PairSet(first.boxed(), second.boxed()));
    }
    if keyword(input, "pair").is_ok() {
        let (first, second) = pair(input)?;
        return Ok(Term::Pair(first.boxed(), second.boxed()));
    }
    if keyword(input, "nil").is_ok() {
        return Ok(Term::Nil);
    }
    if keyword(input, "cons").is_ok() {
        let (head, tail) = pair(input)?;
        return Ok(Term::Cons(head.boxed(), tail.boxed()));
    }
    if keyword(input, "product").is_ok() {
        symbol(input, "(")?;
        let inner = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::Product(inner.boxed()));
    }
    if keyword(input, "length").is_ok() {
        symbol(input, "(")?;
        let inner = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::Length(inner.boxed()));
    }
    if keyword(input, "nth").is_ok() {
        symbol(input, "(")?;
        let list = term(input)?;
        symbol(input, ",")?;
        let index = term(input)?;
        symbol(input, ",")?;
        let fallback = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::Nth(list.boxed(), index.boxed(), fallback.boxed()));
    }
    if keyword(input, "append").is_ok() {
        let (left, right) = pair(input)?;
        return Ok(Term::Append(left.boxed(), right.boxed()));
    }
    if keyword(input, "repeat").is_ok() {
        let (head, count) = pair(input)?;
        return Ok(Term::Repeat(head.boxed(), count.boxed()));
    }
    if keyword(input, "gfold").is_ok() {
        let (carrier, op, identity, sequence) = quad(input)?;
        return Ok(Term::Gfold(
            carrier.boxed(),
            op.boxed(),
            identity.boxed(),
            sequence.boxed(),
        ));
    }
    if keyword(input, "powers").is_ok() {
        let (carrier, op, identity, head, count) = quint(input)?;
        return Ok(Term::Powers(
            carrier.boxed(),
            op.boxed(),
            identity.boxed(),
            head.boxed(),
            count.boxed(),
        ));
    }
    if keyword(input, "of_fn").is_ok() {
        symbol(input, "(")?;
        let count = term(input)?;
        symbol(input, ",")?;
        let var = ident(input)?;
        symbol(input, ",")?;
        let body = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::OfFn(
            count.boxed(),
            Box::new(TBind {
                var,
                body: body.boxed(),
            }),
        ));
    }
    if keyword(input, "filter").is_ok() {
        symbol(input, "(")?;
        let sequence = term(input)?;
        symbol(input, ",")?;
        let var = ident(input)?;
        symbol(input, ",")?;
        let body = formula(input)?;
        symbol(input, ")")?;
        return Ok(Term::Filter(
            sequence.boxed(),
            Box::new(FBind {
                var,
                body: body.boxed(),
            }),
        ));
    }
    if keyword(input, "the").is_ok() {
        symbol(input, "(")?;
        let var = ident(input)?;
        symbol(input, ",")?;
        let body = formula(input)?;
        symbol(input, ",")?;
        let fallback = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::The(
            Box::new(FBind {
                var,
                body: body.boxed(),
            }),
            fallback.boxed(),
        ));
    }
    if keyword(input, "match").is_ok() {
        let scrutinee = term(input)?;
        keyword(input, "with")?;
        let arms = match_arms(input)?;
        return Ok(Term::Match(scrutinee.boxed(), arms));
    }
    if keyword(input, "cond").is_ok() {
        symbol(input, "(")?;
        let condition = formula(input)?;
        symbol(input, ",")?;
        let first = term(input)?;
        symbol(input, ",")?;
        let second = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::Cond(condition.boxed(), first.boxed(), second.boxed()));
    }
    if keyword(input, "fold").is_ok() {
        symbol(input, "(")?;
        let sequence = term(input)?;
        symbol(input, ",")?;
        let identity = term(input)?;
        symbol(input, ",")?;
        let entry = ident(input)?;
        symbol(input, ",")?;
        let acc = ident(input)?;
        symbol(input, ",")?;
        let body = term(input)?;
        symbol(input, ")")?;
        return Ok(Term::Fold(
            sequence.boxed(),
            identity.boxed(),
            Box::new(FoldBind {
                entry,
                acc,
                body: body.boxed(),
            }),
        ));
    }
    if keyword(input, "Seq").is_ok() {
        return Ok(Term::Seq(Box::new(sort_name(input)?)));
    }
    if symbol(input, "[").is_ok() {
        let items = comma_list(term)(input)?;
        symbol(input, "]")?;
        return Ok(items.into_iter().rev().fold(Term::Nil, |tail, head| {
            Term::Cons(head.boxed(), tail.boxed())
        }));
    }
    if symbol(input, "(").is_ok() {
        let inner = term(input)?;
        symbol(input, ")")?;
        return Ok(inner);
    }
    if let Some(constant) = sort_constant(input)? {
        return Ok(constant);
    }
    if keyword(input, "i").is_ok() {
        return Ok(Term::Imag(Ratio::ONE));
    }
    let before = *input;
    match ratio(input) {
        Ok(value) => {
            return Ok(if keyword(input, "i").is_ok() {
                Term::Imag(value)
            } else {
                Term::Rat(value)
            });
        }
        Err(_) => *input = before,
    }
    let before = *input;
    match integer(input) {
        Ok(value) => return Ok(Term::Int(value)),
        Err(_) => *input = before,
    }
    let name = match qualified(input)? {
        Some(path) => path,
        None => ident(input)?,
    };
    let arguments = opt(delimited(
        |i: &mut &str| symbol(i, "("),
        comma_list(term),
        |i: &mut &str| symbol(i, ")"),
    ))
    .parse_next(input)?;
    Ok(match arguments {
        Some(arguments) => Term::Call(name, arguments),
        None => Term::Var(name),
    })
}

/// One field pattern: `_`, a bare name, or a constructor applied to nested patterns. A bare name
/// is a nullary constructor or a binder where the field sort is known.
pub(crate) fn pattern(input: &mut &str) -> ModalResult<Pattern> {
    let name = word(input)?;
    if name == "_" {
        return Ok(Pattern::Wild);
    }
    if symbol(input, "(").is_ok() {
        let fields = comma_list(pattern)(input)?;
        symbol(input, ")")?;
        Ok(Pattern::Ctor(name, fields))
    } else {
        Ok(Pattern::Name(name))
    }
}

/// One arm per line, each `| constructor(patterns…) => term`. `|` separates arms, so an arm's body
/// is a term below the union level, and a nested match in an arm is parenthesised to end its arms.
fn match_arms(input: &mut &str) -> ModalResult<Vec<MatchArm>> {
    let mut all = Vec::new();
    while symbol(input, "|").is_ok() {
        let constructor = word(input)?;
        let mut patterns = Vec::new();
        if symbol(input, "(").is_ok() {
            patterns = comma_list(pattern)(input)?;
            symbol(input, ")")?;
        }
        symbol(input, "=>")?;
        let body = term_without_union(input)?;
        all.push(MatchArm::new(constructor, patterns, body.boxed()));
    }
    if all.is_empty() {
        return refuse();
    }
    Ok(all)
}

/// A sort's set constant, read from the sort table: each row's constant prints the one word the
/// statement writes it with, so `Z` is `Int`'s constant and `Rat` `Rat`'s and no second list here
/// says which word means which universe. A word no row prints is no constant.
fn sort_constant(input: &mut &str) -> ModalResult<Option<Term>> {
    for row in ast::sort::ROWS.iter() {
        if keyword(input, &row.constant.to_string()).is_ok() {
            return Ok(Some(row.constant.clone()));
        }
    }
    Ok(None)
}

/// A `(term, term)` pair, as `cons`, `nth` and `append` take one.
fn pair(input: &mut &str) -> ModalResult<(Term, Term)> {
    symbol(input, "(")?;
    let left = term(input)?;
    symbol(input, ",")?;
    let right = term(input)?;
    symbol(input, ")")?;
    Ok((left, right))
}

fn quad(input: &mut &str) -> ModalResult<(Term, Term, Term, Term)> {
    symbol(input, "(")?;
    let first = term(input)?;
    symbol(input, ",")?;
    let second = term(input)?;
    symbol(input, ",")?;
    let third = term(input)?;
    symbol(input, ",")?;
    let fourth = term(input)?;
    symbol(input, ")")?;
    Ok((first, second, third, fourth))
}

fn quint(input: &mut &str) -> ModalResult<(Term, Term, Term, Term, Term)> {
    symbol(input, "(")?;
    let first = term(input)?;
    symbol(input, ",")?;
    let second = term(input)?;
    symbol(input, ",")?;
    let third = term(input)?;
    symbol(input, ",")?;
    let fourth = term(input)?;
    symbol(input, ",")?;
    let fifth = term(input)?;
    symbol(input, ")")?;
    Ok((first, second, third, fourth, fifth))
}

/// A `,`-separated list, including the empty one.
pub fn comma_list<T>(
    item: impl Fn(&mut &str) -> ModalResult<T>,
) -> impl Fn(&mut &str) -> ModalResult<Vec<T>> {
    let _ = refuse::<T>;
    move |input: &mut &str| {
        let first = match item(input) {
            Ok(value) => value,
            Err(_) => return Ok(Vec::new()),
        };
        let mut values = vec![first];
        while symbol(input, ",").is_ok() {
            values.push(item(input)?);
        }
        Ok(values)
    }
}
