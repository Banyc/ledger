//! The polynomial decision procedure: constraints over the number sorts, decided by normalization,
//! the products of the premises' nonnegative halves, and Fourier–Motzkin over exact rationals. Sound
//! by being incomplete: an unreadable term or formula, and an overflow, both refuse.

use std::collections::{BTreeMap, BTreeSet};

use ast::{Atom, Formula, Name, Term};

/// A monomial: a variable's name and a positive exponent, sorted by name. A product merges two of
/// these, so commutativity and associativity are properties of the representation.
type Monomial = Vec<(Name, u32)>;

/// An exact rational in lowest terms, denominator positive.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Fraction {
    num: i128,
    den: i128,
}

impl Fraction {
    fn integer(value: i128) -> Fraction {
        Fraction { num: value, den: 1 }
    }

    fn zero() -> Fraction {
        Fraction::integer(0)
    }

    fn one() -> Fraction {
        Fraction::integer(1)
    }

    /// `num/den`, reduced, or `None` when the denominator is zero or a sign cannot be taken.
    fn ratio(num: i128, den: i128) -> Option<Fraction> {
        if den == 0 {
            return None;
        }
        let num = if den < 0 { num.checked_neg()? } else { num };
        let den = den.checked_abs()?;
        let divisor = greatest_common(den, num.checked_abs()?);
        Some(Fraction {
            num: num / divisor,
            den: den / divisor,
        })
    }

    fn reciprocal(self) -> Option<Fraction> {
        Fraction::ratio(self.den, self.num)
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn is_positive(self) -> bool {
        self.num > 0
    }

    fn is_negative(self) -> bool {
        self.num < 0
    }

    fn checked_add(self, other: Fraction) -> Option<Fraction> {
        let divisor = greatest_common(self.den, other.den);
        let left = self.den / divisor;
        let right = other.den / divisor;
        let num = self
            .num
            .checked_mul(right)?
            .checked_add(other.num.checked_mul(left)?)?;
        Fraction::ratio(num, self.den.checked_mul(right)?)
    }

    fn checked_mul(self, other: Fraction) -> Option<Fraction> {
        let cancelled_left = greatest_common(self.den, other.num.checked_abs()?);
        let cancelled_right = greatest_common(other.den, self.num.checked_abs()?);
        Some(Fraction {
            num: (self.num / cancelled_right).checked_mul(other.num / cancelled_left)?,
            den: (self.den / cancelled_left).checked_mul(other.den / cancelled_right)?,
        })
    }

    fn checked_neg(self) -> Option<Fraction> {
        Some(Fraction {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }
}

/// The greatest common divisor of two nonnegative values, one of which is positive.
fn greatest_common(mut left: i128, mut right: i128) -> i128 {
    while right != 0 {
        let next = left % right;
        left = right;
        right = next;
    }
    left
}

/// A polynomial: coefficients by monomial, the empty monomial being the constant term. A term that
/// vanished leaves no entry, so two spellings of one polynomial are the same map.
#[derive(Clone, PartialEq)]
struct Poly {
    terms: BTreeMap<Monomial, Fraction>,
}

impl Poly {
    fn constant(value: Fraction) -> Poly {
        let mut terms = BTreeMap::new();
        if !value.is_zero() {
            terms.insert(Vec::new(), value);
        }
        Poly { terms }
    }

    fn variable(name: &Name) -> Poly {
        Poly {
            terms: [(vec![(name.clone(), 1)], Fraction::one())]
                .into_iter()
                .collect(),
        }
    }

    fn accumulate(&mut self, monomial: Monomial, coefficient: Fraction) -> Option<()> {
        let sum = match self.terms.get(&monomial) {
            Some(held) => held.checked_add(coefficient)?,
            None => coefficient,
        };
        if sum.is_zero() {
            self.terms.remove(&monomial);
        } else {
            self.terms.insert(monomial, sum);
        }
        Some(())
    }

    fn add(self, other: Poly) -> Option<Poly> {
        let mut sum = self;
        for (monomial, coefficient) in other.terms {
            sum.accumulate(monomial, coefficient)?;
        }
        Some(sum)
    }

    fn neg(self) -> Option<Poly> {
        let mut negated = Poly {
            terms: BTreeMap::new(),
        };
        for (monomial, coefficient) in self.terms {
            negated.accumulate(monomial, coefficient.checked_neg()?)?;
        }
        Some(negated)
    }

    fn sub(self, other: Poly) -> Option<Poly> {
        self.add(other.neg()?)
    }

    fn scale(&self, factor: Fraction) -> Option<Poly> {
        let mut scaled = Poly {
            terms: BTreeMap::new(),
        };
        for (monomial, coefficient) in &self.terms {
            scaled.accumulate(monomial.clone(), coefficient.checked_mul(factor)?)?;
        }
        Some(scaled)
    }

    fn mul(self, other: Poly) -> Option<Poly> {
        let mut product = Poly {
            terms: BTreeMap::new(),
        };
        for (left, first) in &self.terms {
            for (right, second) in &other.terms {
                product.accumulate(product_monomial(left, right)?, first.checked_mul(*second)?)?;
            }
        }
        Some(product)
    }

    /// The constant term, when nothing but a constant is left.
    fn constant_term(&self) -> Option<Fraction> {
        let mut constant = Fraction::zero();
        for (monomial, coefficient) in &self.terms {
            if !monomial.is_empty() {
                return None;
            }
            constant = *coefficient;
        }
        Some(constant)
    }
}

/// The product of two monomials, one variable's exponents added at a time.
fn product_monomial(left: &Monomial, right: &Monomial) -> Option<Monomial> {
    let mut product = left.clone();
    for (name, exponent) in right {
        match product.binary_search_by(|(held, _)| held.cmp(name)) {
            Ok(index) => {
                let held = &mut product[index].1;
                *held = held.checked_add(*exponent)?;
            }
            Err(index) => product.insert(index, (name.clone(), *exponent)),
        }
    }
    Some(product)
}

/// A polynomial term: an `Int` or `Rat` literal, a variable, a sum, a difference or a product; every
/// other constructor is a set or a symbol's application and leaves the polynomial fragment. Two
/// spellings of one polynomial are one map, so an identity it proves holds in every commutative ring.
fn poly(term: &Term) -> Option<Poly> {
    match term {
        Term::Int(value) => Some(Poly::constant(Fraction::integer(i128::from(*value)))),
        Term::Rat(ratio) => Some(Poly::constant(Fraction::ratio(ratio.num(), ratio.den())?)),
        Term::Var(name) => Some(Poly::variable(name)),
        Term::Add(left, right) => poly(left)?.add(poly(right)?),
        Term::Sub(left, right) => poly(left)?.sub(poly(right)?),
        Term::Mul(left, right) => poly(left)?.mul(poly(right)?),
        Term::Imag(_)
        | Term::Call(..)
        | Term::Apply(..)
        | Term::Ints
        | Term::Rats
        | Term::Reals
        | Term::Complexes
        | Term::Any
        | Term::Opaque(_)
        | Term::Empty
        | Term::Comprehend(_)
        | Term::Union(..)
        | Term::Inter(..)
        | Term::Power(_)
        | Term::Seq(_)
        | Term::Nil
        | Term::Cons(..)
        | Term::Product(_)
        | Term::Length(_)
        | Term::Nth(..)
        | Term::Append(..) => None,
        Term::Repeat(..) | Term::Gfold(..) => None,
    }
}

/// A constraint's shape, over the polynomial `p` of `p ⋈ 0`.
#[derive(Clone, Copy, PartialEq)]
enum Shape {
    Less,
    AtMost,
    Equal,
}

fn difference(left: &Term, right: &Term) -> Option<Poly> {
    poly(left)?.sub(poly(right)?)
}

/// An atom as a constraint. `In`, `Call` and `Falsum` are no constraint at all.
fn atom_shape(atom: &Atom) -> Option<(Shape, Poly)> {
    match atom {
        Atom::Eq(left, right) => Some((Shape::Equal, difference(left, right)?)),
        Atom::Lt(left, right) => Some((Shape::Less, difference(left, right)?)),
        Atom::In(..) | Atom::Call(..) | Atom::Falsum => None,
    }
}

/// A formula as a constraint: the four readings are the equality, the strict inequality, its
/// negation as the non-strict one, and the disjunction of a strict inequality with the equality of
/// the same form up to sign. Everything else refuses.
fn formula_shape(formula: &Formula) -> Option<(Shape, Poly)> {
    match formula {
        Formula::Atom(atom) => atom_shape(atom),
        Formula::Not(inner) => match formula_shape(inner)? {
            (Shape::Less, form) => Some((Shape::AtMost, form.neg()?)),
            (Shape::AtMost | Shape::Equal, _) => None,
        },
        Formula::Or(left, right) => {
            let (less, equal) = match (formula_shape(left)?, formula_shape(right)?) {
                ((Shape::Less, less), (Shape::Equal, equal))
                | ((Shape::Equal, equal), (Shape::Less, less)) => (less, equal),
                _ => return None,
            };
            if less == equal || less == equal.neg()? {
                Some((Shape::AtMost, less))
            } else {
                None
            }
        }
        Formula::And(..) | Formula::Imply(..) | Formula::All(_) | Formula::Some(_) => None,
    }
}

/// One inequality of a system: `poly <= 0`, or `poly < 0` when `strict`.
#[derive(Clone)]
struct Inequality {
    poly: Poly,
    strict: bool,
}

/// The inequalities a premise contributes: an equality is both of its halves.
fn halves(shape: Shape, poly: Poly) -> Option<Vec<Inequality>> {
    Some(match shape {
        Shape::Less => vec![Inequality { poly, strict: true }],
        Shape::AtMost => vec![Inequality {
            poly,
            strict: false,
        }],
        Shape::Equal => vec![
            Inequality {
                poly: poly.clone(),
                strict: false,
            },
            Inequality {
                poly: poly.neg()?,
                strict: false,
            },
        ],
    })
}

/// The goal's negation, one branch per disjunct: `¬(p < 0)` is `-p <= 0`, `¬(p <= 0)` is `-p < 0`,
/// and `¬(p = 0)` is the two branches. The last needs no order: a rational system with a complex
/// solution has a rational one, so both branches refusing leaves `p = 0` on the whole solution set.
fn refutation(shape: Shape, poly: Poly) -> Option<Vec<Vec<Inequality>>> {
    Some(match shape {
        Shape::Less => vec![vec![Inequality {
            poly: poly.neg()?,
            strict: false,
        }]],
        Shape::AtMost => vec![vec![Inequality {
            poly: poly.neg()?,
            strict: true,
        }]],
        Shape::Equal => vec![
            vec![Inequality {
                poly: poly.clone(),
                strict: true,
            }],
            vec![Inequality {
                poly: poly.neg()?,
                strict: true,
            }],
        ],
    })
}

/// The premises paired, this many, are the most one step may present. Past it the step refuses: a
/// bigger system is a bigger decision, not a bigger proof.
const MAX_PREMISES: usize = 32;

/// The most inequalities one elimination round may leave behind. Past it the step refuses rather
/// than grow without bound.
const MAX_CONSTRAINTS: usize = 4096;

/// The products of the premises' nonnegative halves: two of them nonnegative make their product
/// nonnegative, and a pair of identical halves adds a square, which says nothing new.
fn products(premises: &[(Shape, Poly)]) -> Option<Vec<Inequality>> {
    let mut nonnegative = Vec::new();
    for (shape, form) in premises {
        if *shape != Shape::Equal {
            nonnegative.push(form.clone().neg()?);
        }
    }
    let mut products = Vec::new();
    for (index, first) in nonnegative.iter().enumerate() {
        for second in &nonnegative[index + 1..] {
            if first == second {
                continue;
            }
            products.push(Inequality {
                poly: first.clone().mul(second.clone())?.neg()?,
                strict: false,
            });
        }
    }
    Some(products)
}

/// Fourier–Motzkin: each monomial in turn, every constraint with a positive coefficient paired with
/// every negative one and summed so the monomial leaves. Rigid over the rationals, so a strict parent
/// keeps the sum strict; a violated constant is an infeasible system. `None` is a refusal.
fn infeasible(mut system: Vec<Inequality>) -> Option<bool> {
    if system.len() > MAX_CONSTRAINTS {
        return None;
    }
    let mut monomials = BTreeSet::new();
    for inequality in &system {
        for monomial in inequality.poly.terms.keys() {
            if !monomial.is_empty() {
                monomials.insert(monomial.clone());
            }
        }
    }
    for monomial in monomials {
        let mut rest: Vec<Inequality> = Vec::new();
        let mut positive: Vec<Inequality> = Vec::new();
        let mut negative: Vec<Inequality> = Vec::new();
        for inequality in system {
            match inequality.poly.terms.get(&monomial) {
                None => rest.push(inequality),
                Some(coefficient) => {
                    let scaled = Inequality {
                        poly: inequality.poly.scale(coefficient.reciprocal()?)?,
                        strict: inequality.strict,
                    };
                    if coefficient.is_positive() {
                        positive.push(scaled);
                    } else {
                        negative.push(scaled);
                    }
                }
            }
        }
        for upper in &positive {
            for lower in &negative {
                rest.push(Inequality {
                    poly: upper.poly.clone().add(lower.poly.clone().neg()?)?,
                    strict: upper.strict || lower.strict,
                });
            }
        }
        if rest.len() > MAX_CONSTRAINTS {
            return None;
        }
        system = rest;
    }
    let mut violated = false;
    for inequality in system {
        let constant = inequality.poly.constant_term()?;
        if inequality.strict {
            violated |= !constant.is_negative();
        } else {
            violated |= constant.is_positive();
        }
    }
    Some(violated)
}

/// Decide a constraint over a number sort from constraints as premises: the premises and the goal's
/// negation together are infeasible, and `falsum` asks the premises alone. `infeasible` is exact over
/// the rationals, so a linear step holds at `Int`, `Rat` and `Real` alike.
pub fn entails(hypotheses: &[Formula], goal: &Formula) -> bool {
    if hypotheses.len() > MAX_PREMISES {
        return false;
    }
    let mut premises = Vec::new();
    for hypothesis in hypotheses {
        let Some(shape) = formula_shape(hypothesis) else {
            return false;
        };
        premises.push(shape);
    }
    let Some(products) = products(&premises) else {
        return false;
    };
    let mut system = Vec::new();
    for (shape, form) in premises {
        let Some(held) = halves(shape, form) else {
            return false;
        };
        system.extend(held);
    }
    system.extend(products);
    if matches!(goal, Formula::Atom(Atom::Falsum)) {
        return infeasible(system) == Some(true);
    }
    let Some((shape, form)) = formula_shape(goal) else {
        return false;
    };
    let Some(branches) = refutation(shape, form) else {
        return false;
    };
    for branch in branches {
        let mut refuted = system.clone();
        refuted.extend(branch);
        if infeasible(refuted) != Some(true) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use ast::{Bind, Ratio};

    use super::*;

    fn var(name: &str) -> Term {
        Term::Var(name.to_string())
    }

    fn lit(value: i64) -> Term {
        Term::Int(value)
    }

    fn add(left: Term, right: Term) -> Term {
        Term::Add(left.boxed(), right.boxed())
    }

    fn sub(left: Term, right: Term) -> Term {
        Term::Sub(left.boxed(), right.boxed())
    }

    fn mul(left: Term, right: Term) -> Term {
        Term::Mul(left.boxed(), right.boxed())
    }

    fn eq(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Eq(left, right))
    }

    fn lt(left: Term, right: Term) -> Formula {
        Formula::Atom(Atom::Lt(left, right))
    }

    fn or(left: Formula, right: Formula) -> Formula {
        Formula::Or(left.boxed(), right.boxed())
    }

    fn not(inner: Formula) -> Formula {
        Formula::Not(inner.boxed())
    }

    fn falsum() -> Formula {
        Formula::falsum()
    }

    #[test]
    fn a_product_distributes_over_a_sum() {
        let premises = [eq(var("a"), add(mul(var("b"), var("q")), var("r")))];
        let goal = eq(
            var("a"),
            add(
                mul(var("b"), add(var("q"), lit(1))),
                sub(var("r"), var("b")),
            ),
        );
        assert!(entails(&premises, &goal));
    }

    #[test]
    fn two_equalities_combine() {
        let premises = [
            eq(var("a"), add(mul(var("b"), var("q")), var("r"))),
            eq(var("a"), add(mul(var("b"), var("q2")), var("r2"))),
        ];
        assert!(entails(
            &premises,
            &eq(
                mul(var("b"), sub(var("q"), var("q2"))),
                sub(var("r2"), var("r"))
            )
        ));
    }

    #[test]
    fn two_positive_premises_bound_their_product() {
        let premises = [
            lt(lit(0), var("b")),
            or(lt(lit(1), var("c")), eq(lit(1), var("c"))),
            eq(mul(var("b"), var("c")), var("d")),
            lt(var("d"), var("b")),
        ];
        assert!(entails(&premises, &falsum()));
    }

    #[test]
    fn two_negative_premises_bound_their_product() {
        let negative_one = sub(lit(0), lit(1));
        let premises = [
            lt(lit(0), var("b")),
            or(
                lt(var("c"), negative_one.clone()),
                eq(var("c"), negative_one),
            ),
            eq(mul(var("b"), var("c")), var("d")),
            lt(sub(lit(0), var("b")), var("d")),
        ];
        assert!(entails(&premises, &falsum()));
    }

    #[test]
    fn a_negated_inequality_is_the_reverse_one() {
        assert!(entails(
            &[not(lt(var("m"), var("b")))],
            &or(lt(var("b"), var("m")), eq(var("b"), var("m")))
        ));
    }

    #[test]
    fn a_disjunction_of_a_cut_and_the_cut_writes_non_strictly() {
        let premise = or(lt(var("b"), var("m")), eq(var("b"), var("m")));
        let goal = or(
            lt(lit(0), sub(var("m"), var("b"))),
            eq(lit(0), sub(var("m"), var("b"))),
        );
        assert!(entails(&[premise], &goal));
    }

    #[test]
    fn two_positive_premises_are_nonnegative_when_multiplied() {
        let goal = or(
            lt(lit(0), mul(var("a"), var("b"))),
            eq(lit(0), mul(var("a"), var("b"))),
        );
        assert!(entails(
            &[lt(lit(0), var("a")), lt(lit(0), var("b"))],
            &goal
        ));
    }

    #[test]
    fn a_quadratic_that_is_no_consequence_refuses() {
        assert!(!entails(&[], &eq(mul(var("x"), var("x")), lit(2))));
    }

    #[test]
    fn a_rational_literal_is_a_constant() {
        let half = Term::Rat(Ratio::new(1, 2).expect("one half"));
        let three_halves = Term::Rat(Ratio::new(3, 2).expect("three halves"));
        assert!(entails(
            &[eq(var("x"), lit(1))],
            &eq(add(var("x"), half), three_halves)
        ));
    }

    #[test]
    fn an_unreadable_term_refuses() {
        let applied = Term::Apply("f".to_string(), vec![var("x")]);
        assert!(!entails(&[eq(applied, lit(0))], &eq(var("x"), lit(0))));
        let comprehended = Term::Comprehend(Box::new(Bind {
            var: "x".to_string(),
            set: Term::Ints,
            body: lt(var("x"), lit(0)).boxed(),
        }));
        assert!(!entails(
            &[eq(comprehended, Term::Empty)],
            &eq(var("x"), lit(0))
        ));
        assert!(!entails(
            &[eq(Term::Imag(Ratio::integer(1)), var("x"))],
            &eq(var("x"), var("x"))
        ));
    }

    #[test]
    fn an_unreadable_formula_refuses() {
        let both = Formula::And(eq(var("x"), lit(0)).boxed(), lt(var("x"), lit(1)).boxed());
        assert!(!entails(&[both], &eq(var("x"), lit(0))));
        let quantified = Formula::All(Bind {
            var: "x".to_string(),
            set: Term::Ints,
            body: eq(var("x"), lit(0)).boxed(),
        });
        assert!(!entails(&[quantified], &eq(var("x"), lit(0))));
        let two_cuts = or(lt(var("x"), lit(0)), lt(var("y"), lit(0)));
        assert!(!entails(&[two_cuts], &eq(var("x"), lit(0))));
    }
}
