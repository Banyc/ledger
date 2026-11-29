use ast::{
    Argument, Block, Body, Decl, Def, Given, Justification, Lemma, Opening, Param, Proof, Ref,
    Rule, Step, Value,
};
use winnow::combinator::{opt, repeat};
use winnow::{ModalResult, Parser};

use crate::formula::{comma_list, formula, term};
use crate::lexeme::{decimal, ident, keyword, symbol, ws};

/// Parse a whole file, and refuse if anything after the last declaration remains.
pub fn parse_file(source: &str) -> std::result::Result<Vec<Decl>, ParseError> {
    let mut input = source;
    let parsed = repeat(0.., declaration)
        .fold(Vec::new, |mut all: Vec<Decl>, next| {
            all.push(next);
            all
        })
        .parse_next(&mut input);
    match parsed {
        Ok(declarations) => {
            let _ = ws(&mut input);
            if input.is_empty() {
                Ok(declarations)
            } else {
                Err(ParseError {
                    offset: source.len() - input.len(),
                    message: "a declaration was expected".to_owned(),
                })
            }
        }
        Err(error) => Err(ParseError {
            offset: source.len() - input.len(),
            message: format!("{error}"),
        }),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
}

fn declaration(input: &mut &str) -> ModalResult<Decl> {
    if keyword(input, "def").is_ok() {
        return definition(input);
    }
    keyword(input, "lemma")?;
    lemma_body(input)
}

fn definition(input: &mut &str) -> ModalResult<Decl> {
    let name = ident(input)?;
    let params = parameters(input)?;
    symbol(input, "=")?;
    let before = *input;
    let body = match formula(input) {
        Ok(formula) => Body::Formula(formula),
        Err(_) => {
            *input = before;
            Body::Term(term(input)?)
        }
    };
    Ok(Decl::Def(Def { name, params, body }))
}

fn lemma_body(input: &mut &str) -> ModalResult<Decl> {
    let name = ident(input)?;
    let params = parameters(input)?;
    let _ = symbol(input, ":");
    let given = repeat(0.., premise)
        .fold(Vec::new, |mut all: Vec<Given>, next| {
            all.push(next);
            all
        })
        .parse_next(input)?;
    keyword(input, "prove")?;
    symbol(input, ":")?;
    let prove = formula(input)?;
    keyword(input, "proof")?;
    symbol(input, ":")?;
    Ok(Decl::Lemma(Lemma {
        name,
        params,
        given,
        prove,
        proof: Proof {
            steps: steps(input)?,
        },
    }))
}

fn parameters(input: &mut &str) -> ModalResult<Vec<Param>> {
    if symbol(input, "(").is_err() {
        return Ok(Vec::new());
    }
    let raw = comma_list(|i: &mut &str| {
        let name = ident(i)?;
        let arity = match symbol(i, "/") {
            Ok(()) => Some(decimal(i)? as usize),
            Err(_) => None,
        };
        Ok((name, arity))
    })(input)?;
    symbol(input, ")")?;
    Ok(raw
        .into_iter()
        .map(|(name, arity)| match arity {
            Some(arity) => Param::Predicate { name, arity },
            None => Param::Value(name),
        })
        .collect())
}

fn premise(input: &mut &str) -> ModalResult<Given> {
    keyword(input, "given")?;
    let number = decimal(input)?;
    symbol(input, ":")?;
    Ok(Given {
        number,
        formula: formula(input)?,
    })
}

fn steps(input: &mut &str) -> ModalResult<Vec<Step>> {
    repeat(0.., step)
        .fold(Vec::new, |mut all: Vec<Step>, next| {
            all.push(next);
            all
        })
        .parse_next(input)
}

fn step(input: &mut &str) -> ModalResult<Step> {
    let number = decimal(input)?;
    symbol(input, ".")?;
    let statement = formula(input)?;
    keyword(input, "by")?;
    let base = justification(input)?;
    let mut blocks = Vec::new();
    loop {
        let before = *input;
        match block(input) {
            Ok(block) => blocks.push(block),
            Err(_) => {
                *input = before;
                break;
            }
        }
    }
    let justification = match (base, blocks.is_empty()) {
        (justification, true) => justification,
        (Justification::Rule { rule, refs, terms }, false) if terms.is_empty() => {
            Justification::Block { rule, refs, blocks }
        }
        (
            Justification::Block {
                rule,
                refs,
                blocks: held,
            },
            false,
        ) => {
            let mut merged = held;
            merged.extend(blocks);
            Justification::Block {
                rule,
                refs,
                blocks: merged,
            }
        }
        _ => return crate::lexeme::refuse(),
    };
    Ok(Step {
        number,
        statement,
        justification,
    })
}

fn block(input: &mut &str) -> ModalResult<Block> {
    let number = decimal(input)?;
    symbol(input, ".")?;
    let opening = if keyword(input, "intro").is_ok() {
        let var = ident(input)?;
        keyword(input, "in")?;
        Opening::Intro {
            var,
            set: term(input)?,
        }
    } else if keyword(input, "witness").is_ok() {
        let var = ident(input)?;
        keyword(input, "in")?;
        let set = term(input)?;
        keyword(input, "from")?;
        Opening::Witness {
            var,
            set,
            from: reference(input)?,
        }
    } else {
        keyword(input, "suppose")?;
        Opening::Suppose(formula(input)?)
    };
    let proof = Proof {
        steps: steps(input)?,
    };
    keyword(input, "end")?;
    Ok(Block {
        number,
        opening,
        proof,
    })
}

fn justification(input: &mut &str) -> ModalResult<Justification> {
    let name = ident(input)?;
    if let Some(rule) = Rule::of_spelling(&name) {
        let refs = match symbol(input, "(") {
            Ok(()) => {
                let refs = comma_list(reference)(input)?;
                symbol(input, ")")?;
                refs
            }
            Err(_) => Vec::new(),
        };
        let mut terms = Vec::new();
        while let Ok(()) = symbol(input, "[") {
            terms.push(term(input)?);
            symbol(input, "]")?;
        }
        return Ok(Justification::Rule { rule, refs, terms });
    }
    symbol(input, "(")?;
    let references = opt(|i: &mut &str| {
        let references = comma_list(reference)(i)?;
        symbol(i, ")")?;
        Ok(references)
    })
    .parse_next(input)?;
    if let Some(refs) = references {
        return Ok(Justification::Cite {
            lemma: name,
            refs,
            arguments: Vec::new(),
        });
    }
    let arguments = comma_list(argument)(input)?;
    symbol(input, ")")?;
    Ok(Justification::Cite {
        lemma: name,
        refs: Vec::new(),
        arguments,
    })
}

fn argument(input: &mut &str) -> ModalResult<Argument> {
    let param = ident(input)?;
    symbol(input, "=")?;
    let before = *input;
    let value = match formula(input) {
        Ok(formula) => Value::Formula(formula),
        Err(_) => {
            *input = before;
            Value::Term(term(input)?)
        }
    };
    Ok(Argument { param, value })
}

fn reference(input: &mut &str) -> ModalResult<Ref> {
    if keyword(input, "given").is_ok() {
        return Ok(Ref::Given(decimal(input)?));
    }
    Ok(Ref::Step(decimal(input)?))
}
