use ast::{
    Argument, Arm, Atom, Body, Carrier, Constructor, Data, Decl, Decreasing, Def, Field, Formula,
    Function, Given, IndexConstraint, IndexParam, Justification, Lemma, LemmaBody, Measure, Opaque,
    Param, Path, Predicate, PrimitiveId, Proof, Quotient, QuotientCanon, QuotientObligation, Ref,
    Relation, RelationClause, RelationDecrease, Rule, SortAlias, SortName, Source, Start, Step,
    Symbol, Value,
};
use winnow::combinator::{opt, repeat};
use winnow::{ModalResult, Parser};

use crate::formula::{
    comma_list, formula, formula_without_union, pattern, term, term_without_union,
};
use crate::lexeme::{
    component, consumed, decimal, ident, keyword, qualified, refuse, source, symbol, word, ws,
};

/// Parse a whole file, and refuse if anything after the last declaration remains.
pub fn parse_file(source: &str) -> std::result::Result<Vec<Decl>, ParseError> {
    refuse_missing_fallback(source)?;
    let mut input = source;
    let mut examples = 0usize;
    let mut declarations = Vec::new();
    loop {
        let _ = ws(&mut input);
        if input.is_empty() {
            ast::normalize_indexed(&mut declarations);
            return Ok(declarations);
        }
        let before = input;
        match declaration(&mut input, source, &mut examples) {
            Ok(declaration) => declarations.push(declaration),
            Err(_) => {
                input = before;
                break;
            }
        }
    }
    let _ = ws(&mut input);
    if input.is_empty() {
        ast::normalize_indexed(&mut declarations);
        Ok(declarations)
    } else {
        Err(ParseError {
            offset: consumed(source, input),
            message: "a declaration was expected".to_owned(),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
}

/// Reject a two-argument `nth` or `the` before the parser backtracks past the term: the fallback
/// is part of the form, never defaulted.
fn refuse_missing_fallback(source: &str) -> Result<(), ParseError> {
    let bytes = source.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        if !source.is_char_boundary(at) {
            at += 1;
            continue;
        }
        if bytes[at] == b'#' {
            at += 1;
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
            continue;
        }
        let word = if source[at..].starts_with("nth") {
            Some((
                "nth",
                2usize,
                "`nth(xs, i, d)` takes a sequence, an index and an explicit fallback `d`",
            ))
        } else if source[at..].starts_with("the") {
            Some((
                "the",
                2usize,
                "`the(x, F, d)` takes a variable, a formula and an explicit fallback `d`",
            ))
        } else {
            None
        };
        let Some((word, commas, message)) = word else {
            at += 1;
            continue;
        };
        let before_ok = at == 0 || !is_word_byte(bytes[at - 1]);
        let after = at + word.len();
        let after_ok = after >= bytes.len() || !is_word_byte(bytes[after]);
        if !before_ok || !after_ok {
            at += 1;
            continue;
        }
        let mut open = after;
        while open < bytes.len() && bytes[open].is_ascii_whitespace() {
            open += 1;
        }
        if open >= bytes.len() || bytes[open] != b'(' {
            at = after;
            continue;
        }
        let mut depth = 0usize;
        let mut brackets = 0usize;
        let mut braces = 0usize;
        let mut seen_commas = 0usize;
        let mut scan = open;
        let mut closed = false;
        while scan < bytes.len() {
            match bytes[scan] {
                b'#' => {
                    scan += 1;
                    while scan < bytes.len() && bytes[scan] != b'\n' {
                        scan += 1;
                    }
                    continue;
                }
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        closed = true;
                        break;
                    }
                }
                b'[' => brackets += 1,
                b']' => brackets = brackets.saturating_sub(1),
                b'{' => braces += 1,
                b'}' => braces = braces.saturating_sub(1),
                b',' if depth == 1 && brackets == 0 && braces == 0 => seen_commas += 1,
                _ => {}
            }
            scan += 1;
        }
        if closed && seen_commas != commas {
            return Err(ParseError {
                offset: at,
                message: message.to_owned(),
            });
        }
        at = after;
    }
    Ok(())
}

fn is_word_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn declaration(input: &mut &str, origin: &str, examples: &mut usize) -> ModalResult<Decl> {
    if keyword(input, "def").is_ok() {
        return definition(input);
    }
    if keyword(input, "mod").is_ok() {
        let name = component(input)?;
        symbol(input, ";")?;
        return Ok(Decl::Module(name));
    }
    if keyword(input, "use").is_ok() {
        let path = use_path(input)?;
        symbol(input, ";")?;
        return Ok(Decl::Use(path));
    }
    if keyword(input, "symbol").is_ok() {
        return Ok(Decl::Symbol(symbol_declaration(input, origin)?));
    }
    if keyword(input, "predicate").is_ok() {
        return Ok(Decl::Predicate(predicate_declaration(input, origin)?));
    }
    if keyword(input, "opaque").is_ok() {
        return Ok(Decl::Opaque(opaque_declaration(input, origin)?));
    }
    if keyword(input, "carrier").is_ok() {
        return Ok(Decl::Carrier(carrier_declaration(input)?));
    }
    if keyword(input, "sort").is_ok() {
        return Ok(Decl::Alias(sort_alias_declaration(input)?));
    }
    if keyword(input, "data").is_ok() {
        return Ok(Decl::Data(data_declaration(input, origin)?));
    }
    if keyword(input, "relation").is_ok() {
        return Ok(Decl::Relation(relation_declaration(input)?));
    }
    if keyword(input, "quotient").is_ok() {
        return Ok(Decl::Quotient(Box::new(quotient_declaration(input)?)));
    }
    if keyword(input, "example").is_ok() {
        *examples += 1;
        let name = format!("example?{}", examples);
        return lemma_body(input, origin, name);
    }
    if keyword(input, "axiom").is_ok() {
        return Ok(Decl::Lemma(axiom_declaration(input)?));
    }
    keyword(input, "lemma")?;
    let name = ident(input)?;
    lemma_body(input, origin, name)
}

/// `symbol zeta : Complex -> Complex`: the name, then the sorts it takes and the sort it returns,
/// the arrow between them. One sort and no arrow is a symbol of no arguments.
fn symbol_declaration(input: &mut &str, origin: &str) -> ModalResult<Symbol> {
    let name = ident(input)?;
    symbol(input, ":")?;
    let mut sorts = vec![sort_name(input)?];
    while symbol(input, "->").is_ok() {
        sorts.push(sort_name(input)?);
    }
    let result = sorts.pop().expect("the first sort is already read");
    Ok(Symbol {
        name,
        arguments: sorts,
        result,
        from: backing(input, origin)?,
    })
}

/// `predicate Short : Complex -> Int`, or `predicate Rh` for one of no arguments. Every sort is an
/// argument: a predicate forms a statement and has no result, so there is no sort after the last.
fn predicate_declaration(input: &mut &str, origin: &str) -> ModalResult<Predicate> {
    let name = ident(input)?;
    let mut arguments = Vec::new();
    if symbol(input, ":").is_ok() {
        arguments.push(sort_name(input)?);
        while symbol(input, "->").is_ok() {
            arguments.push(sort_name(input)?);
        }
    }
    Ok(Predicate {
        name,
        arguments,
        from: backing(input, origin)?,
    })
}

/// The optional, last clause a `symbol`, a `predicate` or an `opaque` may carry:
/// `from: lean:New.Endgame.Short`. `from` is read only here, so no other production sees it.
fn backing(input: &mut &str, origin: &str) -> ModalResult<Option<Source>> {
    if keyword(input, "from").is_err() {
        return Ok(None);
    }
    symbol(input, ":")?;
    Ok(Some(source(input, origin)?))
}

/// `opaque Group : Type from: lean:Algebra.Group`: a carrier ledger names and never unfolds. `Type`
/// is the one sort a carrier is, so the declaration writes it and no other.
fn opaque_declaration(input: &mut &str, origin: &str) -> ModalResult<Opaque> {
    let name = ident(input)?;
    symbol(input, ":")?;
    keyword(input, "Type")?;
    Ok(Opaque {
        name,
        from: backing(input, origin)?,
    })
}

/// `carrier A`: the parameter name of a declared sort, in scope as a carrier in this file.
fn carrier_declaration(input: &mut &str) -> ModalResult<Carrier> {
    Ok(Carrier {
        name: ident(input)?,
    })
}

/// `sort V0(A) = Vec(A, Nat_zero)`: the name, the sort parameters it binds, and the sort it
/// abbreviates. An alias with no parameters drops the parentheses: `sort Vec3 = Vec(A, 3)`.
fn sort_alias_declaration(input: &mut &str) -> ModalResult<SortAlias> {
    let name = ident(input)?;
    let mut params = Vec::new();
    if symbol(input, "(").is_ok() {
        params = comma_list(ident)(input)?;
        symbol(input, ")")?;
    }
    symbol(input, "=")?;
    let target = sort_name(input)?;
    Ok(SortAlias {
        name,
        params,
        target,
    })
}

/// `data Tree(A) = leaf | node(Tree(A), A, Tree(A)) from: lean:Tree`: the name, the set parameters it
/// takes, and its constructors. A constructor field is the datatype applied to its parameters, which
/// is a recursive argument, or one of the parameters by name, which is that parameter's payload.
fn data_declaration(input: &mut &str, origin: &str) -> ModalResult<Data> {
    let name = declared_sort(input)?;
    let mut params: Vec<String> = Vec::new();
    let mut indices: Vec<IndexParam> = Vec::new();
    if symbol(input, "(").is_ok() {
        let raw = comma_list(|input: &mut &str| {
            let param = ident(input)?;
            let sort = match symbol(input, ":") {
                Ok(()) => Some(sort_name(input)?),
                Err(_) => None,
            };
            Ok((param, sort))
        })(input)?;
        symbol(input, ")")?;
        for (param, sort) in raw {
            match sort {
                Some(sort) => indices.push(IndexParam { name: param, sort }),
                None => params.push(param),
            }
        }
    }
    symbol(input, "=")?;
    let mut constructors = Vec::new();
    loop {
        constructors.push(constructor(input)?);
        if symbol(input, "|").is_err() {
            break;
        }
    }
    Ok(Data {
        name,
        params,
        value_params: Vec::new(),
        indices,
        constructors,
        from: backing(input, origin)?,
    })
}

/// The sort a `data` clause declares: a word, so a keyword is a name here. `data` is the one
/// declaration keyword, so the word after it claims the clause and nothing else reads it; the sort a
/// keyword names is a declared sort like any other, reached by its own name and by its module's path.
fn declared_sort(input: &mut &str) -> ModalResult<String> {
    word(input)
}

/// One constructor: a name, and the fields it carries; none means no parentheses. After `=` or `|`
/// a clause is `Name` or `Name(fields…)` and nothing else claims the word, so a keyword is a name
/// here and `data List(A) = nil | cons(A, List(A))` is written. Every other production refuses one.
fn constructor(input: &mut &str) -> ModalResult<Constructor> {
    let called = word(input)?;
    let mut fields = Vec::new();
    if symbol(input, "(").is_ok() {
        fields = comma_list(|input: &mut &str| field(input))(input)?;
        symbol(input, ")")?;
    }
    let constraints = if keyword(input, "at").is_ok() {
        comma_list(|input: &mut &str| {
            let index = ident(input)?;
            symbol(input, "=")?;
            Ok(IndexConstraint::new(index, term_without_union(input)?))
        })(input)?
    } else {
        Vec::new()
    };
    Ok(Constructor {
        name: called,
        fields,
        constraints,
    })
}

/// One field: the sort the values it carries have, and the names it is written at. A field's own sort
/// applied to names — `Tree(A)` — folds into that one shape; an application inside a family stays the
/// sort tree it writes, so `Seq (Rose(A))` is `Seq` of `Rose` at `A`.
fn field(input: &mut &str) -> ModalResult<Field> {
    let before = *input;
    let named = match ident(input) {
        Ok(name) if symbol(input, ":").is_ok() => Some(name.to_string()),
        _ => {
            *input = before;
            None
        }
    };
    let sort = sort_name(input)?;
    if let SortName::Applied(name, arguments) = &sort {
        let names: Option<Vec<String>> = arguments
            .iter()
            .map(|argument| match argument {
                SortName::Opaque(name) => Some(name.clone()),
                _ => None,
            })
            .collect();
        if let Some(arguments) = names {
            return Ok(Field {
                sort: SortName::Opaque(name.clone()),
                arguments,
                name: named,
                index_var: None,
            });
        }
    }
    let mut arguments = Vec::new();
    if symbol(input, "(").is_ok() {
        arguments = comma_list(ident)(input)?;
        symbol(input, ")")?;
    }
    Ok(Field {
        sort,
        arguments,
        name: named,
        index_var: None,
    })
}

/// A sort: a name, a module path naming a declared sort (`data::seq::Seq`), a family applied to one
/// element sort, a product, or a declared sort applied to its arguments — `Seq (Rose(A))`. `*` nests
/// to the right, so `Seq (Int * Rat)` is the sequence of pairs and `Seq Int * Rat` is not.
pub(crate) fn sort_name(input: &mut &str) -> ModalResult<SortName> {
    let left = sort_atom(input)?;
    if symbol(input, "*").is_err() {
        return Ok(left);
    }
    Ok(SortName::Product(
        Box::new(left),
        Box::new(sort_name(input)?),
    ))
}

fn sort_atom(input: &mut &str) -> ModalResult<SortName> {
    let base = sort_atom_plain(input)?;
    let SortName::Opaque(name) = base else {
        return Ok(base);
    };
    let mut arguments = Vec::new();
    while input
        .trim_start()
        .chars()
        .next()
        .is_some_and(|character| character.is_ascii_uppercase())
    {
        let before = *input;
        match sort_atom_plain(input) {
            Ok(argument) => arguments.push(argument),
            Err(_) => {
                *input = before;
                break;
            }
        }
    }
    if arguments.is_empty() {
        Ok(SortName::Opaque(name))
    } else {
        Ok(SortName::Applied(name, arguments))
    }
}

fn sort_atom_plain(input: &mut &str) -> ModalResult<SortName> {
    if symbol(input, "(").is_ok() {
        let inner = sort_name(input)?;
        symbol(input, ")")?;
        return Ok(inner);
    }
    let name = if let Some(path) = qualified(input)? {
        path
    } else {
        if keyword(input, "Seq").is_ok() {
            return Ok(SortName::Seq(Box::new(sort_atom(input)?)));
        }
        if keyword(input, "Set").is_ok() {
            return Ok(SortName::Set(Box::new(sort_atom(input)?)));
        }
        for row in ast::sort::ROWS.iter() {
            if keyword(input, row.name).is_ok() {
                return Ok(row.sort.clone());
            }
        }
        ident(input)?
    };
    if symbol(input, "(").is_ok() {
        let before = *input;
        let sorts = comma_list(sort_name)(input);
        if let Ok(arguments) = sorts
            && symbol(input, ")").is_ok()
        {
            return Ok(SortName::Applied(name, arguments));
        }
        *input = before;
        let terms = comma_list(term_without_union)(input)?;
        symbol(input, ")")?;
        let mut sort_arguments = Vec::new();
        let mut index_arguments = Vec::new();
        let mut in_terms = false;
        for argument in terms {
            if !in_terms && let Some(sort) = term_as_sort(&argument) {
                sort_arguments.push(sort);
                continue;
            }
            in_terms = true;
            index_arguments.push(argument);
        }
        if index_arguments.is_empty() {
            return Ok(SortName::Applied(name, sort_arguments));
        }
        return Ok(SortName::Indexed(name, sort_arguments, index_arguments));
    }
    Ok(SortName::Opaque(name))
}

/// A term written in a sort argument's leading position, read as a sort: a parameter name, a row or
/// a nested sort former.
fn term_as_sort(term: &ast::Term) -> Option<SortName> {
    match term {
        ast::Term::Var(name) => match name.as_str() {
            "Int" => Some(SortName::Int),
            "Rat" => Some(SortName::Rat),
            "Real" => Some(SortName::Real),
            "Complex" => Some(SortName::Complex),
            "Any" => Some(SortName::Any),
            _ => Some(SortName::Opaque(name.clone())),
        },
        ast::Term::Seq(inner) => Some(SortName::Seq(inner.clone())),
        ast::Term::Power(inner) => Some(SortName::Set(Box::new(ast::sort::constant_sort(inner)?))),
        ast::Term::Ints => Some(SortName::Int),
        ast::Term::Rats => Some(SortName::Rat),
        ast::Term::Reals => Some(SortName::Real),
        ast::Term::Complexes => Some(SortName::Complex),
        ast::Term::Any => Some(SortName::Any),
        ast::Term::Call(name, args) => {
            let sorts = args.iter().map(term_as_sort).collect::<Option<Vec<_>>>()?;
            Some(SortName::Applied(name.clone(), sorts))
        }
        _ => None,
    }
}

/// `relation Reachable(R/2, a : List, b : List) =` and one clause per line. A clause is an
/// implication whose right side is the tuple it closes at; its variables take sorts from the columns
/// they fill, unless `| cons(x : A, xs : List):` writes them.
fn relation_declaration(input: &mut &str) -> ModalResult<Relation> {
    let name = ident(input)?;
    let params = parameters(input)?;
    symbol(input, "=")?;
    let mut clauses = Vec::new();
    while symbol(input, "|").is_ok() {
        let clause = ident(input)?;
        let mut binders = Vec::new();
        if symbol(input, "(").is_ok() {
            binders = comma_list(|input: &mut &str| {
                let name = ident(input)?;
                symbol(input, ":")?;
                Ok((name, sort_name(input)?))
            })(input)?;
            symbol(input, ")")?;
        }
        symbol(input, ":")?;
        let (premises, conclusion) = match formula_without_union(input)? {
            Formula::Imply(premises, conclusion) => (Some(premises), conclusion),
            other => (None, other.boxed()),
        };
        let Formula::Atom(Atom::Call(called, args)) = *conclusion else {
            return crate::lexeme::refuse();
        };
        if called != name {
            return crate::lexeme::refuse();
        }
        clauses.push(RelationClause {
            name: clause,
            binders,
            premises: premises
                .into_iter()
                .flat_map(|premise| conjunction(*premise))
                .collect(),
            args,
        });
    }
    if clauses.is_empty() {
        return crate::lexeme::refuse();
    }
    Ok(Relation {
        name,
        params,
        clauses,
    })
}

/// `quotient Q(X = Base, R = Rel, q = map)` followed by its three obligations, each stated as a
/// formula and discharged by a proved lemma named after `by`, and — when the declaration states one —
/// the canonical-form obligation, `canon: P` with its two laws.
fn quotient_declaration(input: &mut &str) -> ModalResult<Quotient> {
    let name = ident(input)?;
    symbol(input, "(")?;
    let after_open = *input;
    let mut params = Vec::new();
    let mut value_params = Vec::new();
    let mut headed = false;
    loop {
        let before = *input;
        let Ok(name) = ident(input) else {
            break;
        };
        if symbol(input, ":").is_ok() {
            let Ok(sort) = sort_name(input) else {
                *input = before;
                break;
            };
            value_params.push(IndexParam { name, sort });
        } else {
            params.push(name);
        }
        if symbol(input, ",").is_ok() {
            continue;
        }
        if symbol(input, ";").is_ok() {
            headed = true;
            break;
        }
        *input = before;
        break;
    }
    if !headed {
        *input = after_open;
        params.clear();
        value_params.clear();
    }
    keyword(input, "X")?;
    symbol(input, "=")?;
    let base = sort_name(input)?;
    symbol(input, ",")?;
    keyword(input, "R")?;
    symbol(input, "=")?;
    let relation = ident(input)?;
    symbol(input, ",")?;
    keyword(input, "q")?;
    symbol(input, "=")?;
    let map = ident(input)?;
    symbol(input, ")")?;
    let mut obligation = |kind: &str| -> ModalResult<QuotientObligation> {
        keyword(input, kind)?;
        symbol(input, ":")?;
        let statement = formula(input)?;
        keyword(input, "by")?;
        let lemma = ident(input)?;
        Ok(QuotientObligation { statement, lemma })
    };
    let refl = obligation("refl")?;
    let symm = obligation("symm")?;
    let trans = obligation("trans")?;
    let canon = quotient_canon(input).ok();
    Ok(Quotient {
        name,
        params,
        value_params,
        base,
        relation,
        map,
        refl,
        symm,
        trans,
        canon,
    })
}

/// The canonical-form obligation a quotient declaration may state after its three laws: the name of
/// its predicate and its two laws, the second of which is the uniqueness.
fn quotient_canon(input: &mut &str) -> ModalResult<QuotientCanon> {
    let before = *input;
    if keyword(input, "canon").is_err() {
        *input = before;
        return crate::lexeme::refuse();
    }
    symbol(input, ":")?;
    let predicate = ident(input)?;
    let mut obligation = |kind: &str| -> ModalResult<QuotientObligation> {
        keyword(input, kind)?;
        symbol(input, ":")?;
        let statement = formula(input)?;
        keyword(input, "by")?;
        let lemma = ident(input)?;
        Ok(QuotientObligation { statement, lemma })
    };
    let exists = obligation("canon_exists")?;
    let unique = obligation("canon_unique")?;
    Ok(QuotientCanon {
        predicate,
        exists,
        unique,
    })
}

/// The clauses a clause's left side writes, `&&`-separated: one statement each, in the order
/// written, so a clause's premises are the list its elimination reads one given per clause of.
fn conjunction(stated: Formula) -> Vec<Formula> {
    match stated {
        Formula::And(left, right) => {
            let mut all = conjunction(*left);
            all.extend(conjunction(*right));
            all
        }
        other => vec![other],
    }
}

/// The measure a `decreasing` clause states: one `Z`-valued expression, or the comma-separated tuple
/// of them the order compares lexicographically. A parenthesised single expression is the one
/// expression it always was.
fn measure(input: &mut &str) -> ModalResult<Measure> {
    let parenthesised = symbol(input, "(").is_ok();
    let mut components = vec![term(input)?];
    while symbol(input, ",").is_ok() {
        components.push(term(input)?);
    }
    if parenthesised {
        symbol(input, ")")?;
    }
    Ok(Measure { components })
}

/// What a `decreasing` clause names: `R well-founded by W` for a stated relation, or a measure.
fn decreasing(input: &mut &str) -> ModalResult<Decreasing> {
    let before = *input;
    if let Ok(relation) = ident(input)
        && keyword(input, "well-founded").is_ok()
    {
        keyword(input, "by")?;
        let well_founded = ident(input)?;
        return Ok(Decreasing::Relation(RelationDecrease {
            relation,
            well_founded,
        }));
    }
    *input = before;
    Ok(Decreasing::Measure(measure(input)?))
}

/// `def Subset(A, B) = all x in A: x in B` is a macro, and `def F(l : List) : Int = match l with …`
/// a definition by recursion. Its `decreasing` clause states `k`, `(m, n)` or `R well-founded by W`.
fn definition(input: &mut &str) -> ModalResult<Decl> {
    let name = ident(input)?;
    let params = parameters(input)?;
    let result = match symbol(input, ":") {
        Ok(()) => Some(sort_name(input)?),
        Err(_) => None,
    };
    let decreasing = if keyword(input, "decreasing").is_ok() {
        Some(decreasing(input)?)
    } else {
        None
    };
    let body_start = *input;
    if symbol(input, "=").is_ok() && keyword(input, "match").is_ok() {
        let matched = ident(input)?;
        keyword(input, "with")?;
        let arms = arms(input, result.is_none())?;
        return Ok(Decl::Function(Function {
            name,
            params,
            result,
            matched,
            decreasing,
            arms,
        }));
    }
    *input = body_start;
    if result.is_some() {
        symbol(input, "=")?;
        return Ok(Decl::Def(Def {
            name,
            params,
            result,
            body: Body::Term(term(input)?),
        }));
    }
    Ok(Decl::Def(macro_body(input, name, params, result)?))
}

/// The `= formula` or `= term` a macro is: the parser reads a body formula-first, and a body that is
/// no statement is a term.
fn macro_body(
    input: &mut &str,
    name: String,
    params: Vec<Param>,
    result: Option<SortName>,
) -> ModalResult<Def> {
    symbol(input, "=")?;
    Ok(Def {
        name,
        params,
        result,
        body: body(input)?,
    })
}

/// The statement or term an arm yields: a definition that writes no result sort states statements and
/// one that writes a sort yields terms, so the arm's kind is the declaration's. `|` separates arms, so
/// neither production takes a union here.
fn arm_body(input: &mut &str, predicate: bool) -> ModalResult<Body> {
    if predicate {
        return Ok(Body::Formula(formula_without_union(input)?));
    }
    Ok(Body::Term(term_without_union(input)?))
}

fn body(input: &mut &str) -> ModalResult<Body> {
    let before = *input;
    Ok(match formula(input) {
        Ok(formula) => Body::Formula(formula),
        Err(_) => {
            *input = before;
            Body::Term(term(input)?)
        }
    })
}

/// One arm per line, each `| constructor(binders…) => term` or, for a defined predicate, `=>
/// formula`. A constructor of no field writes no parentheses, as a declaration's does, and the
/// binders are one per field in the same order.
fn arms(input: &mut &str, predicate: bool) -> ModalResult<Vec<Arm>> {
    let mut all = Vec::new();
    while symbol(input, "|").is_ok() {
        let constructor = word(input)?;
        let mut patterns = Vec::new();
        if symbol(input, "(").is_ok() {
            patterns = comma_list(pattern)(input)?;
            symbol(input, ")")?;
        }
        symbol(input, "=>")?;
        let body = arm_body(input, predicate)?;
        all.push(Arm::new(constructor, patterns, body));
    }
    if all.is_empty() {
        return crate::lexeme::refuse();
    }
    Ok(all)
}

fn lemma_body(input: &mut &str, origin: &str, name: String) -> ModalResult<Decl> {
    let params = parameters(input)?;
    let _ = symbol(input, ":");
    let given = repeat(0.., premise)
        .fold(Vec::new, |mut all: Vec<Given>, next| {
            all.push(next);
            all
        })
        .parse_next(input)?;
    let (prove, source, proof) = clauses(input, origin)?;
    let body = match (proof, source) {
        (Some(proof), None) => LemmaBody::Proof(proof),
        (None, Some(source)) => LemmaBody::Import(source),
        (Some(proof), Some(source)) => LemmaBody::Both { proof, source },
        (None, None) => return crate::lexeme::refuse(),
    };
    Ok(Decl::Lemma(Lemma {
        name,
        params,
        given,
        prove,
        body,
    }))
}

/// `prove:`, `source:` and `proof:`, at most one of each and in any order. A lemma with no `prove:`
/// is no lemma at all, and one with neither a `source:` nor a `proof:` is the refusal it already was.
fn clauses(
    input: &mut &str,
    origin: &str,
) -> ModalResult<(Formula, Option<Source>, Option<Proof>)> {
    let mut prove = None;
    let mut attribution = None;
    let mut proof_block = None;
    loop {
        if prove.is_none() && keyword(input, "prove").is_ok() {
            symbol(input, ":")?;
            prove = Some(formula(input)?);
        } else if attribution.is_none() && keyword(input, "source").is_ok() {
            symbol(input, ":")?;
            attribution = Some(source(input, origin)?);
        } else if proof_block.is_none() && keyword(input, "proof").is_ok() {
            symbol(input, ":")?;
            proof_block = Some(proof(input)?);
        } else {
            break;
        }
    }
    match prove {
        Some(prove) => Ok((prove, attribution, proof_block)),
        None => crate::lexeme::refuse(),
    }
}

/// `axiom Perm_refl : all xs in Seq Int: Perm(xs, xs)`: a statement the tree takes as true. It is a
/// lemma with no premises and no proof, so a citation reads it exactly as one; a parameter is the
/// predicate an induction principle is stated over, which is what `Seq_induction` needs.
fn axiom_declaration(input: &mut &str) -> ModalResult<Lemma> {
    let name = ident(input)?;
    let params = parameters(input)?;
    symbol(input, ":")?;
    Ok(Lemma {
        name,
        params,
        given: Vec::new(),
        prove: formula(input)?,
        body: LemmaBody::Axiom,
    })
}

/// `(a : Int, b, P/1)`: a value parameter may declare its sort, and one that does not keeps a `?n`
/// the elaboration pins at its first use. A predicate parameter writes its arity instead, and one
/// parameter is one kind: a list that writes neither is refused rather than read as no list.
fn parameters(input: &mut &str) -> ModalResult<Vec<Param>> {
    if symbol(input, "(").is_err() {
        return Ok(Vec::new());
    }
    if symbol(input, ")").is_ok() {
        return Ok(Vec::new());
    }
    let raw = comma_list(|i: &mut &str| {
        let name = ident(i)?;
        if symbol(i, "/").is_ok() {
            return Ok((name, Some(decimal(i)? as usize), None));
        }
        let sort = match symbol(i, ":") {
            Ok(()) => Some(sort_name(i)?),
            Err(_) => None,
        };
        Ok((name, None, sort))
    })(input)?;
    if raw.is_empty() {
        return crate::lexeme::refuse();
    }
    symbol(input, ")")?;
    Ok(raw
        .into_iter()
        .map(|(name, arity, sort)| match arity {
            Some(arity) => Param::Predicate { name, arity },
            None => Param::Value { name, sort },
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

fn proof(input: &mut &str) -> ModalResult<Proof> {
    let mut locals = Vec::new();
    loop {
        let before = *input;
        match local(input) {
            Ok(def) => locals.push(def),
            Err(_) => {
                *input = before;
                break;
            }
        }
    }
    Ok(Proof {
        locals,
        steps: steps(input)?,
    })
}

fn local(input: &mut &str) -> ModalResult<Def> {
    keyword(input, "let")?;
    let name = ident(input)?;
    let params = parameters(input)?;
    macro_body(input, name, params, None)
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
    let nested = match &base {
        Justification::Rule { rule, .. } => rule.blocks(),
        _ => 0,
    };
    let mut blocks = Vec::with_capacity(nested);
    for _ in 0..nested {
        let before = *input;
        match proof(input) {
            Ok(proof) if proof.steps.is_empty() && proof.locals.is_empty() => {
                *input = before;
                break;
            }
            Ok(proof) => {
                keyword(input, "end")?;
                blocks.push(proof);
            }
            Err(_) => {
                *input = before;
                break;
            }
        }
    }
    let justification = match base {
        Justification::Rule {
            rule,
            refs,
            arguments,
            ..
        } if nested > 0 => Justification::Block {
            rule,
            refs,
            blocks,
            arguments,
        },
        other => other,
    };
    Ok(Step {
        number,
        statement,
        justification,
    })
}

fn justification(input: &mut &str) -> ModalResult<Justification> {
    let name = word(input)?;
    if let Some(primitive) = PrimitiveId::invoked(&name) {
        let mut refs = Vec::new();
        if symbol(input, "(").is_ok() {
            for item in comma_list(rule_item)(input)? {
                let Either::Reference(reference) = item else {
                    return refuse();
                };
                refs.push(reference);
            }
            symbol(input, ")")?;
        }
        return Ok(Justification::Invoked { primitive, refs });
    }
    if let Some(rule) = Rule::of_spelling(&name) {
        let mut refs = Vec::new();
        let mut arguments = Vec::new();
        if symbol(input, "(").is_ok() {
            for item in comma_list(rule_item)(input)? {
                push(&item, &mut refs, &mut arguments);
            }
            symbol(input, ")")?;
        }
        let mut terms = Vec::new();
        while let Ok(()) = symbol(input, "[") {
            terms.push(term(input)?);
            symbol(input, "]")?;
        }
        return Ok(Justification::Rule {
            rule,
            refs,
            terms,
            arguments,
        });
    }
    symbol(input, "(")?;
    let mut refs = Vec::new();
    let mut arguments = Vec::new();
    for item in comma_list(rule_item)(input)? {
        push(&item, &mut refs, &mut arguments);
    }
    symbol(input, ")")?;
    Ok(Justification::Cite {
        lemma: name,
        refs,
        arguments,
    })
}

/// One item of a rule's or a citation's parenthesis list: a step it reads, or a `param = value` it
/// supplies. A schema parameter is written the same way in both.
fn rule_item(input: &mut &str) -> ModalResult<Either> {
    let before = *input;
    match opt(argument).parse_next(input)? {
        Some(argument) => Ok(Either::Argument(argument)),
        None => {
            *input = before;
            Ok(Either::Reference(reference(input)?))
        }
    }
}

enum Either {
    Reference(Ref),
    Argument(Argument),
}

fn push(item: &Either, refs: &mut Vec<Ref>, arguments: &mut Vec<Argument>) {
    match item {
        Either::Reference(reference) => refs.push(reference.clone()),
        Either::Argument(argument) => arguments.push(argument.clone()),
    }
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

/// `crate::a::B`, `self::a::B`, `super::B`, `super::super::a::B`.
fn use_path(input: &mut &str) -> ModalResult<Path> {
    let start = if keyword(input, "crate").is_ok() {
        symbol(input, "::")?;
        Start::Crate
    } else if keyword(input, "self").is_ok() {
        symbol(input, "::")?;
        Start::This
    } else {
        let mut times = 0;
        while keyword(input, "super").is_ok() {
            symbol(input, "::")?;
            times += 1;
        }
        if times == 0 {
            return crate::lexeme::refuse();
        }
        Start::Up(times)
    };
    let mut segments = vec![component(input)?];
    while symbol(input, "::").is_ok() {
        segments.push(component(input)?);
    }
    Ok(Path { start, segments })
}

#[cfg(test)]
mod tests {
    use ast::{Decl, Justification, LemmaBody, Ref, Value};

    use super::parse_file;

    /// A definition by structural recursion round-trips: the typed parameters, the result sort, the
    /// matched parameter, and one arm per constructor with the fields it binds and the term it yields.
    #[test]
    fn a_definition_by_structural_recursion_prints_what_it_parsed() {
        let source = "def Length(l : List) : Int =\n  match l with\n  | nil => 0\n  | cons(x, xs) => 1 + Length(xs)\n";
        let declarations = parse_file(source).expect("a file");
        let Decl::Function(function) = &declarations[0] else {
            panic!("a definition by structural recursion");
        };
        assert_eq!(function.name, "Length");
        assert_eq!(function.matched, "l");
        assert_eq!(
            function.result.as_ref().map(ToString::to_string).as_deref(),
            Some("Int")
        );
        assert_eq!(function.arms.len(), 2);
        assert_eq!(function.arms[1].constructor, "cons");
        assert_eq!(function.arms[1].binders, ["x", "xs"]);
        let printed = ast::render(&declarations);
        assert_eq!(printed, format!("{source}\n"));
        assert_eq!(
            parse_file(&printed).expect("the printed form"),
            declarations
        );
    }

    /// A rule's parenthesis list holds the steps it reads and the schema argument it supplies, in
    /// one shape: `data_induction(1, 2, P = ...)` names the predicate the principle uses.
    #[test]
    fn data_induction_takes_its_predicate_argument() {
        let source = "lemma Every_sequence_is_itself:\n\
                      \x20 prove: all xs in Seq Int: xs = xs\n\
                      \x20 proof:\n\
                      \x20   1. all xs in Seq Int: xs = xs by data_induction(1, 2, P = z = z)\n";
        let declarations = parse_file(source).expect("a file");
        let Decl::Lemma(lemma) = &declarations[0] else {
            panic!("a lemma");
        };
        let LemmaBody::Proof(proof) = &lemma.body else {
            panic!("a proof");
        };
        let Justification::Rule {
            rule,
            refs,
            arguments,
            ..
        } = &proof.steps[0].justification
        else {
            panic!("a rule");
        };
        assert_eq!(rule.spelling(), "data_induction");
        assert_eq!(refs, &[Ref::Step(1), Ref::Step(2)]);
        assert_eq!(arguments.len(), 1);
        assert_eq!(arguments[0].param, "P");
        match &arguments[0].value {
            Value::Formula(formula) => assert_eq!(formula.to_string(), "z = z"),
            other => panic!("{other:?}"),
        }
        assert_eq!(
            proof.steps[0].justification.to_string(),
            "data_induction(1, 2, P = z = z)"
        );
    }

    /// A rule's terms stand after its parenthesis list, whatever the list holds, so the printed form
    /// of a step that carries both parses back to the justification it came from.
    #[test]
    fn a_rule_prints_its_terms_after_the_argument_list() {
        let source = "lemma Terms_after_the_list:\n\
                      \x20 prove: all xs in Seq Int: xs = xs\n\
                      \x20 proof:\n\
                      \x20   1. all xs in Seq Int: xs = xs by data_induction(1, 2, P = z = z) [3]\n";
        let declarations = parse_file(source).expect("a file");
        let Decl::Lemma(lemma) = &declarations[0] else {
            panic!("a lemma");
        };
        let LemmaBody::Proof(proof) = &lemma.body else {
            panic!("a proof");
        };
        let written = proof.steps[0].justification.to_string();
        assert_eq!(written, "data_induction(1, 2, P = z = z) [3]");
        let again = parse_file(&format!(
            "lemma Again:\n  prove: all xs in Seq Int: xs = xs\n  proof:\n    \
             1. all xs in Seq Int: xs = xs by {written}\n"
        ))
        .expect("the printed form");
        let Decl::Lemma(again) = &again[0] else {
            panic!("a lemma");
        };
        let LemmaBody::Proof(again) = &again.body else {
            panic!("a proof");
        };
        assert_eq!(again.steps[0].justification, proof.steps[0].justification);
    }

    /// A rule that reads a block prints the argument it carries, so the printed form is the step
    /// that was written, whatever the checker then makes of it.
    #[test]
    fn a_block_rule_prints_the_argument_it_carries() {
        let source = "lemma Blocked:\n\
                      \x20 prove: all x in Z: x = x\n\
                      \x20 proof:\n\
                      \x20   1. all x in Z: x = x by all_intro(P = z = z)\n\
                      \x20     2. x in Z by intro\n\
                      \x20     3. x = x by eq_refl\n\
                      \x20     end\n";
        let printed = ast::render(&parse_file(source).expect("a file"));
        assert!(printed.contains("by all_intro(P = z = z)"), "{printed}");
        assert_eq!(
            ast::render(&parse_file(&printed).expect("the printed form")),
            printed
        );
    }
}
