//! Source text to tokens.

use crate::diag::{Res, Span, err};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Int(i128),
    Name(String),
    /// A keyword or punctuation.
    Sym(&'static str),
    Eof,
}

const KEYWORDS: [&str; 24] = [
    "fn",
    "spec",
    "struct",
    "let",
    "mut",
    "if",
    "else",
    "while",
    "return",
    "assert",
    "prove",
    "true",
    "false",
    "as",
    "requires",
    "ensures",
    "invariant",
    "decreases",
    "forall",
    "exists",
    "in",
    "result",
    "old",
    "permutation",
];

/// Longer ones first.
const PUNCTUATION: [&str; 28] = [
    "==>", "..", "->", "==", "!=", "<=", ">=", "&&", "||", "(", ")", "{", "}", "[", "]", ",", ":", ";", ".",
    "=", "<", ">", "+", "-", "*", "/", "%", "!",
];

/// The last token is always `Eof`.
pub fn lex(src: &str) -> Res<Vec<(Tok, Span)>> {
    let mut toks = vec![];
    let mut pos = 0;
    while let Some(c) = src[pos..].chars().next() {
        let rest = &src[pos..];
        let word_len = rest.bytes().take_while(|b| b.is_ascii_alphanumeric() || *b == b'_').count();
        let mut span = Span { start: pos, end: pos + word_len };
        let tok = if c.is_whitespace() {
            pos += c.len_utf8();
            continue;
        } else if rest.starts_with("//") {
            pos += rest.find('\n').unwrap_or(rest.len());
            continue;
        } else if c.is_ascii_digit() {
            Tok::Int(number(&rest[..word_len], span)?)
        } else if word_len > 0 {
            let word = &rest[..word_len];
            match KEYWORDS.iter().find(|k| **k == word) {
                Some(k) => Tok::Sym(k),
                None => Tok::Name(word.into()),
            }
        } else if let Some(p) = PUNCTUATION.iter().find(|p| rest.starts_with(**p)) {
            span.end = pos + p.len();
            Tok::Sym(p)
        } else {
            span.end = pos + c.len_utf8();
            return err("unexpected-character", span, format!("unexpected character {c:?}"));
        };
        pos = span.end;
        toks.push((tok, span));
    }
    toks.push((Tok::Eof, Span { start: pos, end: pos }));
    Ok(toks)
}

fn number(word: &str, span: Span) -> Res<i128> {
    let (digits, radix) = match word.strip_prefix("0x") {
        Some(hex) => (hex, 16),
        None => (word, 10),
    };
    let digits = digits.replace('_', "");
    if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
        return err("bad-number", span, format!("`{word}` isn't a number"));
    }
    i128::from_str_radix(&digits, radix)
        .or_else(|_| err("literal-out-of-range", span, "this literal is too large for any type"))
}
