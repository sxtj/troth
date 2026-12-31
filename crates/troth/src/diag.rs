//! Diagnostics: a stable code, a message and a source span.

use crate::lexer::misleads;
use std::fmt::Write;

/// Byte offsets into the source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn to(self, last: Span) -> Span {
        Span { start: self.start, end: last.end }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diag {
    pub code: &'static str,
    pub message: String,
    pub span: Span,
}

pub type Res<T> = Result<T, Diag>;

pub fn err<T>(code: &'static str, span: Span, message: impl Into<String>) -> Res<T> {
    Err(Diag { code, message: message.into(), span })
}

/// Line and column in characters, both from 1.
pub fn line_col(src: &str, pos: usize) -> (usize, usize) {
    let before = &src[..pos];
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    (before.matches('\n').count() + 1, before[line_start..].chars().count() + 1)
}

/// `file:line:col: error[code]: message`, then the source line with the span underlined.
pub fn render(file: &str, src: &str, d: &Diag) -> String {
    let (line, col) = line_col(src, d.span.start);
    let text = src.lines().nth(line - 1).unwrap_or("");
    // The program must not control the terminal.
    let text: String = text
        .chars()
        .map(|c| if c != '\t' && misleads(c) { char::REPLACEMENT_CHARACTER } else { c })
        .collect();
    let width = src[d.span.start..d.span.end].lines().next().unwrap_or("").chars().count().max(1);
    let pad: String = text.chars().take(col - 1).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
    let Diag { code, message, .. } = d;
    format!("{file}:{line}:{col}: error[{code}]: {message}\n    {text}\n    {pad}{}\n", "^".repeat(width))
}

/// `{"status":..,"diagnostics":[..]}` on one line, with the file if it isn't the program.
pub fn json(status: &str, file: Option<&str>, src: &str, diags: &[Diag]) -> String {
    let items: Vec<String> = diags
        .iter()
        .map(|d| {
            let ((line, col), (end_line, end_col)) =
                (line_col(src, d.span.start), line_col(src, d.span.end));
            format!(
                "{{\"code\":{},\"message\":{},\"line\":{line},\"col\":{col},\"end_line\":{end_line},\"end_col\":{end_col}}}",
                quote(d.code),
                quote(&d.message)
            )
        })
        .collect();
    let file = file.map_or(String::new(), |file| format!("\"file\":{},", quote(file)));
    format!("{{\"status\":{},{file}\"diagnostics\":[{}]}}", quote(status), items.join(","))
}

/// In place of `json` if there is no answer, because the command itself went wrong.
pub fn no_answer_json(message: &str) -> String {
    format!("{{\"status\":\"failed\",\"message\":{},\"diagnostics\":[]}}", quote(message))
}

pub fn quote(s: &str) -> String {
    let mut out = String::from('"');
    for c in s.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            c if c.is_control() => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out + "\""
}
