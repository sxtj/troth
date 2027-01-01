//! Diagnostics: a stable code, a message and a source span.

use crate::lexer::misleads;
use std::fmt::Write;
use std::ops::Range;

/// Byte offsets into the source. If that is several files, into the text of `Sources`.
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

/// The files of a program as one text, so that a `Span` also says which file it is in.
pub struct Sources {
    /// With a line break between two files, so that the end of one isn't the start of the next.
    pub text: String,
    /// The name of each file, and where it is in `text`. There is at least one.
    pub files: Vec<(String, Range<usize>)>,
}

impl Sources {
    /// From names and texts.
    pub fn new(files: Vec<(String, String)>) -> Sources {
        let mut all = Sources { text: String::new(), files: vec![] };
        for (name, text) in files {
            if !all.files.is_empty() {
                all.text.push('\n');
            }
            let start = all.text.len();
            all.text += &text;
            all.files.push((name, start..all.text.len()));
        }
        all
    }

    /// The file that a span is in, its text, and the span in that text.
    pub fn at(&self, span: Span) -> (&str, &str, Span) {
        let file = self.files.iter().rfind(|(_, part)| part.start <= span.start);
        let (name, part) = file.expect("the first file starts at 0");
        let span = Span { start: span.start - part.start, end: span.end - part.start };
        (name, &self.text[part.clone()], span)
    }

    /// `file:line:col`
    pub fn position(&self, span: Span) -> String {
        let (file, src, span) = self.at(span);
        let (line, col) = line_col(src, span.start);
        format!("{file}:{line}:{col}")
    }

    /// All names, for a message.
    pub fn names(&self) -> String {
        self.files.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(" + ")
    }

    pub fn render(&self, d: &Diag) -> String {
        let (file, src, span) = self.at(d.span);
        render(file, src, &Diag { span, ..d.clone() })
    }

    /// Like the function `json`. Several files are listed, and each diagnostic says which one it is in.
    pub fn json(&self, status: &str, diags: &[Diag]) -> String {
        let names: Vec<String> = self.files.iter().map(|(name, _)| quote(name)).collect();
        let files = if names.len() > 1 { format!("\"files\":[{}],", names.join(",")) } else { String::new() };
        answer(status, &files, diags, |d| self.json_place(d.span))
    }

    /// Like the function `json_place`, with the file only if there are several.
    pub fn json_place(&self, span: Span) -> String {
        let (file, src, span) = self.at(span);
        json_place(Some(file).filter(|_| self.files.len() > 1), src, span)
    }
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
    let file = file.map_or(String::new(), |file| format!("\"file\":{},", quote(file)));
    answer(status, &file, diags, |d| json_place(None, src, d.span))
}

fn answer(status: &str, files: &str, diags: &[Diag], place: impl Fn(&Diag) -> String) -> String {
    let item =
        |d: &Diag| format!("{{\"code\":{},\"message\":{},{}}}", quote(d.code), quote(&d.message), place(d));
    let items: Vec<String> = diags.iter().map(item).collect();
    format!("{{\"status\":{},{files}\"diagnostics\":[{}]}}", quote(status), items.join(","))
}

/// `"line":..,"col":..,"end_line":..,"end_col":..`, after the file if there is one to name.
pub fn json_place(file: Option<&str>, src: &str, span: Span) -> String {
    let ((line, col), (end_line, end_col)) = (line_col(src, span.start), line_col(src, span.end));
    let file = file.map_or(String::new(), |file| format!("\"file\":{},", quote(file)));
    format!("{file}\"line\":{line},\"col\":{col},\"end_line\":{end_line},\"end_col\":{end_col}")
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
