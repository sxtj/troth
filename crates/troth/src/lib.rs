//! The Troth front end: source text to the tree that `trothck` checks, and a reference interpreter.

pub mod approved;
pub mod ast;
pub mod cache;
pub mod checker;
pub mod diag;
pub mod r#gen;
pub mod interp;
pub mod lexer;
pub mod limits;
pub mod mutate;
pub mod native;
pub mod parser;
pub mod report;
pub mod sample;
pub mod sha256;
mod sink;
pub mod step;
pub mod tree;
pub mod types;
mod unread;
pub mod verify;

use diag::{Diag, Sources, Span};

pub struct Compiled {
    pub program: types::Program,
    /// `tree[i]` is `program.fns[i]`.
    pub tree: troth_core::source::Prog,
    /// The source position of every label in `tree`.
    pub spans: Vec<Span>,
    /// `names[i][x]` is what core variable `x` of function `i` is in the source.
    pub names: Vec<Vec<String>>,
    /// Whether a contract of function `i` has an index, about which it has to prove more than it says.
    pub indexed: Vec<bool>,
}

impl Compiled {
    /// Whether verifying function `i` also shows that it returns.
    pub fn is_total(&self, i: usize) -> bool {
        self.tree[i].dec.is_some()
    }
}

pub fn compile(src: &str) -> Result<Compiled, Vec<Diag>> {
    compile_files(&Sources::new(vec![(String::new(), src.into())]))
}

/// Compiles all files as one program. The spans, also those of errors, are positions in `sources.text`.
pub fn compile_files(sources: &Sources) -> Result<Compiled, Vec<Diag>> {
    on_big_stack(|| {
        let file = parser::parse_files(sources).map_err(|d| vec![d])?;
        compile_file(&file, &sources.text).map_err(|mut diags| {
            if sources.files.len() > 1 {
                diags.iter_mut().for_each(|d| say_where(&file, sources, d));
            }
            diags
        })
    })
}

/// If another item has the name of this one, says where that is, because it may be in another file.
fn say_where(file: &ast::File, sources: &Sources, d: &mut Diag) {
    let names = file.structs.iter().map(|s| &s.name).chain(file.enums.iter().map(|e| &e.name));
    let names = names.chain(file.fns.iter().map(|f| &f.name)).chain(file.specs.iter().map(|f| &f.name));
    let names: Vec<_> = names.chain(file.consts.iter().map(|c| &c.name)).collect();
    if d.code == "duplicate-name"
        && let Some(this) = names.iter().find(|n| n.span == d.span)
        && let Some(other) = names.iter().find(|n| n.name == this.name && n.span != d.span)
    {
        d.message += &format!(", at {}", sources.position(other.span));
    }
}

fn compile_file(file: &ast::File, src: &str) -> Result<Compiled, Vec<Diag>> {
    let program = types::check(file)?;
    let tree::Tree { prog, spans, names, indexed } = tree::tree(&program, src).map_err(|d| vec![d])?;
    Ok(Compiled { program, tree: prog, spans, names, indexed })
}

/// The stack of the calling thread may be too small for the recursion that the limits allow.
fn on_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let thread = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, f);
        thread.expect("can't start a thread").join().unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}
