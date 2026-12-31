//! The Troth front end: source text to the tree that `trothck` checks, and a reference interpreter.

pub mod approved;
pub mod ast;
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

use diag::{Diag, Span};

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
    on_big_stack(|| compile_file(&parser::parse(src).map_err(|d| vec![d])?, src))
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
