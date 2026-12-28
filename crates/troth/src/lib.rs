//! The Troth surface compiler: source text to Troth Core, and a reference interpreter.

pub mod ast;
pub mod checker;
pub mod diag;
pub mod r#gen;
pub mod interp;
pub mod lexer;
pub mod lower;
pub mod mutate;
pub mod parser;
pub mod report;
pub mod sample;
pub mod sha256;
pub mod types;
pub mod verify;

use diag::{Diag, Span};

pub struct Compiled {
    pub program: types::Program,
    /// `core[i]` is the lowering of `program.fns[i]`.
    pub core: troth_core::Prog,
    /// The source position of every statement label in `core`.
    pub spans: Vec<Span>,
    /// `names[i][x]` is what variable `x` of `core[i]` is in the source, such as `p.x`, `old(a)` for
    /// the parameter behind a `mut a`, or `result.0`. Temporaries are called `tmp7`.
    pub names: Vec<Vec<String>>,
}

impl Compiled {
    /// Whether verifying function `i` also shows that it returns.
    pub fn is_total(&self, i: usize) -> bool {
        self.core[i].dec.is_some()
    }
}

pub fn compile(src: &str) -> Result<Compiled, Vec<Diag>> {
    on_big_stack(|| {
        let file = parser::parse(src).map_err(|d| vec![d])?;
        let program = types::check(&file)?;
        let (core, spans, names) = lower::lower(&program).map_err(|d| vec![d])?;
        Ok(Compiled { program, core, spans, names })
    })
}

/// The stack of the calling thread may be too small for the recursion that the limits allow.
fn on_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let thread = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, f);
        thread.expect("can't start a thread").join().unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}
