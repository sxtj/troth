//! The programs in `frontend/`, as native ones, against the Rust that the compiler uses. `proofs.rs` proves their contracts, which don't
//! mention it.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use troth::ast::{self, BinOp, ExprKind as E, StmtKind as S, TypeKind};
use troth::checker::Checker;
use troth::diag::Span;
use troth::lexer::{Tok, lex};
use troth::limits::{self, Limits};
use troth::native;

/// Reads a text in each line, as numbers. Prints what `main` of the lexer returns, and what the one of the parser does for its tokens.
const MAIN: &str = r#"
/// Only the first `n` elements of arrays.
fn show(vs: &[Val], n: i128) -> String {
    let show = |v: &Val| match v {
        Val::Int(n) => n.to_string(),
        Val::Arr(ns) => ns.iter().take(n as usize).map(|n| n.to_string()).collect::<Vec<_>>().join(","),
    };
    vs.iter().map(show).collect::<Vec<_>>().join(";")
}

fn main() {
    // The memory of what `call` returns counts until the end.
    on_stack(1 << 40, || {
        for line in std::io::stdin().lines() {
            let text = line.unwrap().split(' ').filter(|n| *n != "").map(|n| n.parse().unwrap()).collect();
            let tokens = p0::call(0, &[Val::Arr(text)]).unwrap_or_else(|e| panic!("{e}"));
            println!("{}", show(&tokens, tokens[3].int()));
            let Val::Arr(kinds) = &tokens[0] else { panic!() };
            // Without white space, comments and what comes after the last one, but with the end.
            let kinds = kinds.iter().copied().filter(|k| *k > 2).chain([0]).collect();
            let tree = p1::call(0, &[Val::Arr(kinds)]).unwrap_or_else(|e| panic!("{e}"));
            println!("{}", show(&tree, tree[6].int()));
        }
    }).unwrap();
}
"#;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The numbers that a program gives names to.
fn constants(src: &str) -> HashMap<String, u64> {
    let consts = src.split("const ").skip(1).filter_map(|c| c.split_once(';')?.0.split_once(": u8 = "));
    consts.map(|(name, n)| (name.to_string(), n.parse().unwrap())).collect()
}

/// Kind, start and end of each token but white space and comments, or an error and its position.
type Tokens = Result<Vec<(u64, u64, u64)>, (u64, u64)>;

fn rust(src: &str, named: &HashMap<String, u64>) -> Tokens {
    let toks = lex(src).map_err(|d| {
        let name = match d.code {
            "control-character" => "CONTROL",
            "unexpected-character" => "UNEXPECTED",
            "bad-byte" => "BAD_BYTE",
            "bad-number" => "BAD_NUMBER",
            "literal-out-of-range" => "TOO_LARGE",
            code => panic!("{code}"),
        };
        (named[name], d.span.start as u64)
    })?;
    let kind = |t: &Tok, text: &str| match t {
        Tok::Int(_) if text.starts_with('b') => named["BYTE"],
        Tok::Int(n) if n.to_string() == text => named["PLAIN"],
        Tok::Int(_) => named["NUMBER"],
        Tok::Name(name) => named[if name == "len" { "LEN" } else { "NAME" }],
        Tok::Sym("==>") => named["IMPLIES"],
        Tok::Sym("=>") => named["ARROW"],
        Tok::Sym(s) => match *s.as_bytes() {
            [c] => c.into(),
            [c, _] if c.is_ascii_punctuation() => 128 + u64::from(c),
            _ => named[&s.to_uppercase()],
        },
        Tok::Eof => unreachable!(),
    };
    let toks = &toks[..toks.len() - 1];
    Ok(toks.iter().map(|(t, s)| (kind(t, &src[s.start..s.end]), s.start as u64, s.end as u64)).collect())
}

/// The parts between semicolons, each with its numbers.
fn numbers(line: &str) -> Vec<Vec<u64>> {
    line.split(';').map(|p| p.split(',').filter_map(|n| n.parse().ok()).collect()).collect()
}

fn troth(line: &str, named: &HashMap<String, u64>) -> Tokens {
    let [kinds, starts, ends, _, _, error, at] = &numbers(line)[..] else { panic!("{line}") };
    if error[0] != 0 {
        return Err((error[0], at[0]));
    }
    let all = (0..kinds.len()).map(|i| (kinds[i], starts[i], ends[i]));
    Ok(all.filter(|t| t.0 != named["SPACE"] && t.0 != named["COMMENT"]).collect())
}

/// A syntax tree of either parser: what the node is, its place in the text if the one in Rust knows it, and its parts.
#[derive(Debug, PartialEq)]
struct Node(String, Option<Span>, Vec<Node>);

fn node(what: impl Into<String>, span: Span, parts: Vec<Node>) -> Node {
    Node(what.into(), Some(span), parts)
}

fn group(what: impl Into<String>, parts: Vec<Node>) -> Node {
    Node(what.into(), None, parts)
}

fn ident(i: &ast::Ident) -> Node {
    node(format!("name {}", i.name), i.span, vec![])
}

fn ty(t: &ast::Type) -> Node {
    match &t.kind {
        TypeKind::Name(name) => node(format!("type {name}"), t.span, vec![]),
        TypeKind::Array(e) => node("array type", t.span, vec![ty(e)]),
        TypeKind::Tuple(ts) => node("tuple type", t.span, ts.iter().map(ty).collect()),
    }
}

fn exprs(es: &[ast::Expr]) -> Vec<Node> {
    es.iter().map(expr).collect()
}

fn expr(e: &ast::Expr) -> Node {
    let (what, parts) = match &e.kind {
        E::Int(n) => (format!("int {n}"), vec![]),
        E::Bool(b) => (format!("{b}"), vec![]),
        E::Name(name) => (format!("variable {name}"), vec![]),
        E::Result => ("result".into(), vec![]),
        E::Old(x) => ("old".into(), vec![ident(x)]),
        E::Final(x) => ("final".into(), vec![ident(x)]),
        E::Borrow(a) => ("borrow".into(), vec![expr(a)]),
        E::Neg(a) => ("minus".into(), vec![expr(a)]),
        E::Not(a) => ("not".into(), vec![expr(a)]),
        E::Bin(op, a, b) => (format!("{op:?}"), vec![expr(a), expr(b)]),
        E::As(a, t) => ("as".into(), vec![expr(a), ty(t)]),
        E::Field(a, x) => ("field".into(), vec![expr(a), ident(x)]),
        E::TupleField(a, i) => (format!("component {i}"), vec![expr(a)]),
        E::Index(a, i) => ("index".into(), vec![expr(a), expr(i)]),
        E::Len(a) => ("len".into(), vec![expr(a)]),
        E::Call(f, args) => ("call".into(), vec![ident(f), group("list", exprs(args))]),
        E::Tuple(es) => ("tuple".into(), exprs(es)),
        E::Array(es) => ("array".into(), exprs(es)),
        E::Fill(a, n) => ("fill".into(), vec![expr(a), expr(n)]),
        E::Struct(name, fields) => {
            let fields = fields.iter().map(|(x, e)| group("init", vec![ident(x), expr(e)]));
            ("struct".into(), vec![ident(name), group("list", fields.collect())])
        }
        E::Variant(of, variant, args) => {
            ("variant".into(), vec![ident(of), ident(variant), group("list", exprs(args))])
        }
        E::If(c, a, b) => {
            ("if".into(), [expr(c), block(a)].into_iter().chain(b.as_ref().map(block)).collect())
        }
        E::Match(value, arms) => {
            let arm = |a: &ast::Arm| {
                node("arm", a.span, a.pattern.iter().map(pattern).chain([block(&a.body)]).collect())
            };
            ("match".into(), vec![expr(value), group("list", arms.iter().map(arm).collect())])
        }
        E::Quant { forall, var, lo, hi, body } => {
            (format!("quantifier {forall}"), vec![ident(var), expr(lo), expr(hi), expr(body)])
        }
    };
    node(what, e.span, parts)
}

fn names(names: &[(bool, ast::Ident)]) -> Node {
    group("list", names.iter().map(|(mutable, x)| group(format!("mut {mutable}"), vec![ident(x)])).collect())
}

fn pattern(p: &ast::Pattern) -> Node {
    group("pattern", vec![ident(&p.of), ident(&p.variant), names(&p.names)])
}

fn block(b: &ast::Block) -> Node {
    let tail = b.tail.iter().map(|e| expr(e));
    node(
        "block",
        b.span,
        vec![group("list", b.stmts.iter().map(stmt).collect()), group("tail", tail.collect())],
    )
}

fn option(p: Option<Node>) -> Node {
    group("option", p.into_iter().collect())
}

fn stmt(s: &ast::Stmt) -> Node {
    let (what, parts) = match &s.kind {
        S::Let(xs, t, e) => ("let", vec![names(xs), option(t.as_ref().map(ty)), expr(e)]),
        S::Assign(a, b) => ("assign", vec![expr(a), expr(b)]),
        S::Expr(e) => ("value", vec![expr(e)]),
        S::Branch(e) => ("branch", vec![expr(e)]),
        S::While { cond, invariants, decreases, body } => {
            let less = option(decreases.as_ref().map(expr));
            ("while", vec![expr(cond), group("list", exprs(invariants)), less, block(body)])
        }
        S::Return(e) => ("return", vec![option(e.as_ref().map(expr))]),
        S::Assert(e) => ("assert", vec![expr(e)]),
        S::Prove(e) => ("prove", vec![expr(e)]),
    };
    node(what, s.span, parts)
}

fn parameters(ps: &[ast::Param]) -> Node {
    let one = |p: &ast::Param| {
        group(format!("mut {} ref {}", p.mutable, p.by_ref), vec![ident(&p.name), ty(&p.ty)])
    };
    group("list", ps.iter().map(one).collect())
}

fn file(f: &ast::File) -> Node {
    let consts = f.consts.iter().map(|c| group("const", vec![ident(&c.name), ty(&c.ty), expr(&c.value)]));
    let field = |(x, t): &(ast::Ident, ast::Type)| group("mut false ref false", vec![ident(x), ty(t)]);
    let fields = |s: &ast::Struct| group("list", s.fields.iter().map(field).collect());
    let structs = f.structs.iter().map(|s| group("struct", vec![ident(&s.name), fields(s)]));
    let case = |(x, ts): &(ast::Ident, Vec<ast::Type>)| {
        group("case", vec![ident(x), group("list", ts.iter().map(ty).collect())])
    };
    let enums = f
        .enums
        .iter()
        .map(|e| group("enum", vec![ident(&e.name), group("list", e.variants.iter().map(case).collect())]));
    let fns = f.fns.iter().map(|f| {
        let clauses = [&f.requires, &f.ensures].map(|c| group("list", exprs(c)));
        let mut parts = vec![ident(&f.name), parameters(&f.params), option(f.ret.as_ref().map(ty))];
        parts.extend(clauses);
        parts.extend([option(f.decreases.as_ref().map(expr)), block(&f.body)]);
        group("fn", parts)
    });
    let specs = f
        .specs
        .iter()
        .map(|f| group("spec", vec![ident(&f.name), parameters(&f.params), ty(&f.ret), expr(&f.body)]));
    group("file", consts.chain(structs).chain(enums).chain(fns).chain(specs).collect())
}

/// The arrays that the parser in Troth makes, as the tree that the one in Rust would make of the same nodes.
struct Tree<'a> {
    text: &'a str,
    toks: &'a [(Tok, Span)],
    /// `op`, `a`, `b`, `c`, `from` and `to`.
    parts: Vec<Vec<u64>>,
    ops: HashMap<u64, &'a str>,
}

impl Tree<'_> {
    fn op(&self, k: u64) -> &str {
        self.ops[&self.parts[0][k as usize]]
    }

    /// `a`, `b` and `c`.
    fn children(&self, k: u64) -> [u64; 3] {
        [1, 2, 3].map(|i| self.parts[i][k as usize])
    }

    /// The first token, and the one after the last.
    fn range(&self, k: u64) -> [usize; 2] {
        [4, 5].map(|i| self.parts[i][k as usize] as usize)
    }

    fn span(&self, k: u64) -> Span {
        let [from, to] = self.range(k);
        self.toks[from].1.to(self.toks[to - 1].1)
    }

    fn is(&self, token: usize, sym: &str) -> bool {
        matches!(self.toks[token].0, Tok::Sym(s) if s == sym)
    }

    fn ident(&self, token: usize) -> Node {
        let span = self.toks[token].1;
        node(format!("name {}", &self.text[span.start..span.end]), span, vec![])
    }

    fn int(&self, token: usize) -> i128 {
        let Tok::Int(n) = self.toks[token].0 else { panic!("token {token} isn't a number") };
        n
    }

    /// The items of a list, which has this name for all of them.
    fn items(&self, mut list: u64, name: &str) -> Vec<u64> {
        let mut items = vec![];
        while list != 0 {
            assert_eq!(self.op(list), name);
            let [item, before, _] = self.children(list);
            items.push(item);
            list = before;
        }
        items.reverse();
        items
    }

    fn list(&self, list: u64, name: &str, item: impl Fn(u64) -> Node) -> Node {
        group("list", self.items(list, name).into_iter().map(item).collect())
    }

    fn exprs(&self, list: u64) -> Vec<Node> {
        self.items(list, "EXPRS").into_iter().map(|k| self.expr(k)).collect()
    }

    fn option(&self, k: u64, read: impl Fn(u64) -> Node) -> Node {
        option((k != 0).then(|| read(k)))
    }

    fn ty(&self, k: u64) -> Node {
        let [a, ..] = self.children(k);
        let span = self.span(k);
        match self.op(k) {
            "A_TYPE" => node(format!("type {}", &self.text[span.start..span.end]), span, vec![]),
            "AN_ARRAY_TYPE" => node("array type", span, vec![self.ty(a)]),
            "A_TUPLE_TYPE" => {
                node("tuple type", span, self.items(a, "TYPES").into_iter().map(|k| self.ty(k)).collect())
            }
            op => panic!("{op}"),
        }
    }

    fn expr(&self, k: u64) -> Node {
        let [a, b, c] = self.children(k);
        let ([from, to], span) = (self.range(k), self.span(k));
        let one = |what: &str| (what.to_string(), vec![self.expr(a)]);
        let two = |what: &str| (what.to_string(), vec![self.expr(a), self.expr(b)]);
        let (what, parts) = match self.op(k) {
            "AN_INT" => (format!("int {}", self.int(from)), vec![]),
            "A_BOOL" => (self.is(from, "true").to_string(), vec![]),
            "A_NAME" => (format!("variable {}", &self.text[span.start..span.end]), vec![]),
            "A_RESULT" => ("result".into(), vec![]),
            "AN_OLD" => ("old".into(), vec![self.ident(from + 2)]),
            "A_FINAL" => ("final".into(), vec![self.ident(from + 2)]),
            "A_BORROW" => one("borrow"),
            "A_NOT" => one("not"),
            "A_MINUS" => {
                let operand = self.expr(a);
                match operand.0.strip_prefix("int ").map(|n| n.parse::<i128>().unwrap()) {
                    // In a constant, 0 counts too.
                    Some(n) if n > 0 => (format!("int {}", -n), vec![]),
                    _ => ("minus".into(), vec![operand]),
                }
            }
            // It isn't in the other tree, except for its place.
            "A_GROUP" => {
                let Node(what, _, parts) = self.expr(a);
                (what, parts)
            }
            op @ ("A_PRODUCT" | "A_SUM" | "A_COMPARISON" | "AN_AND" | "AN_OR" | "AN_IMPLICATION") => {
                let Tok::Sym(sym) = self.toks[self.range(b)[0] - 1].0 else { panic!("{op}") };
                let (name, wanted) = match sym {
                    "*" => (BinOp::Mul, "A_PRODUCT"),
                    "/" => (BinOp::Div, "A_PRODUCT"),
                    "%" => (BinOp::Rem, "A_PRODUCT"),
                    "+" => (BinOp::Add, "A_SUM"),
                    "-" => (BinOp::Sub, "A_SUM"),
                    "==" => (BinOp::Eq, "A_COMPARISON"),
                    "!=" => (BinOp::Ne, "A_COMPARISON"),
                    "<" => (BinOp::Lt, "A_COMPARISON"),
                    "<=" => (BinOp::Le, "A_COMPARISON"),
                    ">" => (BinOp::Gt, "A_COMPARISON"),
                    ">=" => (BinOp::Ge, "A_COMPARISON"),
                    "&&" => (BinOp::And, "AN_AND"),
                    "||" => (BinOp::Or, "AN_OR"),
                    "==>" => (BinOp::Imp, "AN_IMPLICATION"),
                    _ => panic!("{sym}"),
                };
                assert_eq!(op, wanted, "{sym}");
                two(&format!("{name:?}"))
            }
            "A_PERMUTATION" => ("Perm".into(), self.exprs(a)),
            "AN_AS" => ("as".into(), vec![self.expr(a), self.ty(b)]),
            "A_FIELD" => ("field".into(), vec![self.expr(a), self.ident(to - 1)]),
            // The Rust parser keeps no larger ones. No tuple has them.
            "A_COMPONENT" => {
                (format!("component {}", self.int(to - 1).min(usize::MAX as i128)), vec![self.expr(a)])
            }
            "AN_INDEX" => two("index"),
            "A_LENGTH" => one("len"),
            "A_CALL" => ("call".into(), vec![self.ident(from), group("list", self.exprs(a))]),
            "A_TUPLE" => ("tuple".into(), self.exprs(a)),
            "AN_ARRAY" => ("array".into(), self.exprs(a)),
            "A_FILL" => two("fill"),
            "A_STRUCT" => {
                let init =
                    |k| group("init", vec![self.ident(self.range(k)[0]), self.expr(self.children(k)[0])]);
                ("struct".into(), vec![self.ident(from), self.list(a, "INITS", init)])
            }
            "A_VARIANT" => {
                let parts = vec![self.ident(from), self.ident(from + 2), group("list", self.exprs(a))];
                ("variant".into(), parts)
            }
            "AN_IF" => {
                let other = (c != 0).then(|| self.block(c));
                ("if".into(), [self.expr(a), self.block(b)].into_iter().chain(other).collect())
            }
            "A_MATCH" => ("match".into(), vec![self.expr(a), self.list(b, "ARMS", |k| self.arm(k))]),
            "A_QUANTIFIER" => {
                let parts = vec![self.ident(from + 1), self.expr(a), self.expr(b), self.expr(c)];
                (format!("quantifier {}", self.is(from, "forall")), parts)
            }
            op => panic!("{op}"),
        };
        node(what, span, parts)
    }

    /// Without the arrow, `b` is a block that the other parser puts around an expression.
    fn arm(&self, k: u64) -> Node {
        assert_eq!(self.op(k), "AN_ARM");
        let [a, b, _] = self.children(k);
        let from = self.range(k)[0];
        let span = if a == 0 { self.toks[from].1 } else { self.span(a) };
        let pattern = (a != 0).then(|| {
            assert_eq!(self.op(a), "A_PATTERN");
            let names = self.names(self.children(a)[0], "BINDINGS");
            group("pattern", vec![self.ident(from), self.ident(from + 2), names])
        });
        node("arm", span, pattern.into_iter().chain([self.block(b)]).collect())
    }

    fn names(&self, list: u64, name: &str) -> Node {
        let one = |k| {
            assert_eq!(self.op(k), "A_BINDING");
            let [from, to] = self.range(k);
            group(format!("mut {}", self.is(from, "mut")), vec![self.ident(to - 1)])
        };
        self.list(list, name, one)
    }

    /// A block, or an expression that stands for one.
    fn block(&self, k: u64) -> Node {
        let (all, tail) = match self.op(k) {
            "A_BLOCK" => (self.children(k)[0], self.children(k)[1]),
            _ => (0, k),
        };
        let tail = (tail != 0).then(|| self.expr(tail)).into_iter().collect();
        let all = self.list(all, "STATEMENTS", |k| self.stmt(k));
        node("block", self.span(k), vec![all, group("tail", tail)])
    }

    fn stmt(&self, k: u64) -> Node {
        let [a, b, c] = self.children(k);
        let mut span = self.span(k);
        let (what, parts) = match self.op(k) {
            "A_LET" => {
                let ty = self.option(b, |k| self.ty(k));
                ("let", vec![self.names(a, "NAMES"), ty, self.expr(c)])
            }
            "AN_ASSIGNMENT" => ("assign", vec![self.expr(a), self.expr(b)]),
            "A_VALUE" => ("value", vec![self.expr(a)]),
            "A_BRANCH" => ("branch", vec![self.expr(a)]),
            "A_WHILE" => {
                assert_eq!(self.children(b)[1], 0);
                let [invariants, _, less] = self.clauses(b);
                span = self.toks[self.range(k)[0]].1.to(self.toks[self.range(c)[0] - 1].1);
                ("while", vec![self.expr(a), invariants, less, self.block(c)])
            }
            "A_RETURN" => ("return", vec![self.option(a, |k| self.expr(k))]),
            "AN_ASSERT" => ("assert", vec![self.expr(a)]),
            "A_PROVE" => ("prove", vec![self.expr(a)]),
            op => panic!("{op}"),
        };
        node(what, span, parts)
    }

    fn clauses(&self, k: u64) -> [Node; 3] {
        assert_eq!(self.op(k), "CLAUSES");
        let [first, ensures, less] = self.children(k);
        let part = |k, op| {
            assert!(k == 0 || self.op(k) == op);
            self.children(k)[0]
        };
        let list = |k| group("list", self.exprs(part(k, "A_CLAUSE")));
        [list(first), list(ensures), self.option(part(less, "A_MEASURE"), |k| self.expr(k))]
    }

    fn parameters(&self, list: u64, name: &str) -> Node {
        let one = |k| {
            assert_eq!(self.op(k), "A_PARAMETER");
            let from = self.range(k)[0];
            let mutable = self.is(from, "mut");
            let x = from + usize::from(mutable);
            let by_ref = self.is(x + 2, "&");
            let parts = vec![self.ident(x), self.ty(self.children(k)[0])];
            group(format!("mut {mutable} ref {by_ref}"), parts)
        };
        self.list(list, name, one)
    }

    fn file(&self) -> Node {
        let root = self.parts[0].len() as u64 - 1;
        assert_eq!(self.op(root), "A_FILE");
        let mut items: Vec<(usize, Node)> = vec![];
        for k in self.items(self.children(root)[0], "ITEMS") {
            let [a, b, c] = self.children(k);
            let from = self.range(k)[0];
            items.push(match self.op(k) {
                "A_CONSTANT" => {
                    let mut value = self.expr(b);
                    // `-0` is a literal in a constant.
                    if value.0 == "minus" {
                        value = node("int 0", self.span(b), vec![]);
                    }
                    (0, group("const", vec![self.ident(from + 1), self.ty(a), value]))
                }
                "A_STRUCTURE" => {
                    (1, group("struct", vec![self.ident(from + 1), self.parameters(a, "FIELDS")]))
                }
                "AN_ENUM" => {
                    let case = |k| {
                        assert_eq!(self.op(k), "A_CASE");
                        let types = self.list(self.children(k)[0], "TYPES", |k| self.ty(k));
                        group("case", vec![self.ident(self.range(k)[0]), types])
                    };
                    (2, group("enum", vec![self.ident(from + 1), self.list(a, "CASES", case)]))
                }
                "A_FUNCTION" => {
                    let [parameters, returned, _] = self.children(a);
                    let [requires, ensures, less] = self.clauses(b);
                    let parts = vec![
                        self.ident(from + 1),
                        self.parameters(parameters, "PARAMETERS"),
                        self.option(returned, |k| self.ty(k)),
                        requires,
                        ensures,
                        less,
                        self.block(c),
                    ];
                    (3, group("fn", parts))
                }
                "A_SPEC" => {
                    let [parameters, returned, _] = self.children(a);
                    let parameters = self.parameters(parameters, "FIELDS");
                    let parts = vec![self.ident(from + 2), parameters, self.ty(returned), self.expr(b)];
                    (4, group("spec", parts))
                }
                op => panic!("{op}"),
            });
        }
        // The other tree has them by kind.
        items.sort_by_key(|i| i.0);
        group("file", items.into_iter().map(|i| i.1).collect())
    }
}

/// Every program in the repository, and random ones.
fn texts(programs: u64) -> Vec<String> {
    let mut texts = vec![];
    for dir in
        ["examples", "examples/loops", "frontend", "tests/run", "tests/negative", "research/models/frontend"]
    {
        let paths = std::fs::read_dir(root().join(dir)).unwrap().map(|entry| entry.unwrap().path());
        let mut paths: Vec<_> = paths.filter(|p| p.extension().is_some_and(|e| e == "troth")).collect();
        paths.sort();
        texts.extend(paths.iter().map(|p| std::fs::read_to_string(p).unwrap()));
    }
    texts.extend((0..programs).map(|seed| troth::r#gen::generate(seed).0));
    // The rarest error. The files have it in few places, and a new file changes which of them stay as they are.
    texts.extend(["", "a", "a, a, a"].map(|args| format!("fn f(a: [u8]) {{ prove permutation({args}); }}")));
    texts
}

/// `text` with one part of it replaced, for many different `n`.
fn changed(text: &str, n: usize) -> String {
    const PARTS: [&str; 34] = [
        "",
        " ",
        "\"",
        "#",
        "$",
        "=",
        ">",
        "/",
        ".",
        "|",
        "&",
        "~",
        "0",
        "a",
        "_",
        "\\",
        "'",
        "b'",
        "b'\\n'",
        "b'x'",
        "b'''",
        "0x",
        "0xfF_",
        "007",
        "1a",
        "\u{7}",
        "\r",
        "\r\n",
        "\u{85}",
        "\u{2028}",
        "\u{202e}",
        "\u{a0}",
        "170141183460469231731687303715884105728",
        "0x_7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff",
    ];
    let mut at = n * 7919 % (text.len() + 1);
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    let after = text[at..].chars().next().map_or(at, |c| at + c.len_utf8() * (n % 2));
    text[..at].to_string() + PARTS[n % PARTS.len()] + &text[after..]
}

/// `text` with one or two tokens removed, repeated, swapped or replaced by others of its tokens. The same if there are too few.
fn rearranged(text: &str, n: usize) -> String {
    let Ok(toks) = lex(text) else { return text.into() };
    let toks: Vec<&str> = toks[..toks.len() - 1].iter().map(|t| &text[t.1.start..t.1.end]).collect();
    if toks.len() < 4 {
        return text.into();
    }
    let i = n * 7919 % (toks.len() - 1);
    let other = toks[n * 104_729 % toks.len()];
    let new = match n % 6 {
        0 => vec![toks[i + 1]],
        1 => vec![],
        2 => vec![toks[i], toks[i], toks[i + 1]],
        3 => vec![toks[i + 1], toks[i]],
        4 => vec![other, toks[i + 1]],
        _ => vec![toks[i], other, toks[i + 1]],
    };
    [&toks[..i], &new, &toks[i + 2..]].concat().join(" ")
}

/// Each construct inside of itself, about as often as is allowed.
fn deep() -> Vec<String> {
    let mut texts = vec![];
    for n in 60..=202 {
        let mut body = |before: &str, middle: &str, after: &str| {
            texts.push(format!("fn f() {{ {}{middle}{}; }}", before.repeat(n), after.repeat(n)));
        };
        body("(", "x", ")");
        body("f(", "x", ")");
        body("-", "x", "");
        body("!(", "x", ")");
        body("a[", "x", "]");
        body("", "x", "[a]");
        body("", "x", ".a");
        body("", "x", " as T");
        body("", "x", " + 1");
        body("a[0] * 2 > 0 || ", "x", "");
        body("x + y * (", "x", ") + z");
        body("x ==> ", "x", "");
        body("1 + (", "x", ")");
        body("x && !", "x", "");
        body("if ", "x", " { }");
        body("if c { ", "x", " }");
        body("if c { } else ", "{ }", "");
        body("match x { _ => ", "x", " }");
        body("(x as [", "T", "])");
        body("f(x.a.b, ", "x", " + y)");
        body("forall k in 0..1: ", "x", "");
        body("S { a: ", "x", "}");
        texts.push(format!("fn f(x: {}T{}) {{ }}", "[".repeat(n), "]".repeat(n)));
        let sum = "1 + ".repeat(n);
        texts.push(format!(
            "fn f() requires {{ forall k in {sum}k..{sum}k: k{} > k }} {{ }}",
            " + 1".repeat(n)
        ));
        texts.push(format!("fn f() {}{}", "{".repeat(n), "}".repeat(n)));
    }
    texts
}

/// What is wrong, and where, or the tree.
type Parsed = Result<Node, (&'static str, usize)>;

/// Each program also with small changes. More with `PROGRAMS`. `FRONTEND` is where other versions of the two programs are, as in
/// `research/reviews/frontend/planted.py`.
#[test]
fn agree() {
    let programs: u64 = std::env::var("PROGRAMS").map_or(100, |n| n.parse().unwrap());
    let several = |(i, text): (usize, &String)| {
        let bytes = (0..11).map(|j| changed(text, i * 11 + j));
        let tokens = (0..12).map(|j| rearranged(text, i * 12 + j));
        std::iter::once(text.clone()).chain(bytes).chain(tokens).collect::<Vec<_>>()
    };
    let mut texts: Vec<String> = texts(programs).iter().enumerate().flat_map(several).collect();
    texts.extend(deep());

    let dir = std::env::var("FRONTEND").map_or(root().join("frontend"), PathBuf::from);
    let checker = Checker::find().unwrap();
    let mut named: HashMap<String, u64> = HashMap::new();
    let mut ops = HashMap::new();
    let mut parts = vec![];
    for name in ["lexer", "parser"] {
        let src = std::fs::read_to_string(dir.join(format!("{name}.troth"))).unwrap();
        for (name, n) in constants(&src) {
            assert!(named.insert(name.clone(), n).is_none_or(|before| before == n), "two meanings of {name}");
        }
        let c = troth::compile(&src).unwrap();
        let main = c.program.fns.iter().position(|f| f.name == "main").unwrap();
        // `proofs.rs` verifies them.
        parts.push(native::functions(&checker.core(&c.tree).unwrap(), &[main], true).unwrap());
        // The names of operators, in the second part of the parser.
        let nodes = src.split("// Operators of nodes.").nth(1).map(|s| s.split("// Errors.").next().unwrap());
        ops = constants(nodes.unwrap_or_default()).into_iter().map(|(name, n)| (n, name)).collect();
    }
    let ops: HashMap<u64, &str> = ops.iter().map(|(n, name)| (*n, name.as_str())).collect();
    let limits = Limits { memory: 2 << 30, time: Duration::from_secs(120) };
    let exe = std::env::temp_dir().join(format!("troth-frontend-{}", std::process::id()));
    native::compile(&native::program(&parts, MAIN), &["-O"], limits, &exe).unwrap();
    let line = |t: &String| t.bytes().map(|b| b.to_string()).collect::<Vec<_>>().join(" ") + "\n";
    let input: String = texts.iter().map(line).collect();
    let out = limits::run(&mut Command::new(&exe), "native", &input, limits);
    std::fs::remove_file(&exe).unwrap();
    let out = out.unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 2 * texts.len());

    let mut errors: HashMap<&str, usize> = HashMap::new();
    let mut seen: HashSet<u64> = HashSet::new();
    for (text, lines) in texts.iter().zip(lines.chunks(2)) {
        let want = rust(text, &named);
        assert_eq!(troth(lines[0], &named), want, "{text}");
        let Ok(toks) = lex(text) else {
            let (code, _) = want.unwrap_err();
            let names = ["CONTROL", "UNEXPECTED", "BAD_BYTE", "BAD_NUMBER", "TOO_LARGE"];
            *errors.entry(names.into_iter().find(|n| named[*n] == code).unwrap()).or_default() += 1;
            continue;
        };
        let mut parts = numbers(lines[1]);
        let (error, at) = (parts[9][0], parts[10][0] as usize);
        parts.truncate(6);
        let codes = [
            ("SYNTAX", "syntax"),
            ("CONST_VALUE", "const-value"),
            ("NESTING", "nesting-too-deep"),
            ("MUT_POSITION", "mut-position"),
            ("CHAINED", "chained-comparison"),
            ("UNKNOWN_METHOD", "unknown-method"),
            ("ARGUMENTS", "wrong-arg-count"),
        ];
        let found: Parsed = if error == 0 {
            seen.extend(&parts[0]);
            Ok(Tree { text, toks: &toks, parts, ops: ops.clone() }.file())
        } else {
            let code =
                codes.iter().find(|c| named[c.0] == error).unwrap_or_else(|| panic!("{error}: {text}"));
            Err((code.1, toks[at].1.start))
        };
        let want: Parsed = troth::parser::parse(text).map(|f| file(&f)).map_err(|d| (d.code, d.span.start));
        *errors.entry(want.as_ref().err().map_or("none", |e| e.0)).or_default() += 1;
        assert!(found == want, "{text}\n{found:?}\n{want:?}");
    }
    println!("{} texts, with these errors: {errors:?}", texts.len());
    assert!(errors.len() == 13 && errors.values().all(|n| *n >= 10), "{errors:?}");
    let unseen: Vec<_> = ops.iter().filter(|(n, _)| !seen.contains(n)).collect();
    assert!(unseen.is_empty(), "{unseen:?}");
}
