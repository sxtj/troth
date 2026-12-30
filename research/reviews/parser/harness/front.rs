//! front texts        stdin: a text in each line, in hexadecimal. Prints what the Rust front end says, in the notation of cases.py.
//! front build DIR F  builds the two programs of DIR natively into F, which reads the same lines.
use std::fmt::Write;
use std::io::BufRead;
use troth::ast::*;
use troth::diag::Diag;
use troth::{checker::Checker, lexer, native, parser};

fn ty(t: &Type) -> String {
    match &t.kind {
        TypeKind::Name(n) => n.clone(),
        TypeKind::Array(t) => format!("[{}]", ty(t)),
        TypeKind::Tuple(ts) if ts.len() == 1 => ty(&ts[0]),
        TypeKind::Tuple(ts) => format!("({})", ts.iter().map(ty).collect::<Vec<_>>().join(", ")),
    }
}
struct P<'a>(&'a str);
impl P<'_> {
    fn all(&self, es: &[Expr]) -> String { es.iter().fold(String::new(), |s, e| s + " " + &self.e(e)) }
    fn e(&self, e: &Expr) -> String {
        use ExprKind::*;
        match &e.kind {
            Int(n) => n.to_string(),
            Bool(b) => b.to_string(),
            Name(x) => x.clone(),
            Result => "result".into(),
            Old(x) => format!("(old {})", x.name),
            Final(x) => format!("(final {})", x.name),
            Borrow(a) => format!("(&mut {})", self.e(a)),
            Neg(a) => format!("(- {})", self.e(a)),
            Not(a) => format!("(! {})", self.e(a)),
            Bin(op, a, b) => {
                let s = match op { BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", BinOp::Rem => "%", BinOp::Eq => "==", BinOp::Ne => "!=", BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">", BinOp::Ge => ">=", BinOp::And => "&&", BinOp::Or => "||", BinOp::Imp => "==>", BinOp::Perm => "permutation" };
                format!("({s} {} {})", self.e(a), self.e(b))
            }
            As(a, t) => format!("(as {} {})", self.e(a), ty(t)),
            Field(a, x) => format!("(. {} {})", self.e(a), x.name),
            TupleField(a, i) => format!("(. {} {i})", self.e(a)),
            Index(a, i) => format!("(idx {} {})", self.e(a), self.e(i)),
            Len(a) => format!("(len {})", self.e(a)),
            Call(f, es) => format!("(call {}{})", f.name, self.all(es)),
            Tuple(es) => format!("(tuple{})", self.all(es)),
            Array(es) => format!("(array{})", self.all(es)),
            Fill(a, n) => format!("(fill {} {})", self.e(a), self.e(n)),
            Struct(s, fs) => fs.iter().fold(format!("(struct {}", s.name), |s, (x, e)| s + " " + &x.name + "=" + &self.e(e)) + ")",
            Variant(a, b, es) => format!("(var {}::{}{})", a.name, b.name, self.all(es)),
            If(c, a, b) => format!("(if {} {}{})", self.e(c), self.b(a), b.as_ref().map_or(String::new(), |b| " ".to_string() + &self.bare(b))),
            Match(v, arms) => arms.iter().fold(format!("(match {}", self.e(v)), |s, a| {
                let p = a.pattern.as_ref().map_or("_".into(), |p| {
                    let ns: Vec<_> = p.names.iter().map(|(m, x)| format!("{}{}", if *m { "mut " } else { "" }, x.name)).collect();
                    format!("{}::{}{}", p.of.name, p.variant.name, if ns.is_empty() { String::new() } else { format!("({})", ns.join(", ")) })
                });
                s + &format!(" ({p} {})", self.bare(&a.body))
            }) + ")",
            Quant { forall, var, lo, hi, body } => format!("({} {} {} {} {})", if *forall { "forall" } else { "exists" }, var.name, self.e(lo), self.e(hi), self.e(body)),
        }
    }
    /// The parser puts a block around `else if` and around arms without braces.
    fn bare(&self, b: &Block) -> String {
        if self.0[b.span.start..].starts_with('{') { self.b(b) } else { self.e(b.tail.as_ref().unwrap()) }
    }
    fn b(&self, b: &Block) -> String {
        let mut parts: Vec<String> = b.stmts.iter().map(|s| self.s(s)).collect();
        if let Some(e) = &b.tail { parts.push(format!("-> {}", self.e(e))) }
        format!("{{{}}}", parts.join(" "))
    }
    fn s(&self, s: &Stmt) -> String {
        match &s.kind {
            StmtKind::Let(xs, t, e) => {
                let ns: Vec<_> = xs.iter().map(|(m, x)| format!("{}{}", if *m { "mut " } else { "" }, x.name)).collect();
                let ns = if ns.len() == 1 { ns[0].clone() } else { format!("({})", ns.join(", ")) };
                format!("(let {ns}{} {})", t.as_ref().map_or(String::new(), |t| format!(":{}", ty(t))), self.e(e))
            }
            StmtKind::Assign(a, b) => format!("(= {} {})", self.e(a), self.e(b)),
            StmtKind::Expr(e) => format!("(; {})", self.e(e)),
            StmtKind::Branch(e) => format!("(stmt {})", self.e(e)),
            StmtKind::While { cond, invariants, decreases, body } => {
                let mut out = format!("(while {}", self.e(cond));
                // The tree doesn't say whether there was an empty `invariant { }`.
                if !invariants.is_empty() { write!(out, " inv({})", invariants.iter().map(|e| self.e(e)).collect::<Vec<_>>().join(", ")).unwrap() }
                if let Some(d) = decreases { write!(out, " dec({})", self.e(d)).unwrap() }
                format!("{out} {})", self.b(body))
            }
            StmtKind::Return(e) => format!("(return{})", e.as_ref().map_or(String::new(), |e| " ".to_string() + &self.e(e))),
            StmtKind::Assert(e) => format!("(assert {})", self.e(e)),
            StmtKind::Prove(e) => format!("(prove {})", self.e(e)),
        }
    }
    fn f(&self, f: &File) -> String {
        let mut out = String::new();
        for f in &f.fns { write!(out, "fn {} req({}) {} ", f.name.name, f.requires.iter().map(|e| self.e(e)).collect::<Vec<_>>().join(", "), self.b(&f.body)).unwrap() }
        out
    }
}
const MAIN: &str = r#"
fn show(vs: &[Val], n: i128) -> String {
    let show = |v: &Val| match v { Val::Int(n) => n.to_string(), Val::Arr(ns) => ns.iter().take(n as usize).map(|n| n.to_string()).collect::<Vec<_>>().join(",") };
    vs.iter().map(show).collect::<Vec<_>>().join(";")
}
fn main() {
    on_stack(1 << 40, || {
        for line in std::io::stdin().lines() {
            let line = line.unwrap();
            let text: Vec<i128> = (0..line.len() / 2).map(|i| i128::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap()).collect();
            let tokens = p0::call(0, &[Val::Arr(text)]).unwrap_or_else(|e| panic!("{e}"));
            println!("{}", show(&tokens, tokens[3].int()));
            let Val::Arr(kinds) = &tokens[0] else { panic!() };
            let kinds = kinds.iter().copied().take(tokens[3].int() as usize).filter(|k| *k > 2).chain([0]).collect();
            let tree = p1::call(0, &[Val::Arr(kinds)]).unwrap_or_else(|e| panic!("{e}"));
            println!("{}", show(&tree, tree[6].int()));
        }
    }).unwrap();
}
"#;
const FITS: &str = r#"
fn main() {
    on_stack(1 << 40, || {
        for line in std::io::stdin().lines() {
            let mut args: Vec<Val> = line.unwrap().split(';').map(|p| Val::Arr(p.split(',').filter(|n| *n != "").map(|n| n.parse().unwrap()).collect())).collect();
            let Val::Arr(op) = &args[1] else { panic!() };
            let n = op.len() as i128;
            args.push(Val::Int(n));
            println!("{}", p0::call(0, &args).unwrap_or_else(|e| panic!("{e}"))[0].int());
        }
    }).unwrap();
}
"#;
fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "fits" {
        // Reads lines `kind;op;a;b;c;from;to`, and prints for each whether `all_fit` accepts it.
        let checker = Checker::find().unwrap();
        let c = troth::compile(&std::fs::read_to_string(&args[2]).unwrap()).unwrap();
        let main = c.program.fns.iter().position(|f| f.name == "main").unwrap();
        let part = native::functions(&checker.core(&c.tree).unwrap(), &[main], true).unwrap();
        let limits = troth::limits::Limits { memory: 2 << 30, time: std::time::Duration::from_secs(120) };
        native::compile(&native::program(&[part], FITS), &["-O"], limits, args[3].as_ref()).unwrap();
        return;
    }
    if args[1] == "build" {
        let checker = Checker::find().unwrap();
        let mut parts = vec![];
        for name in ["lexer", "parser"] {
            let src = std::fs::read_to_string(format!("{}/{name}.troth", args[2])).unwrap();
            let c = troth::compile(&src).unwrap();
            let main = c.program.fns.iter().position(|f| f.name == "main").unwrap();
            parts.push(native::functions(&checker.core(&c.tree).unwrap(), &[main], true).unwrap());
        }
        let limits = troth::limits::Limits { memory: 2 << 30, time: std::time::Duration::from_secs(120) };
        native::compile(&native::program(&parts, MAIN), &["-O"], limits, args[3].as_ref()).unwrap();
        return;
    }
    let say = |d: &Diag| format!("{} {} {}", d.code, d.span.start, d.span.end);
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let bytes: Vec<u8> = (0..line.len() / 2).map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap()).collect();
        let text = String::from_utf8(bytes).unwrap();
        let toks = match lexer::lex(&text) { Ok(ts) => format!("ok {}", ts.iter().map(|t| format!("{}-{}", t.1.start, t.1.end)).collect::<Vec<_>>().join(",")), Err(d) => say(&d) };
        // The stack of `main` is small for 200 levels.
        let t = text.clone();
        let tree = std::thread::Builder::new().stack_size(256 << 20).spawn(move || match parser::parse(&t) { Ok(f) => format!("ok {}", P(&t).f(&f)), Err(d) => say(&d) }).unwrap().join().unwrap();
        let all = match troth::compile(&text) { Ok(_) => "ok".into(), Err(ds) => say(&ds[0]) };
        println!("{toks}\t{tree}\t{all}");
    }
}
