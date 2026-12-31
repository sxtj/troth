//! Whether a program still keeps the contracts in another file. For each function in there, the program that `trothck` checks gets one more function,
//! which has the contract from that file and only calls the one of the program. So the proof doesn't depend on what the program says about itself.
//!
//! The proof can't see three things, which `Approved::new` compares: that the function is there, that its types are the same, and
//! that it has to return. This is trusted, like the rest of the front end.

use crate::ast::{self, Ident};
use crate::checker::{Checker, Verdict};
use crate::diag::{Diag, Span};
use crate::lexer::{Tok, lex};
use crate::types::{self, Program};
use crate::verify::{Checked, Report};
use crate::{Compiled, compile_file, on_big_stack, parser};
use std::collections::HashSet;
use std::iter::{once, repeat_n};
use troth_core::source::{Fn, Prog, Spec};

pub struct Approved<'a> {
    pub file: &'a str,
    pub src: &'a str,
    ast: ast::File,
    /// The file as a program of its own, in which every function calls itself. Its names never mean anything of the other program.
    pub compiled: Compiled,
    /// The other program, and then a function for each one of `compiled`, in the same order.
    pub tree: Prog,
}

impl<'a> Approved<'a> {
    /// The errors are about `src`.
    pub fn new(file: &'a str, src: &'a str, program: &Compiled) -> Result<Approved<'a>, Vec<Diag>> {
        let (ast, compiled) = on_big_stack(|| {
            let ast = parser::approved(src).map_err(|d| vec![d])?;
            compile_file(&ast, src).map(|compiled| (ast, compiled))
        })?;
        let mut diags = vec![];
        let mut fail = |code, name: &Ident, message| diags.push(Diag { code, message, span: name.span });
        if ast.fns.is_empty() {
            let start = Ident { name: String::new(), span: Span::default() };
            fail("approved-empty", &start, "this file has no function, so there is nothing to check".into());
        }
        let (own, new) = (&compiled.program, &program.program);
        // Each of them only by the names of the types in it, because those are compared too.
        let found = definitions(new);
        let names = ast.structs.iter().map(|s| &s.name).chain(ast.enums.iter().map(|e| &e.name));
        for (name, (_, text)) in names.zip(definitions(own)) {
            match found.iter().find(|(n, _)| *n == name.name) {
                Some((_, now)) if *now == text => {}
                Some((_, now)) => {
                    fail("approved-type", name, format!("in the program, this is `{now}`, and not `{text}`"));
                }
                None => fail("approved-type", name, format!("the program has no type `{}`", name.name)),
            }
        }
        let mut callees = vec![];
        for (f, ast::Fn { name, partial, .. }) in own.fns.iter().zip(&ast.fns) {
            let Some(g) = new.fns.iter().position(|g| g.name == f.name) else {
                fail("approved-missing", name, format!("the program has no function `{}`", f.name));
                continue;
            };
            callees.push(g);
            let (want, now) = (signature(own, f), signature(new, &new.fns[g]));
            if want != now {
                fail("approved-type", name, format!("in the program, this is `{now}`, and not `{want}`"));
            }
            if !partial && !program.is_total(g) {
                let message = format!(
                    "`{}` may never return, because a loop or recursion in it or in what it calls has no `decreases`",
                    f.name
                );
                fail("approved-partial", name, message);
            }
        }
        if !diags.is_empty() {
            return Err(diags);
        }
        let added = compiled.tree.iter().zip(&ast.fns).zip(&callees).map(|((f, ast), &g)| {
            let mut body = f.body.clone();
            // It only calls itself.
            body.renumber(&|_| g);
            // So `trothck` has to see that it returns. All ranks in the program are below this one.
            let dec = (!ast.partial).then_some((program.tree.len() as u32, Spec::Lit(0)));
            // No function of a program can have this name.
            Fn { name: format!("{}'", f.name), dec, body, ..f.clone() }
        });
        let tree = program.tree.iter().cloned().chain(added).collect();
        Ok(Approved { file, src, ast, compiled, tree })
    }

    /// Makes the obligations of the added functions that failed point to the clauses that they are about. Only for messages.
    pub fn locate(&mut self, report: &mut Report, checker: &Checker) {
        let first = self.tree.len() - self.ast.fns.len();
        for (i, f) in self.ast.fns.iter().enumerate() {
            let own = report.obs.iter_mut().filter(|c| c.ob.func as usize == first + i);
            let own: Vec<&mut Checked> = own.collect();
            if own.iter().all(|c| c.verdict == Verdict::Ok) {
                continue;
            }
            let all = |clauses: &[ast::Expr]| match clauses {
                [] => f.name.span,
                [a, .., b] => a.span.to(b.span),
                [a] => a.span,
            };
            let mut point = |c: &mut Checked, span| {
                self.compiled.spans.push(span);
                c.ob.label = (self.compiled.spans.len() - 1) as u32;
            };
            let (claims, others): (Vec<_>, Vec<_>) =
                own.into_iter().partition(|c| c.ob.kind == "postcondition");
            for c in others.into_iter().filter(|c| c.ob.kind == "precondition") {
                point(c, all(&f.requires));
            }
            let spans = clauses(&self.ast, self.src, f, checker).filter(|s| s.len() == claims.len());
            let spans = spans.unwrap_or(vec![all(&f.ensures); claims.len()]);
            claims.into_iter().zip(spans).for_each(|(c, span)| point(c, span));
        }
    }

    /// The functions of the program that the file doesn't name.
    pub fn others<'p>(&self, program: &'p Program) -> Vec<&'p str> {
        let named = |name: &str| self.ast.fns.iter().any(|f| f.name.name == name);
        program.fns.iter().map(|f| f.name.as_str()).filter(|name| !named(name)).collect()
    }
}

/// The clause of `ensures` behind each obligation that `f` has at its end. In front of them are claims about the lengths of arrays, which no clause makes.
fn clauses(file: &ast::File, src: &str, f: &ast::Fn, checker: &Checker) -> Option<Vec<Span>> {
    // How many there are without a clause, and with each one alone.
    let alone = |(k, ensures)| {
        let name = Ident { name: format!("{}'{k}", f.name.name), span: f.name.span };
        ast::Fn { name, requires: vec![], ensures, ..f.clone() }
    };
    let each = once(vec![]).chain(f.ensures.iter().map(|e| vec![e.clone()]));
    let fns = once(f.clone()).chain(each.enumerate().map(alone)).collect();
    let compiled = on_big_stack(|| compile_file(&ast::File { fns, ..file.clone() }, src)).ok()?;
    let mut count = vec![0; compiled.tree.len()];
    for ob in checker.obligations(&compiled.tree).ok()? {
        count[ob.func as usize] += (ob.kind == "postcondition") as usize;
    }
    let spans = f.ensures.iter().zip(&count[2..]).flat_map(|(e, n)| repeat_n(e.span, n - count[1]));
    Some(repeat_n(f.name.span, count[1]).chain(spans).collect())
}

/// The names of all structs and then of all enums, with what they consist of. No two types have the same name, and none has that of a built-in one.
fn definitions(p: &Program) -> Vec<(&str, String)> {
    let show = |ty: &types::Ty| types::show(&p.structs, &p.enums, ty);
    let structs = p.structs.iter().map(|s| {
        let fields: Vec<_> = s.fields.iter().map(|(name, ty)| format!("{name}: {}", show(ty))).collect();
        (s.name.as_str(), format!("struct {} {{ {} }}", s.name, fields.join(", ")))
    });
    let enums = p.enums.iter().map(|e| {
        let variant = |(name, tys): &(String, Vec<types::Ty>)| {
            let tys: Vec<_> = tys.iter().map(show).collect();
            if tys.is_empty() { name.clone() } else { format!("{name}({})", tys.join(", ")) }
        };
        let variants: Vec<_> = e.variants.iter().map(variant).collect();
        (e.name.as_str(), format!("enum {} {{ {} }}", e.name, variants.join(", ")))
    });
    structs.chain(enums).collect()
}

/// What a caller has to know about the types, in the order of the source.
fn signature(p: &Program, f: &types::Fn) -> String {
    let show = |ty| types::show(&p.structs, &p.enums, ty);
    let param = |&x: &usize| format!("{}{}", if x < f.vals { "" } else { "&mut " }, show(&f.vars[x].ty));
    let params: Vec<_> = f.order.iter().map(param).collect();
    format!("fn({}) -> {}", params.join(", "), show(&f.ret))
}

/// An approved file with these functions of a program, and with every type, constant and `spec fn` that they need.
pub fn contracts(src: &str, compiled: &Compiled, names: &[&str]) -> String {
    let file = on_big_stack(|| parser::parse(src)).expect("it was compiled");
    let words = |s: &Span| lex(&src[s.start..s.end]).expect("it was compiled");
    let items: Vec<(Span, Vec<Tok>)> =
        file.items.iter().map(|s| (*s, words(s).into_iter().map(|t| t.0).collect())).collect();
    let mut wanted: HashSet<&str> = names.iter().copied().collect();
    let mut kept = vec![false; items.len()];
    // Also what only has the name of a field, a parameter or a variant. That is more than the contracts need, and never less.
    while let Some(i) = (0..items.len()).find(|&i| {
        let name = words_in(&items[i].1).next().expect("every item has a name");
        !kept[i] && wanted.contains(name) && (items[i].1[0] != Tok::Sym("fn") || names.contains(&name))
    }) {
        kept[i] = true;
        wanted.extend(words_in(&items[i].1));
    }
    let mut out = String::new();
    for ((span, words), _) in items.iter().zip(kept).filter(|(_, kept)| *kept) {
        let text = &src[span.start..span.end];
        let name = words_in(words).next();
        let total = |i: usize| compiled.is_total(i);
        if words[0] != Tok::Sym("fn") {
            out += &format!("{text}\n");
        } else if compiled.program.fns.iter().position(|f| Some(f.name.as_str()) == name).is_some_and(total) {
            out += &format!("{text};\n");
        } else {
            out += &format!("partial {text};\n");
        }
    }
    out
}

fn words_in(toks: &[Tok]) -> impl Iterator<Item = &str> {
    toks.iter().filter_map(|t| if let Tok::Name(name) = t { Some(name.as_str()) } else { None })
}
