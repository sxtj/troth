//! Tokens to syntax tree. Stops at the first error.

use crate::ast::{
    Arm, BinOp, Block, Const, Enum, Expr, ExprKind as E, File, Fn, Ident, Param, Pattern, SpecFn,
};
use crate::ast::{Stmt, StmtKind, Struct, Type, TypeKind};
use crate::diag::{Diag, Res, Sources, Span, err};
use crate::lexer::{Tok, lex};
use std::ops::Range;

/// Limit on the height of the syntax tree, so that every later pass can recurse over it.
pub const MAX_NESTING: usize = 200;

struct Parser<'a> {
    src: &'a str,
    toks: Vec<(Tok, Span)>,
    pos: usize,
    /// Enclosing `nested` calls.
    depth: usize,
    /// Height of the highest tree finished so far inside the current `nested` call.
    height: usize,
    /// In a condition or a measure, where the `{` after a name starts the next block.
    no_struct: bool,
    /// Functions have no bodies.
    approved: bool,
}

pub fn parse(src: &str) -> Res<File> {
    file(src, 0..src.len(), false)
}

/// The items of all files. Each file is read on its own, so that nothing in one goes on in the next.
pub fn parse_files(sources: &Sources) -> Res<File> {
    let mut all = File::default();
    for (_, part) in &sources.files {
        let File { consts, structs, enums, fns, specs, items } = file(&sources.text, part.clone(), false)?;
        all.consts.extend(consts);
        all.structs.extend(structs);
        all.enums.extend(enums);
        all.fns.extend(fns);
        all.specs.extend(specs);
        all.items.extend(items);
    }
    Ok(all)
}

/// Reads an approved file: functions end with `;` after `ensures`, and can have `partial` in front. No program with a function can be written like this.
pub fn approved(src: &str) -> Res<File> {
    file(src, 0..src.len(), true)
}

/// Reads one part of `src` as a file. All positions are those in `src`.
fn file(src: &str, part: Range<usize>, approved: bool) -> Res<File> {
    let moved = |s: Span| Span { start: part.start + s.start, end: part.start + s.end };
    let toks = lex(&src[part.clone()]).map_err(|d| Diag { span: moved(d.span), ..d })?;
    let toks = toks.into_iter().map(|(tok, span)| (tok, moved(span))).collect();
    let mut p = Parser { src, toks, pos: 0, depth: 0, height: 0, no_struct: false, approved };
    let mut file = File::default();
    while *p.peek() != Tok::Eof {
        let start = p.span();
        let mut head = None;
        // No keyword, because a program can use this name.
        let partial = approved && matches!(p.peek(), Tok::Name(word) if word == "partial");
        if partial {
            p.advance();
            if !p.is("fn") {
                return p.expected("`fn`");
            }
        }
        if p.eat("const") {
            let (name, ty) = (p.ident()?, p.annotation()?);
            p.expect("=")?;
            let value = p.constant()?;
            p.expect(";")?;
            file.consts.push(Const { name, ty, value });
        } else if p.eat("struct") {
            let name = p.ident()?;
            p.expect("{")?;
            let fields = p.list("}", |p| Ok((p.ident()?, p.annotation()?)))?;
            file.structs.push(Struct { name, fields });
        } else if p.eat("enum") {
            let name = p.ident()?;
            p.expect("{")?;
            let variants = p.list("}", |p| Ok((p.ident()?, p.payload(Parser::ty)?)))?;
            file.enums.push(Enum { name, variants });
        } else if p.eat("spec") {
            p.expect("fn")?;
            let name = p.ident()?;
            p.expect("(")?;
            let params = p.list(")", |p| {
                Ok(Param { mutable: false, by_ref: false, name: p.ident()?, ty: p.annotation()? })
            })?;
            p.expect("->")?;
            let ret = p.ty()?;
            p.expect("{")?;
            let body = p.expr()?;
            p.expect("}")?;
            file.specs.push(SpecFn { name, params, ret, body });
        } else if p.eat("fn") {
            let (f, span) = p.function(start, partial)?;
            file.fns.push(f);
            head = Some(span);
        } else {
            return p.expected("`fn`, `spec fn`, `struct`, `enum` or `const`");
        }
        file.items.push(head.unwrap_or(p.since(start)));
    }
    Ok(file)
}

/// `{ f(a, &mut b) }` for the function `f(a: .., b: &mut ..)`.
fn itself(name: &Ident, params: &[Param]) -> Block {
    let span = name.span;
    let expr = |kind| Expr { kind, span };
    let arg = |p: &Param| {
        let x = expr(E::Name(p.name.name.clone()));
        if p.by_ref { expr(E::Borrow(x.into())) } else { x }
    };
    let call = expr(E::Call(name.clone(), params.iter().map(arg).collect()));
    Block { stmts: vec![], tail: Some(call.into()), span }
}

impl Parser<'_> {
    fn peek(&self) -> &Tok {
        &self.toks[self.pos].0
    }

    fn span(&self) -> Span {
        self.toks[self.pos].1
    }

    /// From `start` to the last token that was read.
    fn since(&self, start: Span) -> Span {
        start.to(self.toks[self.pos.saturating_sub(1)].1)
    }

    fn advance(&mut self) {
        // `Eof` is never consumed.
        self.pos = (self.pos + 1).min(self.toks.len() - 1);
    }

    fn is(&self, sym: &str) -> bool {
        matches!(self.peek(), Tok::Sym(s) if *s == sym)
    }

    fn eat(&mut self, sym: &str) -> bool {
        let found = self.is(sym);
        if found {
            self.advance();
        }
        found
    }

    fn expected<T>(&self, what: &str) -> Res<T> {
        let found = match self.peek() {
            Tok::Int(_) => format!("`{}`", &self.src[self.span().start..self.span().end]),
            Tok::Name(s) => format!("`{s}`"),
            Tok::Sym(s) => format!("`{s}`"),
            Tok::Eof => "the end of the file".into(),
        };
        err("syntax", self.span(), format!("expected {what}, found {found}"))
    }

    fn expect(&mut self, sym: &str) -> Res<()> {
        if self.eat(sym) { Ok(()) } else { self.expected(&format!("`{sym}`")) }
    }

    fn ident(&mut self) -> Res<Ident> {
        let span = self.span();
        let Tok::Name(name) = self.peek().clone() else {
            return self.expected("a name");
        };
        self.advance();
        Ok(Ident { name, span })
    }

    /// Items separated by commas, up to and including `close`.
    fn list<T>(&mut self, close: &str, mut item: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut items = vec![];
        while !self.eat(close) {
            items.push(item(self)?);
            if !self.eat(",") {
                self.expect(close)?;
                break;
            }
        }
        Ok(items)
    }

    /// What comes after the name of a variant, in parentheses if it is anything.
    fn payload<T>(&mut self, item: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let start = self.span();
        if !self.eat("(") {
            return Ok(vec![]);
        }
        let items = self.with_no_struct(false, |p| p.list(")", item))?;
        if items.is_empty() {
            return err("syntax", self.since(start), "a variant without fields has no parentheses");
        }
        Ok(items)
    }

    fn check_nesting(&self, levels: usize) -> Res<()> {
        if levels > MAX_NESTING {
            let message = format!("nested more than {MAX_NESTING} levels deep");
            return err("nesting-too-deep", self.span(), message);
        }
        Ok(())
    }

    /// Accounts for one more level on top of the trees finished so far.
    fn grow(&mut self) -> Res<()> {
        self.height += 1;
        self.check_nesting(self.height)
    }

    /// Reads a tree next to those that are finished, and not on top of them.
    fn beside<T>(&mut self, parse: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let siblings = std::mem::take(&mut self.height);
        let tree = parse(self)?;
        self.height = self.height.max(siblings);
        Ok(tree)
    }

    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let siblings = std::mem::take(&mut self.height);
        self.depth += 1;
        self.check_nesting(self.depth)?;
        let tree = parse(self)?;
        self.depth -= 1;
        self.grow()?;
        self.height = self.height.max(siblings);
        Ok(tree)
    }

    fn with_no_struct<T>(&mut self, on: bool, parse: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let outer = std::mem::replace(&mut self.no_struct, on);
        let tree = parse(self)?;
        self.no_struct = outer;
        Ok(tree)
    }

    /// Whether there was a `&mut`.
    fn borrow(&mut self) -> Res<bool> {
        let found = self.eat("&");
        if found {
            self.expect("mut")?;
        }
        Ok(found)
    }

    fn param(&mut self) -> Res<Param> {
        let (mutable, name) = (self.eat("mut"), self.ident()?);
        self.expect(":")?;
        let start = self.span();
        let by_ref = self.borrow()?;
        if mutable && by_ref {
            let message = format!("a `&mut` parameter can always be assigned; write `{}: &mut`", name.name);
            return err("mut-position", name.span.to(self.since(start)), message);
        }
        Ok(Param { mutable, by_ref, name, ty: self.ty()? })
    }

    fn annotation(&mut self) -> Res<Type> {
        self.expect(":")?;
        self.ty()
    }

    fn ty(&mut self) -> Res<Type> {
        self.nested(|p| {
            let start = p.span();
            let kind = if p.eat("[") {
                let elem = p.ty()?;
                p.expect("]")?;
                TypeKind::Array(Box::new(elem))
            } else if p.eat("(") {
                let tys = p.list(")", Self::ty)?;
                if tys.len() == 1 && p.toks[p.pos - 2].0 == Tok::Sym(",") {
                    return err("syntax", p.since(start), "a tuple needs at least two types");
                }
                TypeKind::Tuple(tys)
            } else if matches!(p.peek(), Tok::Name(_)) {
                TypeKind::Name(p.ident()?.name)
            } else if p.borrow()? {
                let message =
                    "`&mut` is only allowed before the type of a parameter of a `fn`, and before an argument";
                return err("mut-position", p.since(start), message);
            } else {
                return p.expected("a type");
            };
            Ok(Type { kind, span: p.since(start) })
        })
    }

    /// Also returns the part before the measure and the body.
    fn function(&mut self, start: Span, partial: bool) -> Res<(Fn, Span)> {
        let name = self.ident()?;
        self.expect("(")?;
        let params = self.list(")", Self::param)?;
        let ret = if self.eat("->") { Some(self.ty()?) } else { None };
        let requires = self.clauses("requires")?;
        let ensures = self.clauses("ensures")?;
        let head = self.since(start);
        let (decreases, body) = if self.approved {
            self.expect(";")?;
            (None, itself(&name, &params))
        } else {
            (self.measure()?, self.block()?)
        };
        Ok((Fn { partial, name, params, ret, requires, ensures, decreases, body }, head))
    }

    fn constant(&mut self) -> Res<Expr> {
        let start = self.span();
        let neg = self.eat("-");
        let kind = match *self.peek() {
            Tok::Int(n) => E::Int(if neg { -n } else { n }),
            Tok::Sym(word @ ("true" | "false")) if !neg => E::Bool(word == "true"),
            _ => {
                let message = "the value of a constant must be a number, `true` or `false`";
                return err("const-value", self.span(), message);
            }
        };
        self.advance();
        Ok(Expr { kind, span: self.since(start) })
    }

    fn measure(&mut self) -> Res<Option<Expr>> {
        if !self.eat("decreases") {
            return Ok(None);
        }
        self.with_no_struct(true, Self::expr).map(Some)
    }

    fn clauses(&mut self, keyword: &str) -> Res<Vec<Expr>> {
        if !self.eat(keyword) {
            return Ok(vec![]);
        }
        self.expect("{")?;
        self.with_no_struct(false, |p| p.list("}", Self::expr))
    }

    fn block(&mut self) -> Res<Block> {
        let start = self.span();
        self.expect("{")?;
        self.nested(|p| {
            p.with_no_struct(false, |p| {
                let (mut stmts, mut tail) = (vec![], None);
                while tail.is_none() && !p.eat("}") {
                    tail = p.stmt(&mut stmts)?.map(Box::new);
                }
                if tail.is_some() {
                    p.expect("}")?;
                }
                Ok(Block { stmts, tail, span: p.since(start) })
            })
        })
    }

    /// Reads one statement into `stmts`, or returns the expression that ends the block.
    fn stmt(&mut self, stmts: &mut Vec<Stmt>) -> Res<Option<Expr>> {
        let start = self.span();
        let kind = if self.eat("let") {
            let names = if self.eat("(") {
                let names = self.list(")", |p| Ok((p.eat("mut"), p.ident()?)))?;
                if names.len() < 2 {
                    let message = "a tuple pattern needs at least two names";
                    return err("syntax", self.since(start), message);
                }
                names
            } else {
                vec![(self.eat("mut"), self.ident()?)]
            };
            let ty = if names.len() == 1 && self.is(":") { Some(self.annotation()?) } else { None };
            self.expect("=")?;
            StmtKind::Let(names, ty, self.expr()?)
        } else if self.eat("while") {
            let cond = self.with_no_struct(true, Self::expr)?;
            let invariants = self.clauses("invariant")?;
            let decreases = self.measure()?;
            // The span is the head of the loop.
            let span = self.since(start);
            let body = self.block()?;
            stmts.push(Stmt { kind: StmtKind::While { cond, invariants, decreases, body }, span });
            return Ok(None);
        } else if self.eat("return") {
            StmtKind::Return(if self.is(";") { None } else { Some(self.expr()?) })
        } else if self.eat("assert") {
            StmtKind::Assert(self.expr()?)
        } else if self.eat("prove") {
            StmtKind::Prove(self.expr()?)
        } else if self.is("if") || self.is("match") {
            let e = if self.is("if") { self.if_expr()? } else { self.match_expr()? };
            if self.is("}") {
                return Ok(Some(e));
            } else if self.is(";") {
                StmtKind::Expr(e)
            } else {
                stmts.push(Stmt { span: e.span, kind: StmtKind::Branch(e) });
                return Ok(None);
            }
        } else {
            let e = self.expr()?;
            if self.eat("=") {
                StmtKind::Assign(e, self.expr()?)
            } else if self.is("}") {
                return Ok(Some(e));
            } else {
                StmtKind::Expr(e)
            }
        };
        self.expect(";")?;
        stmts.push(Stmt { kind, span: self.since(start) });
        Ok(None)
    }

    fn expr(&mut self) -> Res<Expr> {
        self.nested(|p| {
            let start = p.span();
            let forall = p.is("forall");
            if p.eat("forall") || p.eat("exists") {
                let var = p.ident()?;
                p.expect("in")?;
                let lo = Box::new(p.binary(0)?);
                p.expect("..")?;
                let hi = Box::new(p.beside(|p| p.binary(0))?);
                p.expect(":")?;
                let body = Box::new(p.expr()?);
                let kind = E::Quant { forall, var, lo, hi, body };
                return Ok(Expr { kind, span: p.since(start) });
            }
            let lhs = p.binary(0)?;
            if !p.eat("==>") {
                return Ok(lhs);
            }
            let rhs = p.expr()?;
            Ok(Expr { span: p.since(start), kind: E::Bin(BinOp::Imp, lhs.into(), rhs.into()) })
        })
    }

    fn binop(&self) -> Option<(BinOp, u8)> {
        let Tok::Sym(sym) = self.peek() else {
            return None;
        };
        Some(match *sym {
            "||" => (BinOp::Or, 0),
            "&&" => (BinOp::And, 1),
            "==" => (BinOp::Eq, 2),
            "!=" => (BinOp::Ne, 2),
            "<" => (BinOp::Lt, 2),
            "<=" => (BinOp::Le, 2),
            ">" => (BinOp::Gt, 2),
            ">=" => (BinOp::Ge, 2),
            "+" => (BinOp::Add, 3),
            "-" => (BinOp::Sub, 3),
            "*" => (BinOp::Mul, 4),
            "/" => (BinOp::Div, 4),
            "%" => (BinOp::Rem, 4),
            _ => return None,
        })
    }

    /// Operators that bind at least as tightly as `min`.
    fn binary(&mut self, min: u8) -> Res<Expr> {
        let start = self.span();
        let mut lhs = self.unary()?;
        while self.eat("as") {
            let ty = self.ty()?;
            self.grow()?;
            lhs = Expr { kind: E::As(lhs.into(), ty), span: self.since(start) };
        }
        while let Some((op, prec)) = self.binop()
            && prec >= min
        {
            self.advance();
            let rhs = self.beside(|p| p.binary(prec + 1))?;
            self.grow()?;
            lhs = Expr { kind: E::Bin(op, lhs.into(), rhs.into()), span: self.since(start) };
            if prec == 2 && matches!(self.binop(), Some((_, 2))) {
                let message = "comparisons can't be chained; use `&&`";
                return err("chained-comparison", self.span(), message);
            }
        }
        Ok(lhs)
    }

    fn unary(&mut self) -> Res<Expr> {
        let start = self.span();
        if self.borrow()? {
            let place = self.nested(Self::postfix)?;
            return Ok(Expr { kind: E::Borrow(place.into()), span: self.since(start) });
        }
        if self.is("*") {
            let message = "`*` can't stand before a value; a `&mut` parameter `x` is just `x` in the body";
            return err("syntax", start, message);
        }
        let neg = self.is("-");
        if !(self.eat("-") || self.eat("!")) {
            return self.postfix();
        }
        let operand = self.nested(Self::unary)?;
        let kind = match operand.kind {
            // So that the smallest value of a type can be written.
            E::Int(n) if neg && n > 0 => E::Int(-n),
            _ if neg => E::Neg(operand.into()),
            _ => E::Not(operand.into()),
        };
        Ok(Expr { kind, span: self.since(start) })
    }

    fn postfix(&mut self) -> Res<Expr> {
        let start = self.span();
        let mut e = self.primary()?;
        loop {
            let kind = if self.eat("[") {
                let index = self.with_no_struct(false, Self::expr)?;
                self.expect("]")?;
                E::Index(e.into(), index.into())
            } else if self.eat(".") {
                let span = self.span();
                if let Tok::Int(n) = *self.peek() {
                    let text = &self.src[span.start..span.end];
                    if text != n.to_string() {
                        return self.expected("a field");
                    }
                    self.advance();
                    E::TupleField(e.into(), usize::try_from(n).unwrap_or(usize::MAX))
                } else {
                    let name = self.ident()?;
                    if !self.eat("(") {
                        E::Field(e.into(), name)
                    } else if name.name == "len" {
                        self.expect(")")?;
                        E::Len(e.into())
                    } else {
                        let message = format!("there is no method `{}`, only `len`", name.name);
                        return err("unknown-method", span, message);
                    }
                }
            } else {
                return Ok(e);
            };
            self.grow()?;
            e = Expr { kind, span: self.since(start) };
        }
    }

    fn primary(&mut self) -> Res<Expr> {
        let start = self.span();
        let kind = match self.peek().clone() {
            Tok::Int(n) => {
                self.advance();
                E::Int(n)
            }
            Tok::Name(_) => {
                let name = self.ident()?;
                if self.eat("(") {
                    E::Call(name, self.with_no_struct(false, |p| p.list(")", Self::expr))?)
                } else if !self.no_struct && self.eat("{") {
                    let field = |p: &mut Self| {
                        let name = p.ident()?;
                        p.expect(":")?;
                        Ok((name, p.expr()?))
                    };
                    E::Struct(name, self.with_no_struct(false, |p| p.list("}", field))?)
                } else if self.eat("::") {
                    E::Variant(name, self.ident()?, self.payload(Self::expr)?)
                } else {
                    E::Name(name.name)
                }
            }
            Tok::Sym("if") => return self.if_expr(),
            Tok::Sym("match") => return self.match_expr(),
            Tok::Sym("(") => {
                self.advance();
                let first = self.with_no_struct(false, Self::expr)?;
                if self.eat(")") {
                    if let E::Borrow(_) = first.kind {
                        let message = "`&mut` can't stand in parentheses, only directly before the place";
                        return err("mut-position", first.span, message);
                    }
                    return Ok(Expr { span: self.since(start), ..first });
                }
                self.expect(",")?;
                let mut items = vec![first];
                items.extend(self.with_no_struct(false, |p| p.list(")", Self::expr))?);
                if items.len() < 2 {
                    let message = "a tuple needs at least two values";
                    return err("syntax", self.since(start), message);
                }
                E::Tuple(items)
            }
            Tok::Sym("[") => {
                self.advance();
                if self.eat("]") {
                    let message = "an array literal needs an element; write `[0; 0]` for an empty array";
                    return err("syntax", self.since(start), message);
                }
                let first = self.with_no_struct(false, Self::expr)?;
                if self.eat(";") {
                    let len = self.with_no_struct(false, Self::expr)?;
                    self.expect("]")?;
                    E::Fill(first.into(), len.into())
                } else {
                    let mut items = vec![first];
                    if !self.eat("]") {
                        self.expect(",")?;
                        items.extend(self.with_no_struct(false, |p| p.list("]", Self::expr))?);
                    }
                    E::Array(items)
                }
            }
            Tok::Sym(word @ ("true" | "false")) => {
                self.advance();
                E::Bool(word == "true")
            }
            Tok::Sym("result") => {
                self.advance();
                E::Result
            }
            Tok::Sym(word @ ("old" | "final")) => {
                self.advance();
                self.expect("(")?;
                let name = self.ident()?;
                self.expect(")")?;
                if word == "old" { E::Old(name) } else { E::Final(name) }
            }
            Tok::Sym("permutation") => {
                self.advance();
                self.expect("(")?;
                let args = self.with_no_struct(false, |p| p.list(")", Self::expr))?;
                let Ok([a, b]) = <[Expr; 2]>::try_from(args) else {
                    return err("wrong-arg-count", self.since(start), "`permutation` takes 2 arrays");
                };
                E::Bin(BinOp::Perm, a.into(), b.into())
            }
            _ => return self.expected("an expression"),
        };
        Ok(Expr { kind, span: self.since(start) })
    }

    fn if_expr(&mut self) -> Res<Expr> {
        self.nested(|p| {
            let start = p.span();
            p.expect("if")?;
            let cond = p.with_no_struct(true, Self::expr)?;
            let then = p.block()?;
            let other = if !p.eat("else") {
                None
            } else if p.is("if") {
                let e = p.if_expr()?;
                Some(Block { stmts: vec![], span: e.span, tail: Some(e.into()) })
            } else {
                Some(p.block()?)
            };
            Ok(Expr { kind: E::If(cond.into(), then, other), span: p.since(start) })
        })
    }

    fn match_expr(&mut self) -> Res<Expr> {
        self.nested(|p| {
            let start = p.span();
            p.expect("match")?;
            let value = p.with_no_struct(true, Self::expr)?;
            p.expect("{")?;
            let mut arms = vec![];
            while !p.eat("}") {
                let span = p.span();
                let pattern = if p.eat("_") { None } else { Some(p.pattern()?) };
                let span = p.since(span);
                p.expect("=>")?;
                let is_block = p.is("{");
                let body = if is_block {
                    p.block()?
                } else {
                    let e = p.with_no_struct(false, Self::expr)?;
                    Block { stmts: vec![], span: e.span, tail: Some(e.into()) }
                };
                arms.push(Arm { pattern, span, body });
                if !p.eat(",") && !is_block {
                    p.expect("}")?;
                    break;
                }
            }
            Ok(Expr { kind: E::Match(value.into(), arms), span: p.since(start) })
        })
    }

    fn pattern(&mut self) -> Res<Pattern> {
        if !matches!(self.peek(), Tok::Name(_)) {
            return self.expected("a variant, such as `Shape::Circle(r)`, or `_`");
        }
        let of = self.ident()?;
        self.expect("::")?;
        let variant = self.ident()?;
        let names = self.payload(|p| {
            let span = p.span();
            if p.eat("_") {
                Ok((false, Ident { name: "_".into(), span }))
            } else {
                Ok((p.eat("mut"), p.ident()?))
            }
        })?;
        Ok(Pattern { of, variant, names })
    }
}
