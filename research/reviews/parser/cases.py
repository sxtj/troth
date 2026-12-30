"""Texts and what LANGUAGE_SPEC.md says about them. Written before any run and before reading the front ends.
Never edited after `cases.sha256` was made: mismatches go to the report.

expect: lex  the lexer rejects it         syn  the grammar doesn't go on
        par  the grammar accepts it (names and types may still be wrong)
        ok   `troth check` accepts it     late the grammar accepts it, a later check rejects it (`late:CODE` if the document names it)
        bad  rejected, the document doesn't say by which part (`bad:CODE` if it names the error)
        ?    the document doesn't settle it; the note says what I would guess
tree:   in prefix form. `{s s -> v}` is a block. Parentheses are left out, as `(e)` is `e`. at: line:column of the error, if the document says it.
"""
CASES = []
def add(kind, text, expect, tree=None, note="", at=None): CASES.append(dict(kind=kind, text=text, expect=expect, tree=tree, note=note, at=at))
def X(text, expect="par", tree=None, note=""): add("X", text, expect, tree, note)   # let z = TEXT;
def S(text, expect="par", tree=None, note=""): add("S", text, expect, tree, note)   # fn f() requires { TEXT } { }
def B(text, expect="par", tree=None, note=""): add("B", text, expect, tree, note)   # fn f() { TEXT }
def F(text, expect="par", tree=None, note="", at=None): add("F", text, expect, tree, note, at)   # the whole file
def R(text, value, note=""): add("R", text, "ok", None, note + "|" + value)         # fn main() -> i64 { TEXT }, and its result

# --- characters, white space, comments
F("", "par", note="file ::= item*")
F("fn f() { }", "ok"); F("fn f() { }\n", "ok"); F("fn f() { }\r\n", "ok"); F("fn f()\r\n{\r\n}\r\n", "ok")
F("\tfn\tf()\t{\t}\t", "ok", note="tabs are allowed")
F("fn f() {\r}", "lex", note="a carriage return alone ends no line"); F("fn f() { }\r", "lex"); F("// a\rb\nfn f() { }", "lex", note="even in comments")
F("fn f() { }\r\r\n", "lex")
F("fn f() { } // end", "ok", note="comment without a line end"); F("//\nfn f() { }", "ok"); F("/// doc\nfn f() { }", "ok"); F("//", "par"); F("/", "syn")
F("fn f() { /* a */ }", "syn"); F("fn f() { } // caf\u00e9 \u4e16", "ok"); F("fn f() { } // a\u00a0b", "ok", note="no-break space is fine in a comment")
F("fn f() {\u00a0}", "lex"); F("fn f() {\u3000}", "lex"); F("fn f() {\u200b}", "lex")
F("fn f() { } // \u200b", "ok", note="not a control, separator or direction mark")
for c, n in [("\0", "NUL"), ("\x0b", "vertical tab"), ("\x0c", "form feed"), ("\x1b", "escape"), ("\x7f", "delete"), ("\x85", "next line"), ("\x9f", "C1 control"),
             ("\u2028", "line separator"), ("\u2029", "paragraph separator"), ("\u202e", "RLO"), ("\u202a", "LRE"), ("\u2066", "LRI"), ("\u2069", "PDI"),
             ("\u200e", "LRM"), ("\u200f", "RLM"), ("\u061c", "ALM")]:
    F("fn f() { } // a" + c + "b", "lex", note=n + " in a comment"); F("fn f() {" + c + "}", "lex", note=n + " in code")
F("\ufefffn f() { }", "?", note="a byte order mark; guess: error, as it is no listed white space"); F("// \ufeff\nfn f() { }", "?", note="guess: fine")
F("fn f\u00e9() { }", "lex"); F("fn f() { let \u0430 = 1; }", "lex", note="Cyrillic letter")
for c in "$#@~^`?\\\"'|": F("fn f() { " + c + " }", "lex", note="unknown token " + c)
F("fn f() { a & b; }", "syn", note="& exists only before mut"); F("fn f() { a | b; }", "lex")

# --- numbers
R("31", "31"); R("0x1F", "31"); R("0x1f", "31"); R("0xFf", "255"); R("1_000", "1000"); R("1__0_", "10"); R("0x_1_", "1", "after 0x a _ may stand anywhere")
R("007", "7", "leading zeros, integers are decimal"); R("0_", "0"); R("0" * 60 + "5", "5", "the value counts, not the length")
X("0x", "lex"); X("0x_", "lex", note="no digit"); X("0xg", "bad"); X("0X1F", "bad"); X("0b101", "bad"); X("0o7", "bad"); X("12ab", "bad"); X("1u8", "bad"); X("1e3", "bad")
X("_1", "par", "_1", "an identifier"); X("0x1G", "bad")
X(str(2**127 - 1), "par", note="at most 2^127 - 1"); X(str(2**127), "lex"); X(hex(2**127 - 1), "par"); X(hex(2**127), "lex"); X("9" * 400, "lex"); X("0x" + "0" * 40 + "1", "par")
B("let x: i64 = " + str(2**127 - 1) + ";", "late", note="doesn't fit"); B("let x: u8 = 256;", "late"); B("let x: u8 = 0x_ff;", "ok"); B("let x: i8 = 128;", "late")
B("let x: i8 = -128;", "ok", note="the value -128 fits"); B("let x: i64 = -9223372036854775808;", "ok"); B("let x: u8 = -1;", "bad"); B("let x: u8 = -0;", "?", note="guess: fine")
X("1.5", "par", "(. 1 5)", "component 5 of 1"); X("1.", "syn"); X(".5", "syn")

# --- byte literals
for t, v in [("a", 97), (" ", 32), ("~", 126), ('"', 34), ("/", 47), ("0", 48), ("\\n", 10), ("\\t", 9), ("\\r", 13), ("\\0", 0), ("\\\\", 92), ("\\'", 39)]:
    R("b'" + t + "' as i64", str(v)) if False else R("b'" + t + "'", str(v))
for t in ["'", "\\", "", "ab", "\\x41", '\\"', "\t", "\u00e9", "\\", "\\nn", "//"]: X("b'" + t + "'", "lex", note="not one of the listed characters")
X("b'\n'", "lex"); X("b '", "lex"); X("b 'a'", "lex"); X("'a'", "lex"); X("B'a'", "lex"); X("b'a", "lex"); X("b", "par", "b", "a name"); X("b'a'b'b'", "bad"); X("b'a'c", "bad")
X("b'a' + b'\\''", "par", "(+ b'a' b'\\'')"); X("b'/'//'\n", "par", "b'/'", "a comment behind it"); X("-b'a'", "par", "(- b'a')")
B("let x: i8 = b'a';", "ok", note="another way to write an integer"); B("let x: bool = b'a';", "late"); X("t.b'a'", "syn")

# --- names and keywords
for k in "const fn spec struct enum let mut if else match while return assert prove true false as requires ensures invariant decreases forall exists in result old final permutation _".split():
    F("fn f() { let " + k + " = 1; }", "syn", note="keyword")
for k in "len bool i64 self pub loop for Let __ _a b main".split(): F("fn f() { let " + k + " = 1; }", "ok", note="not in the list of keywords")
F("fn len() { }", "ok"); F("struct len { len: i64 }\nfn f(len: len) -> i64 { len.len }", "ok"); X("a.if", "syn"); X("a.len", "par", "(. a len)"); X("len(a)", "par", "(call len a)")
F("struct bool { }", "?", note="types are names; guess: error"); F("fn i64() { }", "?", note="guess: fine, functions aren't types")

# --- how operators bind
X("a + b * c", "par", "(+ a (* b c))"); X("a * b + c", "par", "(+ (* a b) c)"); X("a - b - c", "par", "(- (- a b) c)"); X("a - b + c", "par", "(+ (- a b) c)")
X("a / b * c % d", "par", "(% (* (/ a b) c) d)"); X("a || b && c", "par", "(|| a (&& b c))"); X("a && b || c && d", "par", "(|| (&& a b) (&& c d))"); X("a || b || c", "par", "(|| (|| a b) c)")
X("a + 1 < b * 2", "par", "(< (+ a 1) (* b 2))"); X("a < b && c >= d", "par", "(&& (< a b) (>= c d))"); X("!a == b", "par", "(== (! a) b)"); X("!a && b", "par", "(&& (! a) b)")
for t in ["a < b < c", "a == b == c", "a < b == c", "a != b >= c"]: X(t, "syn", note="comparisons aren't associative")
X("(a < b) == c", "par", "(== (< a b) c)"); X("a == (b == c)", "par", "(== a (== b c))")
X("-a as i8", "par", "(as (- a) i8)"); X("a as i8 as i16", "par", "(as (as a i8) i16)"); X("a as i8 + 1", "par", "(+ (as a i8) 1)"); X("a * b as i8", "par", "(* a (as b i8))")
X("a as u8 < b", "par", "(< (as a u8) b)"); X("-a.x", "par", "(- (. a x))"); X("-a[0]", "par", "(- (idx a 0))"); X("-f(x)", "par", "(- (call f x))"); X("- - a", "par", "(- (- a))"); X("--a", "par", "(- (- a))")
X("!!a", "par", "(! (! a))"); X("-!a", "par", "(- (! a))"); X("a - -b", "par", "(- a (- b))"); X("a--b", "par", "(- a (- b))"); X("-a - b", "par", "(- (- a) b)"); X("-a * b", "par", "(* (- a) b)")
X("+a", "syn"); X("a +", "syn"); X("a b", "syn"); X("a === b", "syn"); X("a = = b", "syn"); X("a ! = b", "syn"); X("a << b", "syn"); X("a >> 1", "syn"); X("a => b", "syn"); X("a <> b", "syn"); X("a as 1", "syn"); X("a as", "syn")
X("a as [i64]", "par", "(as a [i64])"); X("a as b.c", "?", note="`as` binds looser than `.`, so `.c` can't follow a type; guess: error")

# --- primaries and postfix
X("(a)", "par", "a"); X("((a))", "par", "a"); X("(a, b)", "par", "(tuple a b)"); X("(a, b,)", "par", "(tuple a b)"); X("(a,)", "syn", note="a tuple has at least two components"); X("()", "syn", note="not an expression"); X("(,)", "syn")
X("((a, b), c)", "par", "(tuple (tuple a b) c)")
X("[a]", "par", "(array a)"); X("[a,]", "par", "(array a)"); X("[a, b, c]", "par", "(array a b c)"); X("[]", "bad"); X("[,]", "syn"); X("[a; 2]", "par", "(fill a 2)"); X("[0; 0]", "par", "(fill 0 0)"); X("[a; 2,]", "syn"); X("[a, b; 2]", "syn"); X("[a, , b]", "syn")
X("f()", "par", "(call f)"); X("f(a, b,)", "par", "(call f a b)"); X("f(,)", "syn"); X("f(a b)", "syn"); X("f(a)(b)", "syn"); X("(f)(a)", "syn"); X("a.f(b)", "bad"); X("a.len()", "par", "(len a)"); X("a.len(1)", "bad"); X("a.b.len()", "par", "(len (. a b))"); X("a . len ( )", "par", "(len a)")
X("a.0", "par", "(. a 0)"); X("a.0.1", "par", "(. (. a 0) 1)"); X("a. 0", "par", "(. a 0)"); X("a.00", "?", note="guess: error"); X("a.0x0", "?", note="guess: error"); X("a.1_", "?", note="guess: error"); X("a.-1", "syn"); X("a.x.y[0].z", "par", "(. (idx (. (. a x) y) 0) z)")
X("a.18446744073709551616", "late", note="a component that can't exist")
X("a[0][1]", "par", "(idx (idx a 0) 1)"); X("a[]", "syn"); X("a[0, 1]", "syn"); X("a [0]", "par", "(idx a 0)"); X("f(a)[b].x", "par", "(. (idx (call f a) b) x)"); X("a[b[c]]", "par", "(idx a (idx b c))"); X("[a, b][0]", "par", "(idx (array a b) 0)"); X("(a + b).x", "par", "(. (+ a b) x)")
X("S { }", "par", "(struct S)"); X("S { x: 1 }", "par", "(struct S x=1)"); X("S { x: 1, y: a + 1, }", "par", "(struct S x=1 y=(+ a 1))"); X("S { x }", "syn"); X("S { x: 1 y: 2 }", "syn"); X("S { 0: 1 }", "syn"); X("S { x: 1 }.x", "par", "(. (struct S x=1) x)"); X("S { ,}", "syn"); X("S { x = 1 }", "syn")
X("E::V", "par", "(var E::V)"); X("E::V(1)", "par", "(var E::V 1)"); X("E::V(1, a,)", "par", "(var E::V 1 a)"); X("E::V()", "syn", note="the parentheses can't be empty"); X("E::V(,)", "syn"); X("E::V { x: 1 }", "syn"); X("E::V::W", "syn"); X("E:V", "syn"); X("E :: V", "par", "(var E::V)"); X("E::1", "syn"); X("E::V.x", "par", "(. (var E::V) x)")
X("if c { 1 } else { 2 }", "par", "(if c {-> 1} {-> 2})"); X("if c { 1 }", "bad", note="as a value, an `if` has an `else`"); X("if c { 1 } else if d { 2 } else { 3 }", "par", "(if c {-> 1} (if d {-> 2} {-> 3}))"); X("if c { 1 } else { 2 } - 1", "par", "(- (if c {-> 1} {-> 2}) 1)")
X("if c { 1 } else 2", "syn"); X("if c 1 else 2", "syn"); X("if (c) { 1 } else { 2 }", "par", "(if c {-> 1} {-> 2})"); X("1 + if c { 1 } else { 2 } * 3", "par", "(+ 1 (* (if c {-> 1} {-> 2}) 3))"); X("-if c { 1 } else { 2 }", "par", "(- (if c {-> 1} {-> 2}))"); X("{ 1 }", "syn", note="a block is no expression")
X("if c { a = 1; b } else { let d = 2; d }", "par", "(if c {(= a 1) -> b} {(let d 2) -> d})")
X("match e { E::A => 1, E::B(x) => x }", "par", "(match e (E::A 1) (E::B(x) x))"); X("match e { E::A => 1, _ => 2, }", "par", "(match e (E::A 1) (_ 2))"); X("match e { E::A => { 1 } E::B => { 2 }, }", "par", "(match e (E::A {-> 1}) (E::B {-> 2}))"); X("match e { E::A => 1 E::B => 2 }", "syn", note='arm needs a ","')
X("match e { E::A(mut x, _, y,) => x, }", "par", "(match e (E::A(mut x, _, y) x))"); X("match e { }", "par", "(match e)", "arm*"); X("match e { E::A() => 1 }", "syn"); X("match e { x => 1 }", "syn"); X("match e { 1 => 1 }", "syn"); X("match e { E::A | E::B => 1 }", "lex"); X("match e { E::A if c => 1 }", "syn"); X("match e { E::A(E::B) => 1 }", "syn"); X("match e { (a, b) => 1 }", "syn"); X("match e { , }", "syn"); X("match e { E::A(mut _) => 1 }", "syn"); X("match e { E::A => return 1, }", "syn"); X("match e { E::A => x = 1, }", "syn"); X("match e { E::A => { x = 1; } }", "par", "(match e (E::A {(= x 1)}))")
X("match e { E::A => if c { 1 } else { 2 } E::B => 3 }", "syn", note='an `if` is an expression here, so it needs a ","'); X("match e { E::A => if c { 1 } else { 2 }, E::B => 3 }", "par", "(match e (E::A (if c {-> 1} {-> 2})) (E::B 3))"); X("match e { E::A => 1 } + 1", "par", "(+ (match e (E::A 1)) 1)"); X("match e { E::A => { 1 } - 1 }", "syn"); X("match e { E::A => { 1 },, }", "syn")

# --- &mut
X("f(&mut x)", "par", "(call f (&mut x))"); X("f(&mut x.y.z[i + 1], 2)", "par", "(call f (&mut (idx (. (. x y) z) (+ i 1))) 2)"); X("f(& mut x)", "par", "(call f (&mut x))"); X("f(&x)", "syn"); X("&mut x", "bad:mut-position"); X("f((&mut x))", "bad:mut-position"); X("f(&mut 1)", "bad:mut-place"); X("f(&mut a[0][1])", "bad:mut-place"); X("f(&mut a[0].x)", "bad:mut-place"); X("f(&mut &mut x)", "bad"); X("f(&mut x + 1)", "bad"); X("f(-&mut x)", "bad"); X("E::V(&mut x)", "bad:mut-position"); X("[&mut x]", "bad:mut-position"); X("(&mut x, 1)", "bad:mut-position"); X("S { x: &mut y }", "bad:mut-position"); X("f(&mut g(x))", "bad:mut-place"); X("f(&mut (x))", "?", note="`(e)` is `e`, but place has no parentheses"); X("f(&mut t.0)", "?", note="a component isn't listed as a place; guess: mut-place"); X("a[&mut x]", "bad:mut-position"); X("&mut x == &mut y", "bad:mut-position")
F("fn f(a: &mut i64) { }", "ok"); F("fn f(mut a: &mut i64) { }", "syn"); F("fn f() -> &mut i64 { }", "bad:mut-position"); F("struct S { x: &mut i64 }", "bad:mut-position"); F("spec fn f(x: &mut i64) -> bool { true }", "bad:mut-position"); F("fn f(a: [&mut i64]) { }", "bad:mut-position"); F("enum E { A(&mut i64) }", "bad:mut-position"); F("const K: &mut i64 = 1;", "bad:mut-position"); B("let x: &mut i64 = 1;", "bad:mut-position"); F("fn f(a: & i64) { }", "syn"); F("fn f(a: (&mut i64)) { }", "bad:mut-position"); F("fn f(a: &mut &mut i64) { }", "bad")

# --- statements and blocks
B("", "ok", "{}"); B("1", "par", "{-> 1}"); B("1;", "ok", "{(; 1)}"); B("1; 2", "par", "{(; 1) -> 2}"); B(";", "syn"); B("1;;", "syn"); B("1 2", "syn"); B("{ }", "syn", note="a block is no statement"); B("{ 1; }", "syn")
B("let x = 1;", "ok", "{(let x 1)}"); B("let mut x: i64 = 1;", "ok", "{(let mut x:i64 1)}"); B("let x;", "syn"); B("let x: i64;", "syn"); B("let x = 1", "syn"); B("let (a, b) = t;", "par", "{(let (a, b) t)}"); B("let (mut a, b,) = t;", "par", "{(let (mut a, b) t)}"); B("let (a) = t;", "?", note="X,* allows it, but a tuple pattern has at least two components; guess: error"); B("let (a,) = t;", "syn"); B("let () = t;", "syn"); B("let _ = 1;", "syn"); B("let (_, b) = t;", "syn"); B("let (a, (b, c)) = t;", "syn"); B("let (a, b): (i64, i64) = t;", "syn"); B("let mut (a, b) = t;", "syn"); B("let x: = 1;", "syn"); B("let x == 1;", "syn")
B("x = 1;", "par", "{(= x 1)}"); B("x.y.z = 1;", "par", "{(= (. (. x y) z) 1)}"); B("x[0] = 1;", "par", "{(= (idx x 0) 1)}"); B("x.y[i] = 1;", "par", "{(= (idx (. x y) i) 1)}"); B("x[0].y = 1;", "bad"); B("x[0][1] = 1;", "bad"); B("x.0 = 1;", "bad"); B("(x) = 1;", "bad"); B("f(x) = 1;", "bad"); B("1 = x;", "bad"); B("x = y = 1;", "syn"); B("x += 1;", "syn"); B("x = 1", "syn"); B("x == 1;", "par", "{(; (== x 1))}"); B("x + 1 = 2;", "bad"); B("-x = 1;", "bad"); B("x.len() = 1;", "bad")
B("return;", "ok", "{(return)}"); B("return 1;", "par", "{(return 1)}"); B("return", "syn"); B("return 1", "syn"); B("return (1, 2);", "par", "{(return (tuple 1 2))}")
B("assert x;", "par", "{(assert x)}"); B("assert(x) || y;", "par", "{(assert (|| x y))}"); B("assert x, y;", "syn"); B("assert;", "syn"); B("prove a ==> b;", "par", "{(prove (==> a b))}"); B("prove forall k in 0..1: k == 0;", "ok", "{(prove (forall k 0 1 (== k 0)))}"); B("assert a ==> b;", "bad", note="only in specifications"); B("prove;", "syn")
B("while c { }", "par", "{(while c {})}"); B("while c invariant { a, b, } decreases n { x; }", "par", "{(while c inv(a, b) dec(n) {(; x)})}"); B("while c invariant { } { }", "par", "{(while c inv() {})}"); B("while c decreases n invariant { a } { }", "syn"); B("while c invariant a { }", "syn"); B("while c { };", "syn"); B("while c requires { a } { }", "syn"); B("while { }", "syn"); B("while c decreases n { }", "par", "{(while c dec(n) {})}"); B("while c invariant { a } invariant { b } { }", "syn"); B("let x = while c { };", "syn")
B("if c { }", "par", "{(stmt (if c {}))}"); B("if c { } else { }", "par", note="statement or value"); B("if c { } x;", "par", "{(stmt (if c {})) (; x)}"); B("if c { } else { } x;", "par", "{(stmt (if c {} {})) (; x)}"); B("if c { 1 } else { 2 }", "par", "{-> (if c {-> 1} {-> 2})}", "the value of the block"); B("if c { } else { };", "par", "{(; (if c {} {}))}"); B("if c { };", "bad", note="`expr ;`, where an `if` needs an `else`"); B("if c { } else if d { }", "par", "{(stmt (if c {} (if d {})))}"); B("else { }", "syn"); B("if c { } else { } else { }", "syn"); B("if c { } else x;", "syn"); B("if c { }  if d { }", "par", "{(stmt (if c {})) (stmt (if d {}))}")
B("if c { 1 } else { 2 } - 1", "?", note="a statement and then -1, or a difference; guess: statement"); B("if c { 1 } else { 2 } - 1;", "?", note="same"); B("if c { a } else { b }.x", "?", note="nothing starts with `.`, so only the value reading derives it"); B("if c { a } else { b } == 1", "?", note="only the value reading derives it"); B("if c { a } else { b } [0];", "?", note="guess: statement, then an array"); B("match e { } - 1;", "?"); B("match e { _ => 1 } + 1", "?", note="only the value reading derives it"); B("match e { _ => 1 }", "par", "{-> (match e (_ 1))}"); B("match e { _ => { } } x", "par", "{(stmt (match e (_ {}))) -> x}"); B("match e { _ => { } };", "par", "{(; (match e (_ {})))}")
B("(if c { 1 } else { 2 }) - 1", "par", "{-> (- (if c {-> 1} {-> 2}) 1)}"); B("fn g() { }", "syn"); B("const K: i64 = 1;", "syn")

# --- struct literals where a block follows
B("if S { x: 1 }.x == 1 { }", "syn", note="not directly in a condition"); B("if (S { x: 1 }).x == 1 { }", "par", "{(stmt (if (== (. (struct S x=1) x) 1) {}))}"); B("while S { x: 1 }.x == 1 { }", "syn"); B("match S { x: 1 } { _ => { } }", "syn"); B("while c decreases S { x: 1 }.x { }", "syn"); B("if x == S { }", "par", "{(stmt (if (== x S) {}))}")
B("if f(S { x: 1 }) { }", "?", note="`directly`; guess: fine inside of brackets"); B("if a[S { x: 1 }.x] { }", "?", note="guess: fine"); B("if [S { x: 1 }.x][0] == 1 { }", "?", note="guess: fine"); B("if if S { x: 1 }.x == 1 { true } else { false } { }", "syn"); B("if if c { S { x: 1 }.x == 1 } else { false } { }", "?", note="in a block of the condition; guess: fine"); B("if match e { _ => S { x: 1 }.x == 1 } { }", "?", note="in an arm of the condition; guess: fine"); B("if E::V(S { x: 1 }) { }", "?"); B("if c { S { x: 1 } } else { S { x: 2 } }", "par", "{-> (if c {-> (struct S x=1)} {-> (struct S x=2)})}"); B("if c && S { x: 1 }.x == 1 { }", "syn"); B("while c invariant { S { x: 1 }.x == 1 } { }", "par", "{(while c inv((== (. (struct S x=1) x) 1)) {})}"); F("fn f() decreases S { x: 1 }.x { }", "syn"); B("if -S { x: 1 }.x == 1 { }", "syn"); B("prove S { x: 1 }.x == 1;", "par", "{(prove (== (. (struct S x=1) x) 1))}")

# --- specifications
S("a ==> b ==> c", "par", "(==> a (==> b c))"); S("a || b ==> c && d", "par", "(==> (|| a b) (&& c d))"); S("forall k in 0..n: a ==> b", "par", "(forall k 0 n (==> a b))"); S("a ==> forall k in 0..n: b ==> c", "par", "(==> a (forall k 0 n (==> b c)))"); S("forall i in 0..n: exists j in i..n: p && q", "par", "(forall i 0 n (exists j i n (&& p q)))"); S("(forall k in 0..1: p) && q", "par", "(&& (forall k 0 1 p) q)"); S("(a ==> b) ==> c", "par", "(==> (==> a b) c)")
S("p && forall k in 0..1: q", "syn", note="quantifiers bind looser than `||`"); S("!forall k in 0..1: q", "syn"); S("p == exists k in 0..1: q", "syn"); S("forall k in 0..1 p", "syn"); S("forall k in 0: p", "syn"); S("forall k: p", "syn"); S("forall mut k in 0..1: p", "syn"); S("forall k in (0..1): p", "syn"); S("forall k in 0..a.len() - 1: p", "par", "(forall k 0 (- (len a) 1) p)"); S("forall k in a || b..c: p", "?", note="which level lo and hi have isn't said"); S("forall k in 0..a ==> b: p", "?", note="same; guess: error"); S("forall k in t.0..t.1: p", "par", "(forall k (. t 0) (. t 1) p)"); S("forall _ in 0..1: p", "syn"); S("0..1", "syn"); S("forall k in 0..1..2: p", "syn")
S("old(x)", "par", "(old x)"); S("old(x).y[0]", "par", "(idx (. (old x) y) 0)"); S("old(x.y)", "syn"); S("old x", "syn"); S("old(x,)", "syn"); S("final(x)", "par", "(final x)"); S("permutation(a, old(b))", "par", "(permutation a (old b))"); S("permutation(a, b,)", "?", note="no comma list in the document"); S("permutation(a)", "syn"); S("permutation(a, b, c)", "syn"); S("result.0 == 1", "par", "(== (. result 0) 1)"); S("a, b,", "par"); S(",", "syn"); S("a b", "syn"); S("a; b", "syn"); S("", "ok"); S("let x = 1; x", "syn"); S("&mut x", "bad"); S("if a { b } else { c }", "par", "(if a {-> b} {-> c})"); S("if a { b }", "bad"); S("if a { let x = 1; x } else { c }", "bad", note="no statements"); S("match e { E::A => p ==> q, _ => r }", "par", "(match e (E::A (==> p q)) (_ r))"); S("if a { p ==> q } else { r }", "?", note="`expr` in a block of a specification; guess: fine"); S("f(a ==> b)", "?", note="argument of a call in a specification; guess: fine")
X("a ==> b", "bad", note="only in specifications"); X("forall k in 0..1: p", "bad"); X("old(x)", "bad"); X("final(x)", "bad"); X("permutation(a, b)", "bad"); X("result", "bad")

# --- items
F("fn f() -> () { }", "ok"); F("fn f(a: i64, b: bool,) { }", "ok"); F("fn f(,) { }", "syn"); F("fn f(a) { }", "syn"); F("fn f(mut a: i64) { }", "ok"); F("fn f(a: mut i64) { }", "syn"); F("fn f(_: i64) { }", "syn"); F("fn f();", "syn"); F("fn f { }", "syn"); F("fn () { }", "syn"); F("fn f() -> { }", "syn"); F("fn f() - > i64 { 1 }", "syn")
F("fn f() requires { true } ensures { true } { }", "ok"); F("fn f() ensures { true } requires { true } { }", "syn"); F("fn f() requires { true } requires { true } { }", "syn"); F("fn f() requires { } { }", "ok"); F("fn f() requires true { }", "syn"); F("fn f() decreases 1 requires { true } { }", "syn"); F("fn f() invariant { true } { }", "syn"); F("fn f(n: u64) decreases n { if n > 0 { f(n - 1); } }", "ok"); F("fn f() requires { true }; { }", "syn")
F("spec fn s(a: i64) -> bool { a > 0 }", "ok"); F("spec fn s(a: i64) { a > 0 }", "syn"); F("spec fn s(mut a: i64) -> bool { true }", "syn"); F("spec fn s() -> bool { let x = 1; true }", "syn"); F("spec fn s() -> bool { }", "syn"); F("spec fn s() -> bool { true, true }", "syn"); F("spec fn s() -> bool { true ==> false }", "ok"); F("spec fn s() -> bool requires { true } { true }", "syn"); F("spec s() -> bool { true }", "syn"); F("spec fn s() -> bool { true; }", "syn")
F("struct S { }", "ok"); F("struct S { x: i64 }", "ok"); F("struct S { x: i64, y: bool, }", "ok"); F("struct S { x: i64; }", "syn"); F("struct S;", "syn"); F("struct S { mut x: i64 }", "syn"); F("struct S { x }", "syn"); F("struct S { x: i64 y: i64 }", "syn"); F("struct S(i64)", "syn")
F("enum E { A, B(i64, bool), C(i64,), }", "ok"); F("enum E { }", "late", note="at least one variant"); F("enum E { A() }", "syn"); F("enum E { A { x: i64 } }", "syn"); F("enum E { A = 1 }", "syn"); F("enum E { ,A }", "syn")
F("const K: i64 = 1;", "ok"); F("const K: i64 = -1;", "ok"); F("const K: i64 = - 1;", "ok"); F("const K: bool = true;", "ok"); F("const K: u8 = b'a';", "ok"); F("const K: i64 = -b'a';", "ok", note="a byte literal is an integer"); F("const K: u8 = 0xff;", "ok"); F("const K: u8 = 256;", "late"); F("const K: u8 = -1;", "late"); F("const K: i8 = -128;", "ok")
F("const K: i64 = 1 + 1;", "syn"); F("const K: i64 = (1);", "syn"); F("const K: i64 = --1;", "syn"); F("const K: bool = -true;", "syn"); F("const K = 1;", "syn"); F("const J: i64 = 1; const K: i64 = J;", "syn"); F("const mut K: i64 = 1;", "syn"); F("const K: i64 = 1", "syn"); F("const K: [i64] = 1;", "late"); F("const K: () = 1;", "late"); F("const K: bool = !true;", "syn"); F("const K: (i64) = 1;", "?", note="`(T)` is `T`; guess: fine"); F("const K: i64 = 1; const K: i64 = 1;", "late")
for t in ["let x = 1;", "pub fn f() { }", ";", "fn f() { } }", "fn f() {", "fn f() { };", "fn if() { }", "1", "fn f() { ) }", "fn f( { }", "struct S { x: i64 } ;"]: F(t, "syn")
F("fn f(a: (i64)) -> i64 { a }", "ok", note="(T) is T"); F("fn f(a: (i64,)) { }", "syn", note="a tuple has at least two components"); F("fn f(a: ()) { }", "?", note="parameters of type ()"); F("fn f(a: (i64, i64,)) { }", "ok"); F("fn f(a: [i64; 3]) { }", "syn"); F("fn f(a: []) { }", "syn"); F("fn f(a: i128) { }", "late"); F("fn f(a: S::T) { }", "syn"); F("fn f(a: (,)) { }", "syn"); F("fn f(a: [[i64]]) { }", "late", note="arrays of arrays"); F("fn f(a: ((i64, bool), [u8])) { }", "ok")

# --- which of several errors
F("fn f() { let x = ; }\n// \u202e", "lex", at="2:4", note="a character that no program may contain comes first"); F("fn f( { }\n$", "lex", at="2:1", note="an unknown token before the grammar"); F("$ \n 0x", "lex", at="1:1", note="the first of two"); F("fn f() { 0x }\n// \u2028", "lex", at="2:4"); F("fn f() { 0x }\n\u00a0", "?", note="is a no-break space a character that no program may contain? it may stand in a comment; guess: 1:10")
F("fn f() { let x: u8 = 256; }\nfn g( { }", "syn", at="2:7"); F("fn f() { ) ( }", "syn", at="1:10"); F("fn f() {\n", "syn"); F("fn f() { let x: T = 1;\n let y = 1 1; }", "syn", at="2:12"); F("fn f() { [] }\n$", "lex", at="2:1"); F("fn f() { a = &mut b; }\nfn ( ) { }", "?", note="is `&mut` in a wrong place a place where the grammar doesn't go on? guess: 1:14")

# --- the limit of 200 levels. (what, how many the document allows, by its list of what a level is)
def chain(n): return "1" + " + 1" * n
LEVELS = [
    ("chain of +", lambda n: "fn f() { let z = " + chain(n) + "; }", 198, "block, n operators, literal"),
    ("chain of &&", lambda n: "fn f() { let z = true" + " && true" * n + "; }", 198, "same"),
    ("parentheses", lambda n: "fn f() { let z = " + "(" * n + "1" + ")" * n + "; }", 198, "block, expression, n expressions inside"),
    ("minus", lambda n: "fn f() { let z = " + "- " * n + "1; }", 198, "block, expression, n operands"),
    ("not", lambda n: "fn f() { let z = " + "!" * n + "true; }", 198, "same"),
    ("as", lambda n: "fn f() { let z = 1" + " as i64" * n + "; }", 198, "block, literal, n"),
    ("fields", lambda n: "fn f(a: i64) { let z = a" + ".x" * n + "; }", 198, "block, name, n"),
    ("components", lambda n: "fn f(a: i64) { let z = a" + ".0" * n + "; }", 198, "same"),
    ("index after index", lambda n: "fn f(a: [i64]) { let z = a" + "[0]" * n + "; }", 198, "same"),
    ("index in index", lambda n: "fn f(a: [i64]) { let z = " + "a[" * n + "0" + "]" * n + "; }", 99, "block, then for each: the index on top of its operands, and an expression inside; or 198 if this is one level"),
    ("array type", lambda n: "fn f(a: " + "[" * n + "i64" + "]" * n + ") { }", 199, "n + 1 types"),
    ("type in parentheses", lambda n: "fn f(a: " + "(" * n + "i64" + ")" * n + ") { }", 199, "same"),
    ("if in if", lambda n: "fn f() { " + "if true { " * n + "}" * n + " }", 99, "block, then an if and a block for each"),
    ("else if", lambda n: "fn f() { if true { }" + " else if true { }" * (n - 1) + " }", 198, "block, n times if, block"),
    ("match in match", lambda n: "fn f(e: E) { " + "match e { _ => " * n + "1" + " }" * n + " }", 99, "block, match, (expression, match) for each further one, expression"),
    ("implications", lambda n: "fn f() requires { true" + " ==> true" * n + " } { }", 199, "no block around it; n operators, literal"),
    ("quantifiers", lambda n: "fn f() requires { " + "".join("forall k%d in 0..1: " % k for k in range(n)) + "true } { }", 199, "each is an expression in the one before"),
    ("calls", lambda n: "fn g(a: i64) -> i64 { a } fn f() { let z = " + "g(" * n + "1" + ")" * n + "; }", 198, "block, n calls, literal"),
    ("while in while", lambda n: "fn f() { " + "while true { " * n + "}" * n + " }", 199, "`while` isn't in the list, so only blocks count, with a condition in the innermost one"),
]

# Names for kinds and files.
WRAP = dict(X="fn f() { let z = %s; }", S="fn f() requires { %s } { }", B="fn f() { %s }", F="%s", R="fn main() -> i64 { %s }")
def whole(c): return WRAP[c["kind"]].replace("%s", c["text"])
if __name__ == "__main__":
    from collections import Counter
    print(len(CASES), "texts,", sum(c["tree"] is not None for c in CASES), "with a tree,", len(LEVELS), "kinds of nesting;", dict(Counter(c["expect"].split(":")[0] for c in CASES)))
