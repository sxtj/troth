"""Writes versions of frontend/parser.troth that are wrong and that the contract of `main` allows. The contract isn't touched.
    python3 out/planted.py DIR"""
import os, sys
src = open(__file__.rsplit("/", 2)[0] + "/frontend/parser.troth").read()
src = "\n".join(l for l in src.split("\n") if not l.startswith("// run:"))
def change(name, *pairs):
    s = src
    for old, new in pairs: assert s.count(old) == 1, (name, old, s.count(old)); s = s.replace(old, new)
    assert s.split("fn main(")[1].split("\n{\n")[0] == src.split("fn main(")[1].split("\n{\n")[0]
    os.makedirs(f"{sys.argv[1]}/{name}", exist_ok=True); open(f"{sys.argv[1]}/{name}/parser.troth", "w").write(s)
# 1. An `if` or `match` at the end of a block is never its value.
change("branch", ("        if kind[p.pos] == b'}' { return (value, true); }\n        let op = if eat(", "        let op = if eat("))
# 2. Parts of a literal that don't exist.
change("parts", ("p.pos = from + 1;\n        return add(kind, &mut p, if k == RESULT { A_RESULT } else if k == TRUE || k == FALSE { A_BOOL } else { AN_INT }, 0, 0, 0, from);",
                 "p.pos = from + 1;\n        return add(kind, &mut p, if k == RESULT { A_RESULT } else if k == TRUE || k == FALSE { A_BOOL } else { AN_INT }, 18446744073709551615, 1, 2, from);"))
# 3. A node for the name of the first function, as if it were an expression. It belongs to nothing.
change("orphans", ("    let root = p.count;\n", """    if p.count + 2 <= room && p.pos > 2 && kind[1] == NAME {
        let extra = p.count;
        p.op[extra] = A_NAME;
        p.from[extra] = 1;
        p.to[extra] = 2;
        p.count = extra + 1;
    }
    let root = p.count;
"""))
# 4. The last token is ignored, whatever it is.
change("last", ("    if kind[kind.len() - 1] != END { return nothing; }\n    let mut p = parse(kind);", "    let mut most = kind;\n    most[kind.len() - 1] = END;\n    let mut p = parse(most);"))
# 5. No text has a tree.
change("nothing", ("    let mut p = parse(kind);", "    if kind.len() > 0 { return nothing; }\n    let mut p = parse(kind);"))
