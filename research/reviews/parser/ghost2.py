"""ghost.py with many `if`, `else if` and `match` whose branches do things only for proofs, or change what nobody reads.
    ghost2.py DIR FIRST COUNT"""
import sys
import ghost

class Gen(ghost.Gen):
    def lemma(self):
        can = [f for f in self.fns if f["ret"] == "()" and f is not self.this and all(h != "&mut " for h, _ in f["ps"])]
        return self.call("()", 1, only=self.r.choice(can)) if can and not self.pure else None
    def quiet(self, deep):
        """A statement that does nothing for a result, except in rare cases."""
        r, x = self.r, self.r.random()
        if x < .4:
            c = self.lemma()
            if c: return c + ";"
        if x < .55:
            ps = self.paths("[i64]"); return f"prove {r.choice(ps)}.len() >= 0;" if ps else ""
        if x < .7:
            v, ty = self.name(), r.choice(["i64", "[i64]", "S", "u64"]); return f"let mut {v}: {ty} = {self.exp(ty)}; {v} = {self.exp(ty)};"
        if x < .9 and deep: return self.nothing(deep - 1)
        if x < .93: return super().stmt(max(deep - 1, 0))
        if x < .95 and self.paths("i64", True): return f"{r.choice(self.paths('i64', True))} = {self.exp('i64')};"
        if x < .96: return f"return{self.end()};"
        if x < .97: return "assert true;"
        return ""
    def some_quiet(self, deep):
        old = dict(self.scope); out = []
        for _ in range(self.r.randint(0, 3)):
            out.append(self.quiet(deep))
            if "return" in out[-1]: break  # what follows could be `unreachable-code`
        self.scope = old; return " ".join(out)
    def nothing(self, deep):
        r = self.r
        if r.random() < .25 and self.paths("E"):
            arms = []
            for pat, new in (("E::None", {}), ("E::One(P1)", {"P1": "i64"}), ("E::Many(P1, P2)", {"P1": "[i64]", "P2": "i64"}), ("E::Deep(P1, _)", {"P1": "S"})):
                before = dict(self.scope); names = {p: self.name() for p in new}
                for p, t in new.items(): pat = pat.replace(p, names[p]); self.scope[names[p]] = (t, False)
                arms.append(f"{pat} => {{ {self.some_quiet(deep)} }}"); self.scope = before
            if r.random() < .3: arms[-1] = f"_ => {{ {self.some_quiet(deep)} }}"
            return f"match {self.exp('E', 1)} {{ {' '.join(arms)} }}"
        out = f"if {self.exp('bool')} {{ {self.some_quiet(deep)} }}"
        while r.random() < .35: out += f" else if {self.exp('bool')} {{ {self.some_quiet(deep)} }}"
        if r.random() < .4: out += f" else {{ {self.some_quiet(deep)} }}"
        return out
    def stmt(self, deep): return self.nothing(deep) if self.r.random() < .4 else super().stmt(deep)

if __name__ == "__main__":
    ghost.Gen = Gen
    folder, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, first + count):
        text, _ = ghost.program(seed); open(f"{folder}/{seed}.troth", "w").write(text)
        open(f"{folder}/{seed}.calls", "w").write("".join("main|" + "|".join(a) + "\n" for a in (["0", "3", "[]", "[1]"], ["2", "-7", "[1,2,3]", "[4,5]"], ["5", "11", "[9,8,7,6,5,4,3]", "[1,2,3,4,5,6]"])))
