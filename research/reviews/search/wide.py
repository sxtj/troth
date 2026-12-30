"""wide.py PARAMS CALLS FILE: a function with so many `&mut` structs of 225 numbers, and so many calls of it."""
import sys
params, calls = int(sys.argv[1]), int(sys.argv[2])
t = "struct A { " + ", ".join(f"x{i}: u8" for i in range(25)) + " }\nstruct B { " + ", ".join(f"y{i}: A" for i in range(9)) + " }\n"
ps, args = ", ".join(f"s{i}: &mut B" for i in range(params)), ", ".join(f"&mut s{i}" for i in range(params))
t += f"fn g({ps}) {{ }}\nfn f({ps}) {{ {f'g({args}); ' * calls} }}\nfn main() -> u8 {{ 0 }}\n"
open(sys.argv[3], "w").write(t)
