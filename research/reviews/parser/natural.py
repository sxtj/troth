"""a <= b and b <= c for all elements give a <= c, among facts as in noisy.py: natural.py FIRST COUNT MOST > FILE. Every third has a case in the claim, every third two bounds."""
import random, sys
sys.argv, args = ["noisy.py", "0", "0", "0"], [int(a) for a in sys.argv[1:]]
import noisy
from shapes import v
N = v(20); e = lambda a: f"(sel {v(a)} (bvar 0))"
forms = [lambda a, b: f"(all 0 {N} (le {e(a)} {e(b)}))", lambda a, b: f"(all 0 {N} (or (lt (bvar 0) {v(10)}) (le {e(a)} {e(b)})))",
         lambda a, b: f"(all 0 {N} (all 0 {N} (or (le (bvar 0) (bvar 1)) (le (sel {v(a)} (bvar 1)) (sel {v(b)} (bvar 0))))))"]
first, count, most = args
for s in range(first, first + count):
    r = random.Random(s); f = forms[s % 3]
    # b[i] <= c[i] and a[i] <= b[i]; for the third form the second fact has the elements in order, so that a[i] <= b[j] <= c[j].
    facts = [noisy.noise(r) for _ in range(r.randint(most // 4, most))] + [f(0, 1), forms[0](1, 2) if s % 3 == 2 else f(1, 2)] + [f"(eq (len {v(a)}) {N})" for a in range(3)]
    print(f"(ob 0 0 natural ({' '.join(facts)}) {f(0, 2)} ())")
