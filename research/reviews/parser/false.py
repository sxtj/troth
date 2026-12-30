"""The same facts with a claim that is false: is the obligation only proved because its facts contradict each other? false.py IN OUT"""
import sys
sys.argv, (src, out) = ["shrink.py"], sys.argv[1:]
code = open("out/shrink.py").read().split("ob = parts(")[0].replace("steps, f, out = sys.argv[1:]", "")
exec(code)
ob = parts(open(src).read().strip()); open(out, "w").write("(ob 0 0 hand " + ob[4] + " (lt 1 0) ())\n")
