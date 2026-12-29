import subprocess,sys,os
D=sys.argv[1]
CK="formal/.lake/build/bin/trothck"
I="(int 0 9)"
def prog(call, muts, extra=""):
    return f"(program (fn f (params {I}) (muts) (locals {I} (pair {I} unit) (pair unit unit) (sum {I} {I})) (ret unit) (req 1) (ens 1) {call}) (fn g (params) (muts {muts}) (locals) (ret unit) (req 1) (ens 1) unit){extra})"
cases={
 "good": prog("(call 1 unit (pair (var 0) (pair (var 1) unit)))", f"{I} {I}"),
 "same twice": prog("(call 1 unit (pair (var 1) (pair (var 1) unit)))", f"{I} {I}"),
 "part": prog("(call 1 unit (pair (var 2) (pair (fst (var 2)) unit)))", f"(pair {I} unit) {I}"),
 "part first": prog("(call 1 unit (pair (fst (var 2)) (pair (var 2) unit)))", f"{I} (pair {I} unit)"),
 "nested pair place": prog("(call 1 unit (pair (pair (var 1) (var 1)) unit))", f"(pair {I} {I})"),
 "fst of overlapping pair": prog("(call 1 unit (pair (fst (pair (var 1) (var 1))) unit))", f"{I}"),
 "fst of a sum": prog("(call 1 unit (pair (fst (var 4)) unit))", f"{I}"),
 "empty twice": prog("(call 1 unit (pair (var 3) (pair (var 3) unit)))", "(pair unit unit) (pair unit unit)"),
 "wrong count": prog("(call 1 unit (pair (var 1) unit))", f"{I} {I}"),
 "no such variable": prog("(call 1 unit (pair (var 77) (pair (var 1) unit)))", f"{I} {I}"),
 "assign to overlapping": prog("(assign (pair (var 1) (var 1)) (pair 1 2))", f"{I}"),
 "ens beyond params": prog("unit", f"{I}").replace("(req 1) (ens 1) (call","(req 1) (ens (var 9)) (call").replace("(req 1) (ens 1) unit","(req 1) (ens (var 9)) unit"),
}
for n,t in cases.items():
    open(f"{D}/t","w").write(t); open(f"{D}/c","w").write("(certs)")
    out=[]
    for c in (["types",f"{D}/t"],["check",f"{D}/t",f"{D}/c"],["vcgen",f"{D}/t"],["run",f"{D}/t"]):
        r=subprocess.run([CK]+c,capture_output=True,text=True,input="(run 0 99 (3))\n"); out.append((c[0],r.returncode,(r.stdout+r.stderr).strip()[:60]))
    print(n,out)
