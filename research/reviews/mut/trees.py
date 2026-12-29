#!/usr/bin/env python3
"""Trees that the front end can't make, most of them with places that overlap. Prints what `trothck` says.

    python3 tools/limit.py --seconds 60 4 python3 research/reviews/mut/trees.py
"""
import os, subprocess, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
CK = f"{ROOT}/formal/.lake/build/bin/trothck"
I = "(int 0 9)"


def prog(call, muts):
    return f"""(program (fn f (params {I}) (muts) (locals {I} (pair {I} unit) (pair unit unit) (sum {I} {I})) (ret unit) (req 1) (ens 1) {call})
        (fn g (params) (muts {muts}) (locals) (ret unit) (req 1) (ens 1) unit))"""


CASES = {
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

with tempfile.TemporaryDirectory() as d:
    tree, certs = f"{d}/tree", f"{d}/certs"
    for name, text in CASES.items():
        with open(tree, "w") as f:
            f.write(text)
        with open(certs, "w") as f:
            f.write("(certs)")
        print(name)
        for command in (["types", tree], ["check", tree, certs], ["vcgen", tree], ["run", tree]):
            r = subprocess.run([CK, *command], capture_output=True, text=True, input="(run 0 99 (3))\n")
            print(f"    {command[0]:6} {r.returncode} {(r.stdout + r.stderr).strip()}")
