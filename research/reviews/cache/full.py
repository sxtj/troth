#!/usr/bin/env python3
"""A full cache, as many edits could leave it: in front of each line of a real one, COPIES for the same goal that need one fact that isn't
known. full.py REAL OUT COPIES"""
import sys
real, out, copies = sys.argv[1], sys.argv[2], int(sys.argv[3])
lines = open(real).read().splitlines()[1:]
with open(out, "w") as f:
    f.write("troth cache 1\n")
    size = 0
    for k in range(1, copies + 1):
        for l in lines:
            head, cert = l.rsplit(";", 1)
            facts = head.split(";")
            if len(facts) > 2:
                shape, *rest = facts[-1].split(" ")
                facts[-1] = " ".join([str(int(shape) // 2 + k), *rest])
                new = ";".join(facts) + ";" + cert
                f.write(new + "\n")
                size += len(new) + 1
    f.write("\n".join(lines) + "\n")
