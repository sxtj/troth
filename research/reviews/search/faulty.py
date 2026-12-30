#!/usr/bin/env python3
"""A `trothck` that goes wrong: MODE says how, REAL is the right one. `vcgen` is called once for the program and once for `vacuous`; `second-` means the latter."""
import os, subprocess, sys, signal, time
real, mode = os.environ["REAL"], os.environ["MODE"]
call = "check" if mode.startswith("check-") else "vcgen"
if sys.argv[1] != call: os.execv(real, [real, *sys.argv[1:]])
mode = mode.removeprefix("check-")
count = os.environ["COUNT"]
with open(count, "a") as f: f.write("x")
first = os.path.getsize(count) == 1
if mode.startswith("second-"):
    mode = mode[7:]
    if first: mode = "fine"
elif not first: mode = "fine"
right = subprocess.run([real, *sys.argv[1:]], capture_output=True); out = right.stdout
lines = out.splitlines(True); w = sys.stdout.buffer
def die(): w.flush(); os.kill(os.getpid(), signal.SIGKILL)
if mode == "fine": w.write(out); w.flush(); os._exit(right.returncode)
elif mode == "half-line": w.write(out[:len(out) // 2])
elif mode == "half-lines": w.write(b"".join(lines[:len(lines) // 2]))
elif mode == "nothing": pass
elif mode == "all-ok": w.write(out.replace(b" rejected", b" ok").replace(b" missing", b" ok")); w.flush(); os._exit(right.returncode)
elif mode == "exit0": w.write(out)
elif mode == "half-dies": w.write(b"".join(lines[:len(lines) // 2])); die()
elif mode == "all-dies": w.write(out); die()
elif mode == "all-exit1": w.write(out); w.flush(); os._exit(1)
elif mode == "twice": w.write(out + out)
elif mode == "easier": w.write(b"".join(b" ".join(l.split(b" ")[:4]) + b" () true ())\n" for l in lines))
elif mode == "swapped": w.write(b"".join(reversed(lines)))
elif mode == "no-newline": w.write(out[:-1])
elif mode == "not-utf8": w.write(out + b"\xff\xfe\n")
elif mode == "endless":
    while True: w.write(out)
elif mode == "endless-line":
    while True: w.write(b"(" * 65536)
elif mode == "sleeps": w.write(lines[0]); w.flush(); time.sleep(60)
elif mode == "closes": w.write(out); w.flush(); os.close(1); time.sleep(60)
