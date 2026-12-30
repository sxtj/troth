import subprocess, sys, os, glob, tempfile, random
troth = sys.argv[1]; r = random.Random(1); n = 0
for f in sorted(glob.glob("out/loops/*.troth") + glob.glob("examples/loops/*.troth")):
    with tempfile.TemporaryDirectory() as d:
        for v, e in (("old", {"KEEP_ALL": "1"}), ("new", {})):
            b = subprocess.run([troth, "build", f, f"{d}/{v}"], capture_output=True, text=True, env={**os.environ, **e})
            if b.returncode: print(f, v, "not built", (b.stdout + b.stderr)[-600:]); break
        else:
            for size in (0, 1, 5, 200, 70000, 200000):
                data = bytes(r.randrange(256) for _ in range(size))
                # A pipe gives chunks of its own size, so the input comes from a file, 64 kB at a time.
                open(f"{d}/in", "wb").write(data)
                outs = [subprocess.run(c, stdin=open(f"{d}/in", "rb"), capture_output=True) for c in ([troth, "serve", f, "--partial"], [f"{d}/old"], [f"{d}/new"])]
                n += 1
                # `troth serve` reads other chunks than a native program.
                if size > 4096: outs = outs[1:]
                if len({(o.returncode, o.stdout) for o in outs}) != 1: print("DIFFER", f, size, [(o.returncode, o.stdout[:40], o.stderr[:200]) for o in outs])
            print(f, "ok")
print(n, "inputs")
