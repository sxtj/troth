#!/usr/bin/env python3
"""Times the JSON parser in examples/json: the proof, and the program on large texts, natively and with `troth serve`.

    python3 tools/limit.py --seconds 590 5 python3 benchmarks/json_parser.py [TROTH]      target/release/troth, or another one

Prints tables with the median of 3 runs. The texts are made here: records with white space, as a program would write them for a human, and brackets. Python's `json` and `jq` are there for the order of magnitude. They
do more, because they make values, and nobody has proved them.
"""
import json, os, random, shutil, statistics, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TROTH = sys.argv[1] if len(sys.argv) > 1 else f"{ROOT}/target/release/troth"
FILES = [f"{ROOT}/examples/json/{f}.troth" for f in ("grammar", "tokens", "parse", "minify", "exact")]
# Runs a command, and says what it used. In a process of its own, because the memory is the largest of all children so far.
USAGE = """import json, resource, subprocess, sys
code = subprocess.run(sys.argv[1:]).returncode
u = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps([u.ru_utime + u.ru_stime, u.ru_maxrss * (1 if sys.platform == 'darwin' else 1024)]), file=sys.stderr)
sys.exit(code)"""
PYTHON = "import json, sys; json.dump(json.load(sys.stdin), sys.stdout, separators=(',', ':'), ensure_ascii=False)"


def timed(command, input=None, runs=3):
    """Seconds, processor seconds, the largest memory of one process, and the output."""
    results = []
    for _ in range(runs):
        with open(input or os.devnull, "rb") as f, open(f"{folder}/out", "wb") as out:
            start = time.time()
            p = subprocess.Popen([sys.executable, "-c", USAGE, *command], stdin=f, stdout=out, stderr=subprocess.PIPE, text=True)
            message = p.communicate()[1]
            assert p.returncode == 0, (command, message)
            results.append([time.time() - start, *json.loads(message.splitlines()[-1])])
    return [statistics.median(r[i] for r in results) for i in range(3)] + [open(f"{folder}/out", "rb").read()]


def records(size):
    rng, out = random.Random(1), []
    length = 0
    while length < size:
        out.append({"id": len(out), "name": "Zoë \"%d\"\n" % rng.randrange(10**6), "price": rng.randrange(10**6) / 100, "tags": ["a", "b", None, True][: rng.randrange(5)], "at": {"x": rng.random(), "y": -1e-7}})
        length += 215
    return json.dumps(out, indent=2, ensure_ascii=False).encode()


with tempfile.TemporaryDirectory() as folder:
    exe, evidence = f"{folder}/minify", f"{folder}/evidence"
    print("| | Seconds | Processor seconds | Memory |\n|---|---|---|---|")
    trothck = f"{ROOT}/formal/.lake/build/bin/trothck"
    timed([TROTH, "prove", *FILES, "--evidence", evidence], runs=1)
    tree, certs = f"{evidence}/program.tree", f"{evidence}/program.certs"
    for name, command in {"`troth prove`": [TROTH, "prove", *FILES], "`trothck check` alone, with the certificates": [trothck, "check", tree, certs], "`troth build`": [TROTH, "build", *FILES, exe]}.items():
        wall, cpu, memory, _ = timed(command)
        print(f"| {name} | {wall:.1f} | {cpu:.1f} | {memory / 1e6:.0f} MB |", flush=True)

    print("\n| Text | Program | Seconds | MB a second | Memory |\n|---|---|---|---|---|")
    texts = {"records": records(10**7), "records, five times as long": records(5 * 10**7), "1,000,000 brackets": b"[" * 500_000 + b"]" * 500_000}
    for name, text in texts.items():
        path = f"{folder}/text"
        open(path, "wb").write(text)
        programs = {"native": [exe]}
        if text[1:2] != b"[":
            programs |= {"Python's `json`": [sys.executable, "-c", PYTHON]} | ({"`jq -c .`": ["jq", "-c", "."]} if shutil.which("jq") else {})
        answers = []
        for program, command in programs.items():
            wall, _, memory, out = timed(command, path)
            answers.append(out)
            print(f"| {name}, {len(text) / 1e6:.1f} MB | {program} | {wall:.2f} | {len(text) / 1e6 / wall:.0f} | {memory / 1e6:.0f} MB |", flush=True)
        assert answers[0].rstrip(b"\n") == (json.dumps(json.loads(text), separators=(",", ":"), ensure_ascii=False).encode() if len(answers) > 1 else text)
    # In Lean, an array is a list, so the time grows with the square.
    for size in 5_000, 10_000, 20_000:
        open(f"{folder}/text", "wb").write(text := records(size))
        wall, _, memory, out = timed([TROTH, "serve", *FILES], f"{folder}/text", 1)
        assert out.rstrip(b"\n") == json.dumps(json.loads(text), separators=(",", ":"), ensure_ascii=False).encode()
        print(f"| records, {len(text) / 1e3:.1f} kB | `troth serve`, with the proof | {wall:.1f} | | {memory / 1e6:.0f} MB |", flush=True)
