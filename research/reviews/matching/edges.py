"""Compares matching.troth with the second engine on what test `matching` leaves out. Writes to target/work.

    python3 tools/limit.py --seconds 590 4 python3 research/reviews/matching/edges.py
"""
import array, fcntl, itertools, os, pathlib, random, re, subprocess, termios

WORK = pathlib.Path("target/work")
WORK.mkdir(parents=True, exist_ok=True)
HERE = pathlib.Path("research/reviews/matching")
SOURCE = pathlib.Path("examples/loops/matching.troth").read_text()
ENGINE = pathlib.Path("crates/troth/tests/engine/mod.rs").read_text()
SERVE = pathlib.Path("crates/troth/tests/serve.rs").read_text()
R = random.Random(1)


def both(name, places=100, largest=10**15):
    """The program and the second engine, with other limits."""
    def one(text, old, new):
        assert text.count(old) == 1, old
        return text.replace(old, new)

    troth, rust, exe, second = (WORK / f"{name}{end}" for end in (".troth", "-engine.rs", "", "-second"))
    troth.write_text(one(one(SOURCE, "PLACES: u64 = 100;", f"PLACES: u64 = {places};"), "LARGEST: i64 = 1000000000000000;", f"LARGEST: i64 = {largest};"))
    rust.write_text(one(one(ENGINE, "FULL: usize = 100;", f"FULL: usize = {places};"), "1_000_000_000_000_000;", f"{largest};"))
    orders = "".join(re.search(rf"\n{f}.*?\n[}}\]];?\n", SERVE, re.S)[0] for f in ("const ODD", "fn orders"))
    main = WORK / f"{name}-second.rs"
    main.write_text((HERE / "second.rs").read_text().replace("ENGINE", rust.name) + orders)
    subprocess.run(["target/release/troth", "build", troth, exe], check=True, stdout=subprocess.DEVNULL)
    subprocess.run(["rustc", "-O", "--edition", "2024", "-o", second, main], check=True, stderr=subprocess.DEVNULL)
    return [str(exe)], [str(second)]


def run(command, data):
    return subprocess.run(command, input=data, stdout=subprocess.PIPE, check=True).stdout


def compare(what, pair, data):
    a, b = (run(c, data) for c in pair)
    print(f"{what}: {data.count(10):,} lines, {len(a):,} bytes out, {'the same' if a == b else 'DIFFERENT'}", flush=True)
    if a != b:
        x, y = a.split(b"\n"), b.split(b"\n")
        i = next(i for i, (p, q) in enumerate(itertools.zip_longest(x, y)) if p != q)
        print("   line out", i, x[i - 2:i + 2], y[i - 2:i + 2])


def in_pieces(command, data, size):
    """Writes the next piece only when the last one was read."""
    r, w = os.pipe()
    out = WORK / "pieces.out"
    with open(out, "wb") as f:
        child = subprocess.Popen(command, stdin=r, stdout=f)
    left, at = array.array("i", [0]), 0
    while at < len(data):
        n = size()
        os.write(w, data[at:at + n])
        at += n
        while fcntl.ioctl(r, termios.FIONREAD, left) == 0 and left[0] > 0:
            pass
    os.close(w)
    os.close(r)
    assert child.wait() == 0
    return out.read_bytes()


def sequences(moves, length):
    """Every sequence of moves. A `C` cancels an order of the same sequence. At the end all are cancelled."""
    given, out = 0, []
    for seq in itertools.product(moves, repeat=length):
        base = given
        for side, *rest in seq:
            if side == "C":
                out.append(f"C {base + rest[0]}\n")
            else:
                given += 1
                out.append(f"{side} {rest[0]} {rest[1]}\n")
        out.extend(f"C {n}\n" for n in range(base + 1, given + 1))
    return "".join(out).encode()


def main():
    small, full, few = both("two", places=2), both("full"), both("four", places=2, largest=4)
    sizes = [len(run([full[1][0], str(seed)], b"")) for seed in range(200)]
    print(f"orders(seed, 1000) of the test: {min(sizes)} to {max(sizes)} bytes")

    moves = [(s, p, q) for s in "BS" for p in (1, 2, 3) for q in (1, 2)] + [("C", n) for n in (1, 2, 3)]
    for length in (1, 2, 3, 4, 5):
        compare(f"all sequences of {length}, 2 places", small, sequences(moves, length))
    out = []
    for _ in range(400000):
        x = R.random()
        out.append(f"C {max(1, len(out) - R.randrange(12))}\n" if x < 0.2 else f"{R.choice('BS')} {R.randrange(1, 5)} {R.randrange(1, 6)}\n")
    compare("random, 2 places", small, "".join(out).encode())

    # Every text of up to 7 of these bytes as a line.
    lines = b"".join(bytes(t) + b"\n" for n in range(8) for t in itertools.product(b"BC 01\rx", repeat=n))
    compare("all short lines", full, lines)
    out = []
    for base in ("B 10 7", "S 20 7", "C %d", "B 10 7\r", "C %d\r", "C 0%d", "B 010 007"):
        for at in range(12):
            for byte in range(-1, 256):
                for cut in (0, 1):
                    # One engine for each line, so that the number that `C` needs is 1.
                    line = (base.replace("%d", "1")).encode()
                    if at <= len(line) and byte != 10:
                        out.append(b"B 5 5\n" + line[:at] + (bytes([byte]) if byte >= 0 else b"") + line[at + cut:] + b"\nS 1 5\nS 1 5\n")
    bad = [data for data in dict.fromkeys(out) if run(full[0], data) != run(full[1], data)]
    print(f"one byte changed: {len(set(out)):,} inputs, {len(bad)} different", bad[:3], flush=True)
    top = 10**15
    odd = [f"B {top} {top}", f"S {top} {top}", f"S 1 {top}", f"B 1 {top}", f"B {top + 1} 1", f"B 1 {top + 1}", f"C {top}", f"C {top + 1}",
           "B " + "0" * 100000 + "7 3", "S 3 " + "0" * 100000 + "7", "C " + "0" * 70000 + "1", "B " + "1" * 100000 + " 1", "x" * 200000,
           "B 1 1" + " " * 90000, f"B {2**63} 1", f"B {2**64} 1", f"B {2**64 + 1} 1", "B 1 1\r\r", "\r" * 9, "\0", "B 1\0 1", " ", "", "\r"]
    compare("limits and long lines", full, "".join(f"{R.choice(odd)}\n" for _ in range(500)).encode())

    # Numbers for orders run out after four.
    bad = 0
    for _ in range(4000):
        data = "".join(f"C {R.randrange(1, 6)}\n" if R.random() < 0.3 else f"{R.choice('BS')} {R.randrange(1, 6)} {R.randrange(1, 6)}\n" for _ in range(9)).encode()
        bad += run(few[0], data) != run(few[1], data)
    print(f"4 numbers for orders: 4000 inputs, {bad} different", flush=True)

    parts = ["B 1 1", "S 1 1", "B 12 34", "S 12 3", "C 1", "C 2", "", "\r", "\r\r", "B 1\r1", "S 1 1\r", "\r1", "B 1 1\r\r", "E", "B  1 1", "C 1 "]
    data = "".join(R.choice(parts) + R.choice(["\n", "\r\n"]) for _ in range(5000)).encode() + b"B 1 1"
    want = run(full[1], data)
    for name, size in (("1 byte", lambda: 1), ("1 to 3 bytes", lambda: R.randrange(1, 4)), ("1 to 40 bytes", lambda: R.randrange(1, 41))):
        print(f"pieces of {name}, {len(data):,} bytes:", "the same" if in_pieces(full[0], data, size) == want else "DIFFERENT", flush=True)


main()
