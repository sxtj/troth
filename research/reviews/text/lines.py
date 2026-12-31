"""Compares `troth serve` with the description, for lines that are nearly orders.  lines.py TROTH ENGINE [N], with N for every N-th line only"""
import re, subprocess, sys
troth, engine, *every = sys.argv[1:]
MAX = 10**15
book, nr, out = {"B": [], "S": []}, 1, []

def line(l):
    """MATCHING_ENGINE.md, in Python. `l` is without its line feed."""
    global nr
    if l.endswith(b"\r"): l = l[:-1]
    if not l: return
    new, cancel = re.fullmatch(rb"([BS]) ([0-9]+) ([0-9]+)", l), re.fullmatch(rb"C ([0-9]+)", l)
    if cancel and 1 <= int(cancel[1]) <= MAX:
        for side in book.values():
            for o in side:
                if o[1] == int(cancel[1]):
                    side.remove(o)
                    return out.append(f"C {o[2]}")
        return out.append("E")
    if not new or not (1 <= int(new[2]) <= MAX and 1 <= int(new[3]) <= MAX): return out.append("E")
    kind, price, left = new[1].decode(), int(new[2]), int(new[3])
    sign, other = (1, book["S"]) if kind == "B" else (-1, book["B"])
    me, nr = nr, nr + 1
    out.append(f"A {me}")
    while left and other:
        best = min(other, key=lambda o: (sign * o[0], o[1]))
        if sign * best[0] > sign * price: break
        n = min(left, best[2])
        out.append(f"T {best[1]} {best[0]} {n}")
        best[2] -= n; left -= n
        if not best[2]: other.remove(best)
    if left and len(book[kind]) < 100: book[kind].append([price, me, left]); out.append(f"R {left}")
    elif left: out.append(f"F {left}")

N = [b"0", b"00", b"1", b"001", b"0" * 40 + b"7", b"999999999999999", b"1000000000000000", b"0001000000000000000", b"1000000000000001", b"9999999999999999",
     b"9223372036854775807", b"9223372036854775808", b"18446744073709551617", b"99999999999999999999", b"340282366920938463463374607431768211457", b"", b"-1", b"+1", b"1.0"]
lines = [b"%c %s %s" % (k, a, b) for k in b"BS" for a in N for b in N] + [b"C " + a for a in N]
for base in [b"B 1 1", b"S 2 3", b"C 2", b"B 1 1\r", b"C 1\r", b"\r", b""]:
    for at in range(len(base) + 1):
        lines += [base[:at] + bytes([x]) + base[at:] for x in range(256) if x != 10]
        if at < len(base): lines += [base[:at] + bytes([x]) + base[at + 1:] for x in range(256) if x != 10] + [base[:at] + base[at + 1:]]
lines += [b"\r\r", b"\r\r\r", b"\rB 1 1", b"B\r 1 1", b"B 1 1\r\r", b"B 1 1 \r", b"B 1 1\r ", b"B  1 1", b"B 1  1", b"C 1 ", b"C 1 1", b"C  1", b"B", b"B ", b"B 1", b"B 1 ", b"C", b"C ", b"C\r"]
lines = lines[::int(every[0]) if every else 1]
for l in lines: line(l)
got = subprocess.run([troth, "serve", engine], input=b"\n".join(lines) + b"\nB 1 1", capture_output=True).stdout.decode().splitlines()
print(len(lines), "lines,", len(out), "answers,", "the same" if got == out else "DIFFERENT")
if got != out:
    i = next((i for i, (a, b) in enumerate(zip(got, out)) if a != b), min(len(got), len(out)))
    print(i, got[i:i + 3], out[i:i + 3])
