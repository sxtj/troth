"""Writes 1,000,000 lines for the matching engine: orders near the same price, and 3 of 10 lines cancel one.

    troth build examples/loops/matching.troth matching && python3 benchmarks/native/orders.py > orders && time ./matching < orders > /dev/null

For a larger book, change PLACES in the program first.
"""
import random

r = random.Random(2)
for i in range(1000000):
    if r.random() < 0.3:
        print(f"C {r.randint(max(1, int(i * 0.7) - 300), int(i * 0.7) + 1)}")
    else:
        print(f"{r.choice('BS')} {r.randint(900, 1100)} {r.randint(1, 30)}")
