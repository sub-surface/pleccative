"""Reproduce and extend the computed-data table of triaxial.typ (Appendix B).

For each sequence of n unit numbers (s_1, 1), ..., (s_n, 1), compute the set of values of all bracketings of
s_1 (+) ... (+) s_n in that order (interval DP), and the flat sum. Numbers are (sign, magnitude) with magnitude
an integer; 0 is (None, 0). Rotating every sign by the same amount (fusion with a unit) preserves everything,
so we fix s_1 = + and multiply by 3.
    python notes/oeis/bracketings.py [nmax]
"""
import sys, itertools
from functools import lru_cache

def cm(x, y):
    (s, a), (t, b) = x, y
    if a == 0: return y
    if b == 0: return x
    if s == t: return (s, a + b)
    if a > b: return (s, a - b)
    if b > a: return (t, b - a)
    return (None, 0)

def flat(seq):
    tot = [seq.count(k) for k in range(3)]
    order = sorted(range(3), key=lambda k: -tot[k])
    t1, t2 = tot[order[0]], tot[order[1]]
    return (order[0], t1 - t2) if t1 > t2 else (None, 0)

def values(seq):
    n = len(seq)
    V = {}
    for i in range(n): V[i, i] = {(seq[i], 1)}
    for L in range(2, n + 1):
        for i in range(n - L + 1):
            j = i + L - 1
            V[i, j] = {cm(x, y) for k in range(i, j) for x in V[i, k] for y in V[k + 1, j]}
    return V[0, n - 1]

nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
print("n  agree  flat_in  total_values  max_values  flat_zero")
for n in range(1, nmax + 1):
    agree = flat_in = total = mx = fz = 0
    for rest in itertools.product(range(3), repeat=n - 1):
        seq = (0,) + rest
        V = values(seq)
        f = flat(seq)
        agree += len(V) == 1
        flat_in += f in V
        total += len(V)
        mx = max(mx, len(V))
        fz += f == (None, 0)
    print(n, 3 * agree, 3 * flat_in, 3 * total, mx, 3 * fz, flush=True)
