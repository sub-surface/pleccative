"""Elements of order 3 in the Thompson group Th, acting on its 248-dimensional module over F_3
(ATLAS of Group Representations, ThG1-f3r248B0; this module is the Lie algebra E_8 over F_3), compared
with the triaxial rotation of E_8: multiplication of every coordinate by omega (fusion with -1), lifted to
the Lie algebra.  In characteristic 3 an element of order 3 is unipotent, and its conjugacy invariants on a
module include the Jordan type: the ranks of (x - 1)^k.

    python notes/thompson/jordan3.py <dir with g1.txt g2.txt>

The generators are https://brauer.maths.qmul.ac.uk/Atlas/spor/Th/mtx/ThG1-f3r248B0.m1 and .m2 (MeatAxe text format),
saved as g1.txt and g2.txt.
"""
import sys, random, itertools
import numpy as np
P = 3
def read_mtx(path):
    with open(path) as f:
        head = f.readline().split()
        assert head[:2] == ["1", "3"]
        n = int(head[2]); digits = "".join(ch for ch in f.read() if ch.isdigit())
    return np.array([int(c) for c in digits[: n * n]], dtype=np.int64).reshape(n, n)
def mul(a, b): return (a @ b) % P
def rank_mod3(m):
    m = m.copy() % P; r = 0; rows, cols = m.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i, c]), None)
        if piv is None: continue
        m[[r, piv]] = m[[piv, r]]
        m[r] = (m[r] * m[r, c]) % P            # inverse of 1 is 1, of 2 is 2
        nz = np.nonzero(m[:, c])[0]
        for i in nz:
            if i != r: m[i] = (m[i] - m[i, c] * m[r]) % P
        r += 1
        if r == rows: break
    return r
def jordan_type(x):
    n = x.shape[0]; I = np.eye(n, dtype=np.int64); y = (x - I) % P
    r1 = rank_mod3(y); r2 = rank_mod3(mul(y, y))
    # blocks of size >= 1: n - 0; number of blocks = n - r1; blocks of size >= 2: r1 - r2; size 3: r2
    return {3: r2, 2: (r1 - r2) - r2, 1: (n - r1) - (r1 - r2)}
def order(x, cap=200):
    n = x.shape[0]; I = np.eye(n, dtype=np.int64); y = x.copy()
    for k in range(1, cap + 1):
        if np.array_equal(y, I): return k
        y = mul(y, x)
    return None
def power(x, k):
    r = np.eye(x.shape[0], dtype=np.int64); b = x.copy()
    while k:
        if k & 1: r = mul(r, b)
        b = mul(b, b); k >>= 1
    return r

if __name__ == "__main__":
    d = sys.argv[1]
    a, b = read_mtx(d + "/g1.txt"), read_mtx(d + "/g2.txt")
    print("orders of standard generators:", order(a), order(b), order(mul(a, b)))
    random.seed(3); seen = {}
    x = mul(a, b)
    for trial in range(400):
        x = mul(x, random.choice([a, b, mul(a, b), mul(b, a)]))
        o = order(x)
        if o and o % 3 == 0:
            t = jordan_type(power(x, o // 3))
            key = tuple(sorted(t.items()))
            if key not in seen: seen[key] = o; print("  element order", o, "-> order-3 power, Jordan type", dict(t))
    print("distinct Jordan types of order-3 elements found:", len(seen))
