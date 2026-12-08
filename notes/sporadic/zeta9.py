"""Lattices from the nine signs: the ideals (1 - z)^k of Z[z], z = e^{2 pi i/9}, with the trace form Tr(x conj y)."""
import itertools, cmath
from fractions import Fraction
from collections import Counter
N = 9
emb = [cmath.exp(2j * cmath.pi * u / N) for u in (1, 2, 4, 5, 7, 8)]   # the six embeddings
def mulpoly(p, q):          # polynomials in z, reduced mod z^6 + z^3 + 1
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] += a * b
    for d in range(len(r) - 1, 5, -1):
        c = r[d]; r[d] = 0; r[d - 3] -= c; r[d - 6] -= c
    return (r + [0] * 6)[:6]
def ev(p, w): return sum(c * w ** i for i, c in enumerate(p))
def gram(basis):
    vals = [[ev(b, w) for w in emb] for b in basis]
    return [[round(sum((x * y.conjugate()).real for x, y in zip(u, v))) for v in vals] for u in vals]
def det(M):
    M = [[Fraction(x) for x in row] for row in M]; n = len(M); d = Fraction(1)
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return d
def shortest(G, box=2):
    best, cnt = None, 0
    for v in itertools.product(range(-box, box + 1), repeat=6):
        if not any(v): continue
        q = sum(v[i] * G[i][j] * v[j] for i in range(6) for j in range(6))
        if best is None or q < best: best, cnt = q, 1
        elif q == best: cnt += 1
    return best, cnt
one_minus = [1, -1]
for k in range(0, 4):
    g = [1]
    for _ in range(k): g = mulpoly(g, one_minus)
    basis = [mulpoly(g, [0] * j + [1]) for j in range(6)]
    G = gram(basis)
    m, c = shortest(G)
    print(f"(1-z)^{k}:  det {det(G)}  min norm {m}  shortest vectors {c}  (scaled det {det(G) / Fraction(m, 2) ** 6})")
