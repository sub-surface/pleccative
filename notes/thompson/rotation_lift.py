"""The triaxial rotation of E_8 (multiply every coordinate of the tetracode lattice by omega, i.e. fuse every
coordinate with -1), lifted to an automorphism of the Lie algebra E_8 over Z, and reduced modulo 3.

Lie algebra: Frenkel-Kac construction, [e_a, e_b] = eps(a, b) e_{a+b} for roots a, b with a + b a root, eps a
bimultiplicative 2-cocycle with eps(a, b) eps(b, a) = (-1)^{(a, b)} and eps(a, a) = (-1)^{(a, a)/2}.
Lift: e_a -> eta(a) e_{w a}, with eta chosen so that the bracket is preserved.  We check that the lift preserves
the bracket and has order 3, then compute its Jordan type over F_3 on all 248 dimensions.
    python notes/thompson/rotation_lift.py
"""
import importlib.util, io, contextlib, itertools
import numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("g", os.path.join(HERE, "..", "sporadic", "e8_gradings.py"))
with contextlib.redirect_stdout(io.StringIO()):
    g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
roots = g.roots
def ip(x, y):                                   # inner product from Q(x) = 2/3 sum N(x_i):  (x, y) = 2/3 sum Re(x_i conj y_i) * 2 / 2
    s = 0
    for (a, b), (c, d) in zip(x, y):            # Re((a + b w) conj(c + d w)) = ac + bd - (ad + bc)/2
        s += a * c + b * d - (a * d + b * c) / 2
    return round(2 * s / 3)                      # norm Q(x) = (x, x) = 2/3 * 2 * sum N/2 ... checked below
assert all(ip(r, r) == 2 for r in roots)
add = lambda x, y: tuple((p[0] + q[0], p[1] + q[1]) for p, q in zip(x, y))
negv = lambda x: tuple((-p[0], -p[1]) for p in x)
rot = lambda x: tuple(g.mul(z, (0, 1)) for z in x)          # multiply each coordinate by omega
R = set(roots)
assert all(rot(r) in R for r in roots)
# a Z-basis of the root lattice: simple roots for a generic functional
f = lambda x: sum(c * w for z, w2 in zip(x, (1e6 + 3, 1009.5, 37.25, 3.125)) for c, w in zip(z, (w2, w2 * 0.618)))
pos = [r for r in roots if f(r) > 0]; P = set(pos)
simple = [r for r in pos if not any(add(r, negv(s)) in P for s in pos)]
assert len(simple) == 8
S = np.array([[c for z in r for c in z] for r in simple], dtype=float)
def coords(x):                                  # integer coordinates in the simple-root basis
    v = np.linalg.lstsq(S.T, np.array([c for z in x for c in z], dtype=float), rcond=None)[0]
    n = np.rint(v).astype(int); assert np.allclose(v, n); return n
C = {r: coords(r) for r in roots}
G = np.array([[ip(a, b) for b in simple] for a in simple])
# bimultiplicative cocycle on the basis: eps(a_i, a_j) = (-1)^{G_ij} for i > j, (-1)^{G_ii/2} on the diagonal, 1 for i < j
E = np.zeros((8, 8), dtype=int)
for i in range(8):
    for j in range(8):
        E[i, j] = (G[i, i] // 2) % 2 if i == j else (G[i, j] % 2 if i > j else 0)
def eps(a, b): return -1 if (C[a] @ E @ C[b]) % 2 else 1
# eta: choose eta(simple) = 1 and extend by eta(a + b) = eta(a) eta(b) eps(w a, w b) / eps(a, b) (a quadratic refinement)
def delta_basis(i, j):
    a, b = simple[i], simple[j]
    wa, wb = rot(a), rot(b)
    ca, cb = coords(wa), coords(wb)
    return ((ca @ E @ cb) - E[i, j]) % 2       # exponent of (-1)
D = np.array([[delta_basis(i, j) for j in range(8)] for i in range(8)])
def eta(x):
    n = C[x] if x in C else coords(x)
    e = sum(int(n[i]) * int(n[j]) * int(D[i, j]) for i in range(8) for j in range(8) if i < j) + sum(int(D[i, i]) * int(n[i]) * (int(n[i]) - 1) // 2 for i in range(8))
    e += sum(int(n[i]) * int(D[i, i]) for i in range(8)) * 0
    # D is bimultiplicative in the coordinates: delta(x, y) = (-1)^{n_x D' n_y} with D' = (W^T E W - E); its symmetric part on the diagonal handled above
    return -1 if e % 2 else 1
# general delta(x, y) = eps(wx, wy) / eps(x, y); check eta(x + y) = eta(x) eta(y) delta(x, y) whenever x, y, x + y are roots
bad = 0
for a in roots:
    for b in roots:
        c = add(a, b)
        if c in R:
            d = eps(rot(a), rot(b)) * eps(a, b)
            if eta(c) != eta(a) * eta(b) * d: bad += 1
print("bracket preserved by e_a -> eta(a) e_{wa}:", bad == 0)
# order: x^3 on e_a is eta(a) eta(wa) eta(w^2 a)
prods = set(eta(a) * eta(rot(a)) * eta(rot(rot(a))) for a in roots)
print("products of eta over each orbit of 3 roots:", prods, "-> order 3" if prods == {1} else "")
# Jordan type over F_3: on root lines, each orbit is a 3-cycle with product 1 -> one block J3; on h = L/3L, multiplication by omega
idx = {r: i for i, r in enumerate(roots)}
M = np.zeros((248, 248), dtype=np.int64)
for r in roots: M[idx[rot(r)], idx[r]] = eta(r) % 3
W = np.array([coords(rot(s)) for s in simple]).T     # matrix of w on the simple-root basis (columns)
M[240:, 240:] = W % 3
import importlib
jt = importlib.util.spec_from_file_location("j", os.path.join(HERE, "jordan3.py")); J = importlib.util.module_from_spec(jt); jt.loader.exec_module(J)
print("x^3 = 1 over F_3:", np.array_equal(J.power(M, 3), np.eye(248, dtype=np.int64)))
print("Jordan type over F_3 of the lifted rotation:", J.jordan_type(M))
