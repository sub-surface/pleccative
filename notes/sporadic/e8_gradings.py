"""Z_3-gradings of the Lie algebra E8 read off the tetracode lattice L (planar.typ, Theorem 7.1).

Points of Z[w]^4 are stored as 4 pairs (a, b) meaning a + b w.  Any additive map L -> Z_3 grades E8:
the Cartan subalgebra (dim 8) has grade 0, the root space of a root r has grade f(r), and brackets add grades.
We try two triaxial maps:
  word(x)  = sum of the letters of the tetracode word x mod theta       (letters: a + b mod 3)
  fused(x) = sum over coordinates of the theta-coefficient of x mod 3, where x = c + d*theta mod 3;
             on a unit +-w^e this is -+e (the exponent of w, i.e. the sign of the coordinate).
and report the dimensions of the three graded pieces and the type of the grade-0 subalgebra (from its root count).
"""
import itertools
from collections import Counter
W = [(1, 0), (0, 1), (-1, -1)]                       # 1, w, w^2
def neg(z): return (-z[0], -z[1])
def mul(z, u): return (z[0]*u[0] - z[1]*u[1], z[0]*u[1] + z[1]*u[0] - z[1]*u[1])
THETA = (1, 2)
TETRA = [(a, b, (a + b) % 3, (a - b) % 3) for a in range(3) for b in range(3)]
roots = []
for i in range(4):                                     # 24 roots theta * unit in one place
    for u in W + [neg(w) for w in W]:
        v = [(0, 0)] * 4; v[i] = mul(THETA, u); roots.append(tuple(v))
for word in TETRA:                                     # 216 roots: signs at the letters of a nonzero word
    if not any(word): continue
    places = [i for i in range(4) if word[i]]
    for es in itertools.product(range(3), repeat=3):
        v = [(0, 0)] * 4
        for p, e in zip(places, es):
            v[p] = W[e] if word[p] == 1 else neg(W[e])
        roots.append(tuple(v))
assert len(roots) == 240 and len(set(roots)) == 240
def mod_theta(z): return (z[0] + z[1]) % 3                # a + b w  ->  a + b  in F_3
def theta_coeff(z):                                     # z = c + d*theta mod 3; theta = 1 + 2w, so w = (theta - 1)/2 = 2(theta - 1) mod 3
    a, b = z                                            # a + b w = a + 2b(theta - 1) = (a - 2b) + 2b theta
    return (2 * b) % 3
def word(v): return sum(mod_theta(z) for z in v) % 3
def fused(v): return sum(theta_coeff(z) for z in v) % 3
TYPES = {72: "A8 (sl9)", 78: "E6 + A2", 126: "E7 + T1", 84: "D7 + T1"}
for name, f in (("word", word), ("fused", fused), ("word + fused", lambda v: (word(v) + fused(v)) % 3)):
    c = Counter(f(r) for r in roots)
    dims = {g: c[g] + (8 if g == 0 else 0) for g in range(3)}
    print(f"{name:13s} roots per grade {dict(sorted(c.items()))}  dims {dims}  grade 0 = {TYPES.get(c[0], '?')}")
# check additivity on a sample: f(r + s) = f(r) + f(s) whenever r + s is a root
add = lambda x, y: tuple((p[0] + q[0], p[1] + q[1]) for p, q in zip(x, y))
rs = set(roots); bad = 0
for r in roots:
    for s in roots:
        t = add(r, s)
        if t in rs and (fused(t) - fused(r) - fused(s)) % 3: bad += 1
print("fused is additive on root sums:", bad == 0)

# Identify the grade-0 root systems: rank, and the number of irreducible components (connected under non-orthogonality).
import numpy as np
def vec(v): return np.array([c for z in v for c in (z[0] - z[1] / 2, z[1] * 3 ** 0.5 / 2)])   # a + b w in R^2
def components(rs):
    vs = [vec(r) for r in rs]; n = len(vs); seen = [False] * n; comps = []
    for i in range(n):
        if seen[i]: continue
        stack, comp = [i], 0; seen[i] = True
        while stack:
            j = stack.pop(); comp += 1
            for k in range(n):
                if not seen[k] and abs(vs[j] @ vs[k]) > 1e-9: seen[k] = True; stack.append(k)
        comps.append(comp)
    return sorted(comps)
for name, f in (("word", word), ("fused", fused)):
    g0 = [r for r in roots if f(r) == 0]
    print(f"{name:6s} grade-0 roots: rank {np.linalg.matrix_rank(np.array([vec(r) for r in g0]))}, component sizes {components(g0)}")

# The word grading is the residue of the second coordinate (the letters of (a, b, a+b, a-b) sum to 3a + b = b mod 3).
# Grade 0: the 6 roots theta*u in place 2 (A2, the three signs and their negatives scaled by theta) and the 72 roots
# with x_2 = 0 (E6). Grade 1: a sign in place 2 times one of 27 vectors in the other places, the same 27 for each sign.
print("\nword grade = residue of coordinate 2:", all(word(r) == mod_theta(r[1]) for r in roots))
A2 = [r for r in roots if word(r) == 0 and r[1] != (0, 0)]
E6 = [r for r in roots if r[1] == (0, 0)]
print("A2 = theta*units in place 2:", sorted(A2) == sorted(tuple((0, 0) if i != 1 else mul(THETA, u) for i in range(4)) for u in W + [neg(w) for w in W]),
      " E6 roots (x_2 = 0):", len(E6), components(E6))
rest = {e: set((r[0], r[2], r[3]) for r in roots if r[1] == W[e]) for e in range(3)}
print("grade 1 = (sign in place 2) x 27:", [len(rest[e]) for e in range(3)], "same 27 for each sign:", rest[0] == rest[1] == rest[2])
print("grade 1 roots with a sign in place 2:", sum(1 for r in roots if word(r) == 1 and r[1] in W), "of", sum(1 for r in roots if word(r) == 1))
