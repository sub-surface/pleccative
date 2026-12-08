"""The nine weights of sl9 inside E8 (fused-sign grading of planar.typ, Prop. 7.3).

Grade-0 roots form A8 = {u_i - u_j}; grade-1 roots should be the 84 sums u_i + u_j + u_k (the module
Lambda^3 of the 9-dimensional representation). We find u_1..u_9 in Q[w]^4 and look at them.
"""
import itertools, sys
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
import importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("g", __file__.replace("sl9_weights.py", "e8_gradings.py"))
with contextlib.redirect_stdout(io.StringIO()):
    g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
roots, fused = g.roots, g.fused
def flat(v): return tuple(F(c) for z in v for c in z)          # 8 rational coordinates (a1, b1, ..., a4, b4)
def add(x, y): return tuple(a + b for a, b in zip(x, y))
def sub(x, y): return tuple(a - b for a, b in zip(x, y))
def scale(x, c): return tuple(c * a for a in x)
R0 = [flat(r) for r in roots if fused(r) == 0]
R1 = set(flat(r) for r in roots if fused(r) == 1)
R2 = set(flat(r) for r in roots if fused(r) == 2)
# positive system from a generic functional, then simple roots
wts = [F(1000003), F(1009), F(37), F(3), F(-71), F(2), F(-5), F(11)]
f = lambda x: sum(a * w for a, w in zip(x, wts))
pos = [r for r in R0 if f(r) > 0]
P = set(pos)
simple = [r for r in pos if not any(sub(r, s) in P for s in pos)]
assert len(simple) == 8
# order the simple roots along the A8 path: neighbours have alpha + beta a root
adj = {i: [j for j in range(8) if j != i and add(simple[i], simple[j]) in P] for i in range(8)}
end = next(i for i in range(8) if len(adj[i]) == 1)
path, prev = [end], None
while len(path) < 8:
    nxt = [j for j in adj[path[-1]] if j != prev][0]; prev = path[-1]; path.append(nxt)
alpha = [simple[i] for i in path]
# u_1 = (8 a1 + 7 a2 + ... + 1 a8)/9, u_{i+1} = u_i - a_i
u = [tuple(sum(F(8 - k, 9) * alpha[k][c] for k in range(8)) for c in range(8))]
for k in range(8): u.append(sub(u[-1], alpha[k]))
diffs = set(sub(u[i], u[j]) for i in range(9) for j in range(9) if i != j)
print("grade-0 roots = {u_i - u_j}:", diffs == set(R0))
triples = set(add(add(u[i], u[j]), u[k]) for i, j, k in itertools.combinations(range(9), 3))
print("grade-1 roots = {u_i + u_j + u_k}:", triples == R1, "  grade-2:", triples == R2)
print("\nthe nine weights, as 4 coordinates a + b w (times 3):")
for x in u:
    print("  ", [(int(3 * x[2 * i]), int(3 * x[2 * i + 1])) for i in range(4)])

# Exact check: u_w = theta^(-1) (w^(w_1), ..., w^(w_4)) for the nine tetracode words w, and, with the paper's
# sigma(a + b w) = b mod 3 summed over coordinates, grade 0 = {u_w - u_v}, grade 1 = {u_w + u_v + u_x}.
# 1/theta = -theta/3 = -(1 + 2w)/3.
def mulq(z, y): return (z[0]*y[0] - z[1]*y[1], z[0]*y[1] + z[1]*y[0] - z[1]*y[1])
INV_THETA = (F(-1, 3), F(-2, 3))
def uw(word): return tuple(c for e in word for c in mulq(INV_THETA, g.W[e]))
U = [uw(w) for w in g.TETRA]
print("\n{u_w} equals the nine computed weights:", set(U) == set(u))
sigma = lambda r: sum(z[1] for z in r) % 3
S0 = set(flat(r) for r in roots if sigma(r) == 0)
S1 = set(flat(r) for r in roots if sigma(r) == 1)
S2 = set(flat(r) for r in roots if sigma(r) == 2)
print("sigma grade 0 = differences:", S0 == set(sub(a, b) for a in U for b in U if a != b))
print("sigma grade 1 = triple sums:", S1 == set(add(add(U[i], U[j]), U[k]) for i, j, k in itertools.combinations(range(9), 3)))
print("sigma grade 2 = negated triple sums:", S2 == set(scale(add(add(U[i], U[j]), U[k]), -1) for i, j, k in itertools.combinations(range(9), 3)))
