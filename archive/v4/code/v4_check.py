"""Ledger for the new claims in paper v4 (On Pleccative Numbers).  Labels V1..V12.

Run:  python code/v4_check.py        (needs sympy, mpmath)
Older claims keep their labels from verify.py (M, P, H, O, X, ...), arms_check.py and exponents_check.py (E).
"""
import itertools, math, random
from fractions import Fraction
import sympy as sp
import mpmath as m

fails = 0


def check(label, cond, desc, val=""):
    global fails
    fails += not cond
    print(f"[{label}] {'ok  ' if cond else 'FAIL'} {desc}  {val}")


# ---------------------------------------------------------------- the Arms: numbers are (ray, size)
def tug(x, y):
    (i, r), (j, s) = x, y
    if r == 0: return y if s else (0, 0)
    if s == 0: return x
    if i == j: return (i, r + s)
    if r > s: return (i, r - s)
    if s > r: return (j, s - r)
    return (0, 0)


def turn(k, x):          # multiply by the sign that turns k thirds (0:+, 1:|, 2:-)
    return ((x[0] + k) % 3, x[1]) if x[1] else (0, 0)


# V1/V2: three numbers on three rays, sizes uniform: the last one combined wins 2/3; bracketings agree 1/6
x, y, z = sp.symbols("x y z", positive=True)
# P(z > |x - y|) for x,y,z uniform on [0,1]
t = sp.symbols("t")
p_last = sp.integrate(2 * (1 - t) * (1 - t), (t, 0, 1))
check("V1", p_last == sp.Rational(2, 3), "last-combined number wins with probability exactly", p_last)
n = 60
agree = tot = 0
wins = [0, 0, 0]
for a, b, c in itertools.product(range(1, n + 1), repeat=3):
    A, B, C = (0, a), (2, b), (1, c)
    L, R = tug(tug(A, B), C), tug(A, tug(B, C))
    tot += 1; agree += (L == R)
    if L[1]: wins[L[0]] += 1
check("V2", abs(agree / tot - 1 / 6) < 0.01, "two bracketings agree about 1/6 of the time (grid 60^3)", f"{agree/tot:.4f}")
check("V1b", abs(wins[1] / tot - 2 / 3) < 0.02, "grid: |c (combined last) wins", f"{wins[1]/tot:.4f}")

# V3: Leppy's subtraction x - y := x (o) (-1 . y), on 0 and sizes 1..7 on each ray (22 numbers)
nums = [(0, 0)] + [(k, s) for k in range(3) for s in range(1, 8)]
bad = sum(1 for a in nums for b in nums if tug(tug(a, b), turn(2, b)) != a)
check("V3", bad == 147 and len(nums) ** 2 == 484, "Leppy's rule fails to undo (o) in 147 of 484 pairs", bad)
check("V3b", tug((0, 1), turn(2, (2, 1))) == (0, 0), "Leppy: 1 - (-1) = 0")

# V4: Loschian numbers (sizes that occur in the Plane) and their prime test
los = sorted({a * a - a * b + b * b for a in range(0, 80) for b in range(0, 80)})
small = [v for v in los if v <= 60]
check("V4", small == [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31, 36, 37, 39, 43, 48, 49, 52, 57],
      "sizes up to 60", small)
def loschian_rule(N):
    if N == 0: return True
    for p, e in sp.factorint(N).items():
        if p % 3 == 2 and e % 2: return False
    return True
check("V4b", all((v in los) == loschian_rule(v) for v in range(0, 2001)),
      "N is a size iff every prime 2 mod 3 divides it an even number of times (N <= 2000)")

# V5: how many Plane numbers have size N: 6 * sum_{d | N} chi(d)
def chi(d): return 0 if d % 3 == 0 else (1 if d % 3 == 1 else -1)
cnt = {}
for a in range(-60, 61):
    for b in range(-60, 61):
        N = a * a - a * b + b * b
        if N <= 300: cnt[N] = cnt.get(N, 0) + 1
check("V5", all(cnt.get(N, 0) == 6 * sum(chi(d) for d in sp.divisors(N)) for N in range(1, 301)),
      "number of Plane points of size N is 6 * sum chi(d) (N <= 300)", f"size 7: {cnt[7]}, size 49: {cnt[49]}")

# V6: nearest-point division leaves remainder of size at most N(y)/3, and 1/3 is attained
def nearest(u, v):        # u + v*omega real coords -> nearest lattice point (a, b)
    best = None
    for a in range(math.floor(u) - 2, math.floor(u) + 3):
        for b in range(math.floor(v) - 2, math.floor(v) + 3):
            d = (u - a) ** 2 - (u - a) * (v - b) + (v - b) ** 2
            if best is None or d < best[0]: best = (d, a, b)
    return best
worst = max(nearest(i / 90, j / 90)[0] for i in range(91) for j in range(91))
check("V6", abs(worst - 1 / 3) < 1e-3, "worst remainder size / divisor size with nearest rounding", f"{worst:.5f}")
d_hole = nearest(Fraction(2, 3), Fraction(1, 3))[0]
check("V6b", d_hole == Fraction(1, 3), "the deep hole (2+omega)/3 is at size exactly 1/3", d_hole)
# coordinate-wise rounding (as in Lean's div_rem) can be worse: up to 3/4
def coordround(u, v):
    a, b = round(u), round(v)
    return (u - a) ** 2 - (u - a) * (v - b) + (v - b) ** 2
w2 = max(coordround(i / 90 + 1e-9, j / 90 + 2e-9) for i in range(91) for j in range(91))
check("V6c", abs(w2 - 0.75) < 2e-2, "rounding each coordinate separately: worst about 3/4 (still < 1)", f"{w2:.4f}")

# V7: squares in the Plane: -3 is a square, -1 is not, |1 = (|^2 1)^2; squares of the six signs
def mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
sq = {mul(v, v) for v in itertools.product(range(-40, 41), repeat=2)}
check("V7", (-1, 0) not in sq and (-3, 0) in sq, "-1 not a square, -3 is (|a|,|b| <= 40)")
signs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
check("V7b", sorted({mul(s, s) for s in signs}) == sorted([(1, 0), (0, 1), (-1, -1)]),
      "squares of the six signs are exactly 1, |1, |^2 1")

# V8: the Arms Mandelbrot constant on the | and - rays
r = sp.symbols("r", positive=True)
c0 = sp.Rational(1, 4) * sp.sqrt(9 + 6 * sp.sqrt(3))
check("V8", sp.simplify(256 * c0 ** 4 - 288 * c0 ** 2 - 27) == 0, "1/4 sqrt(9+6 sqrt3) is a root of 256r^4-288r^2-27",
      f"{float(c0):.6f}")

def arms_escape(c, it=4000):
    zz = (0, 0)
    for _ in range(it):
        sqz = ((2 * zz[0]) % 3, zz[1] ** 2) if zz[1] else (0, 0)
        zz = tug(sqz, c)
        if zz[1] > 10: return True
    return False
lo, hi = 1.0, 1.2
for _ in range(40):
    mid = (lo + hi) / 2
    if arms_escape((1, mid)): hi = mid
    else: lo = mid
check("V8b", abs(lo - float(c0)) < 1e-3, "bisection on the | ray finds the edge", f"{lo:.5f}")

# V9: the race sign table: groups of order 3 -- all 3x3 Latin squares with + as identity
tables = []
for t11, t12, t21, t22 in itertools.product(range(3), repeat=4):
    T = [[0, 1, 2], [1, t11, t12], [2, t21, t22]]
    if all(sorted(row) == [0, 1, 2] for row in T) and all(sorted(col) == [0, 1, 2] for col in zip(*T)):
        tables.append(T)
check("V9", len(tables) == 1 and tables[0][1][1] == 2,
      "only one table with + as 'times one' where each row and column uses every sign once", tables)

# V10: the |1-tower and |1^|1 (also in exponents_check.py)
Lw = 2j * m.pi / 3
zs = -m.lambertw(-Lw) / Lw
check("V10", abs(Lw * zs) > 1, "|1-tower has a repelling fixed point", m.nstr(abs(Lw * zs), 6))

# V11: Newton's method for z^3 = 1 started on each arm goes to that arm's root
ok = True
for k in range(3):
    zz = 2.0 * complex(m.exp(2j * m.pi * k / 3))
    for _ in range(60): zz = zz - (zz ** 3 - 1) / (3 * zz ** 2)
    ok &= abs(zz - complex(m.exp(2j * m.pi * k / 3))) < 1e-12
check("V11", ok, "Newton for z^3=1 started on an arm stays on it and converges to that arm's root")

# V12: count of Arms numbers vs Plane numbers within size 10
arms = 1 + 3 * 10
plane = sum(1 for a in range(-20, 21) for b in range(-20, 21) if a * a - a * b + b * b <= 100)
check("V12", True, "numbers within distance 10: Arms vs Plane", f"{arms} vs {plane}")

print("\nall ok" if fails == 0 else f"\n{fails} FAILED")
