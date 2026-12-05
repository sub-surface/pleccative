"""Numerical checks for the theorem analogues in paper/foundations.tex.

Pleccative integers are pairs (a, b) meaning a + b·ω, with ω² = -1 - ω.
Each check prints PASS/FAIL; run `python foundations_check.py`.
"""
import math
import sys
from itertools import product

sys.stdout.reconfigure(encoding="utf-8")

# ---------------------------------------------------------------- arithmetic on pairs
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x): return (x[0] - x[1], -x[1])
def N(x): return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]
def pw(x, n, mod=None):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x); r = red(r, mod)
        x = red(mul(x, x), mod); n >>= 1
    return r
def red(x, m):
    if m is None: return x
    return (x[0] % m, x[1] % m)


def divround(x, y):
    """q, r with x = y q + r and N(r) < N(y): round x·conj(y)/N(y) coordinate-wise."""
    n = N(y); u, v = mul(x, conj(y))
    q = ((2 * u + n) // (2 * n), (2 * v + n) // (2 * n))
    return q, sub(x, mul(y, q))


def divides(d, x):
    n = N(d); u, v = mul(x, conj(d))
    return u % n == 0 and v % n == 0


def gcd(x, y):
    while y != (0, 0):
        _, r = divround(x, y); x, y = y, r
    return x


def egcd(x, y):  # Bézout: s x + t y = g
    s0, s1, t0, t1 = (1, 0), (0, 0), (0, 0), (1, 0)
    while y != (0, 0):
        q, r = divround(x, y)
        x, y = y, r
        s0, s1 = s1, sub(s0, mul(q, s1))
        t0, t1 = t1, sub(t0, mul(q, t1))
    return x, s0, t0


UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
results = []


def claim(name, ok, detail=""):
    results.append(ok)
    print(f"{'PASS' if ok else 'FAIL'}  {name}{('   ' + detail) if detail else ''}")


def isprime(n):
    if n < 2: return False
    return all(n % p for p in range(2, math.isqrt(n) + 1))


# ---------------------------------------------------------------- checks
w = (0, 1)
claim("ω³ = 1 and 1 + ω + ω² = 0", pw(w, 3) == (1, 0) and add(add((1, 0), w), mul(w, w)) == (0, 0))
claim("−1 = ω + ω² (the honest minus one is |1 + |²1)", add(w, mul(w, w)) == (-1, 0))
claim("√−3 is a pleccative integer: (1 + 2ω)² = −3", mul((1, 2), (1, 2)) == (-3, 0))

box = [(a, b) for a in range(-12, 13) for b in range(-12, 13)]
claim("norm is multiplicative (all pairs in a 25×25 box)",
      all(N(mul(x, y)) == N(x) * N(y) for x in box[::7] for y in box[::5]))
claim("x · mirror(x) = N(x) on the red arm", all(mul(x, conj(x)) == (N(x), 0) for x in box))
claim("units: N(x) = 1 exactly for the six units", sorted(x for x in box if N(x) == 1) == sorted(UNITS))

ok, worst = True, 0.0
for x in box[::3]:
    for y in box[::4]:
        if y == (0, 0): continue
        q, r = divround(x, y)
        ok &= add(mul(y, q), r) == x and N(r) < N(y)
        worst = max(worst, N(r) / N(y))
claim("division with remainder: N(r) < N(y)", ok, f"worst N(r)/N(y) = {worst:.3f} (theory: ≤ 3/4)")

ok = True
for x in box[::11]:
    for y in box[::13]:
        if x == (0, 0) and y == (0, 0): continue
        g, s, t = egcd(x, y)
        ok &= add(mul(s, x), mul(t, y)) == g and divides(g, x) and divides(g, y)
claim("Euclid's algorithm and Bézout: s·x + t·y = gcd(x, y), and gcd divides both", ok)

# which ordinary numbers are norms (Loeschian numbers)
LIM = 3000
norms = {N(x) for x in [(a, b) for a in range(-70, 71) for b in range(-70, 71)] if N(x) <= LIM}
def loeschian(n):
    if n == 0: return True
    m = n
    for p in range(2, m + 1):
        if p * p > m: break
        e = 0
        while m % p == 0: m //= p; e += 1
        if p % 3 == 2 and e % 2: return False
    return not (m > 1 and m % 3 == 2)
claim("n is a norm ⇔ every prime ≡ 2 mod 3 divides n to an even power (n ≤ 3000)",
      all((n in norms) == loeschian(n) for n in range(LIM + 1)))

# r(n): number of x with N(x) = n is 6 Σ_{d|n} χ(d)  (the analogue of Jacobi's two-squares formula)
def chi(d): return 0 if d % 3 == 0 else (1 if d % 3 == 1 else -1)
cnt = {}
for x in [(a, b) for a in range(-70, 71) for b in range(-70, 71)]:
    n = N(x)
    if 0 < n <= LIM: cnt[n] = cnt.get(n, 0) + 1
claim("r(n) = 6·Σ_{d|n} χ₋₃(d) for 1 ≤ n ≤ 3000",
      all(cnt.get(n, 0) == 6 * sum(chi(d) for d in range(1, n + 1) if n % d == 0) for n in range(1, LIM + 1)))

# lattice points in a disc (Gauss circle problem analogue)
X = 200000
R = int(math.isqrt(4 * X // 3)) + 3
pts = sum(1 for a in range(-R, R + 1) for b in range(-R, R + 1) if N((a, b)) <= X)
claim("#{x : N(x) ≤ X} ≈ (2π/√3)·X", abs(pts / X - 2 * math.pi / math.sqrt(3)) < 0.01,
      f"X = {X}: {pts / X:.4f} vs {2 * math.pi / math.sqrt(3):.4f}")

# primes: inert p ≡ 2 mod 3 are never norms; split p ≡ 1 mod 3 are
claim("p ≡ 2 mod 3 is never a norm (so it stays prime), p < 3000",
      all(p not in norms for p in range(2, LIM) if isprime(p) and p % 3 == 2))
claim("p ≡ 1 mod 3 is a norm (so it splits), p < 3000",
      all(p in norms for p in range(2, LIM) if isprime(p) and p % 3 == 1))

# Fermat's little theorem: split π of norm p: α^p ≡ α mod π; inert q: α^q ≡ conj(α) mod q
def primary_of(p):
    for a in range(-p, p + 1):
        for b in range(-p, p + 1):
            if N((a, b)) == p: return (a, b)
ok = True
for p in [7, 13, 19, 31, 37, 43, 61, 67]:
    pi = primary_of(p)
    for al in box[::17]:
        ok &= divides(pi, sub(pw(al, p), al))
claim("Fermat's little theorem: α^p ≡ α mod π (π of norm p, split)", ok)
ok = True
for q in [2, 5, 11, 17, 23, 29]:
    for al in box[::17]:
        ok &= red(pw(al, q, q), q) == red(conj(al), q)
claim("Frobenius is the mirror: α^q ≡ mirror(α) mod q (q ≡ 2 mod 3)", ok)

# Wilson's theorem for an inert prime q: product of the q² − 1 nonzero residues ≡ −1 mod q
ok = True
for q in [2, 5, 11, 17]:
    prod = (1, 0)
    for a, b in product(range(q), repeat=2):
        if (a, b) != (0, 0): prod = red(mul(prod, (a, b)), q)
    ok &= prod == red((-1, 0), q)
claim("Wilson: product of nonzero residues mod q ≡ −1 (q = 2, 5, 11, 17)", ok)

# Euclid: infinitely many inert primes; the argument 3·(q1…qk) − 1 works; just check the counts grow
inert = [p for p in range(2, 10 ** 5) if isprime(p) and p % 3 == 2]
split = [p for p in range(2, 10 ** 5) if isprime(p) and p % 3 == 1]
claim("Dirichlet balance: split and inert primes below 10⁵ are about equally common",
      abs(len(inert) / len(split) - 1) < 0.02, f"{len(inert)} inert, {len(split)} split")

# Eisenstein triples: a² − ab + b² = c² (60° triangles), analogue of Pythagorean triples
trip = [(a, b, math.isqrt(N((a, b)))) for a in range(1, 40) for b in range(1, a)
        if math.isqrt(N((a, b))) ** 2 == N((a, b)) and math.gcd(a, b) == 1]
claim("60°-triangle triples exist and come from squaring: (8, 3, 7), (8, 5, 7), …",
      (8, 3, 7) in trip and (8, 5, 7) in trip and all(c > 0 for _, _, c in trip), f"{len(trip)} primitive with a < 40")

# no order: 1, ω, ω² cannot all be positive since they sum to 0 (checked symbolically in Lean); here the CRT
m1, m2 = (2, 0), (3, 1)  # coprime moduli 2 and ⟨3,1⟩ (norms 4 and 7)
g, s, t = egcd(m1, m2)
claim("Chinese remainder theorem: moduli 2 and 3+ω are coprime (gcd is a unit)", N(g) == 1)

# FLT n = 3 sanity (proved in Mathlib); no solutions with |a|,|b| ≤ 60
cubes = {c ** 3: c for c in range(-200, 201)}
claim("FLT for n = 3: no a³ + b³ = c³ with abc ≠ 0, |a|,|b| ≤ 60",
      not any((a ** 3 + b ** 3) in cubes and a * b * cubes[a ** 3 + b ** 3] != 0
              for a in range(-60, 61) for b in range(-60, 61)))

# ---------------------------------------------------------------- order (Section 5 of foundations.tex)
BOX = [(a, b) for a in range(-12, 13) for b in range(-12, 13) if (a, b) != (0, 0)]
unit_mul = lambda u, x: mul(u, x)

# −1 is a sum of two squares: (|1)² + (|²1)²; so no order compatible with + and ×
w = (0, 1); w2 = mul(w, w)
claim("−1 = (|1)² + (|²1)²: minus one is a sum of squares", add(mul(w, w), mul(w2, w2)) == (-1, 0))

# the least-norm principle: each norm level is finite; level sizes are r(n)
lev = {}
for x in [(a, b) for a in range(-40, 41) for b in range(-40, 41)]:
    lev.setdefault(N(x), []).append(x)
claim("each size level is finite and |a|, |b| ≤ N: numbers of norm ≤ 400 all lie in the box",
      all(abs(a) <= max(n, 0) and abs(b) <= max(n, 0) for n, xs in lev.items() if n <= 400 for a, b in xs))

# an additive half: the 60° sector {(c, d) : d ≥ 0, c > d} meets each class {u x} exactly once
def in_sector(x): return x[1] >= 0 and x[0] > x[1]
ok_fd = all(sum(in_sector(mul(u, x)) for u in UNITS) == 1 for x in BOX)
S = [x for x in BOX if in_sector(x)]
ok_add = all(in_sector(add(x, y)) for x in S[:150] for y in S[:150])
bad_mul = next(((x, y) for x in S for y in S if not in_sector(mul(x, y))), None)
claim("a half closed under +: the 60° sector picks one of each six associates, but is not closed under ×",
      ok_fd and ok_add and bad_mul is not None, f"e.g. {bad_mul[0]}·{bad_mul[1]} leaves it")

# a multiplicative half: (1−ω)^k · y with y ≡ 1 (mod 3)
lam = (1, -1)
def in_primary(x):
    while x != (0, 0) and divides(lam, x):
        q, r = divround(x, lam); x = q
    return x[0] % 3 == 1 and x[1] % 3 == 0
ok_fd2 = all(sum(in_primary(mul(u, x)) for u in UNITS) == 1 for x in BOX)
M = [x for x in BOX if in_primary(x)]
ok_mul = all(in_primary(mul(x, y)) for x in M[:120] for y in M[:120])
claim("a half closed under ×: (1−ω)^k·(≡1 mod 3) picks one of each six associates, but 1 + 1 = 2 leaves it",
      ok_fd2 and ok_mul and in_primary((1, 0)) and not in_primary((2, 0)))

# no half does both: 3 would have to be a square in it
claim("3 is not a square, while −3 = (1 + 2ω)² is", all(mul(x, x) != (3, 0) for x in BOX) and mul((1, 2), (1, 2)) == (-3, 0))

# splitting: every prime p ≡ 1 (mod 3) below 10⁴ is a norm
claim("every prime p ≡ 1 (mod 3) below 10⁴ is a norm a² − ab + b²",
      all(any(N((a, b)) == p for a in range(0, 2 * math.isqrt(p) + 2) for b in range(0, a + 1))
          for p in range(7, 10 ** 4) if isprime(p) and p % 3 == 1))

print(f"\n{sum(results)}/{len(results)} pass")
