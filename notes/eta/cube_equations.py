"""The equations x^k = x (+) c on the hedgehog with N rays, for a unit number c = (tau, 1).

Claim (triaxial.typ, 'The plastic equation with any sign'): for k = 3 and N odd, the solutions are
    rho * c          if c is its own cube root (c = +1),
    kappa * u        for every cube root u of c with u != c,
where rho^3 = rho + 1 and kappa^3 = 1 - kappa; for k = 2 and N = 4 the same with phi and 1/phi.
Checked by scanning every ray and solving for the magnitude.
    python notes/eta/cube_equations.py
"""
import numpy as np

def cm(a, b):                          # (sign, magnitude) or None for 0
    if a is None: return b
    if b is None: return a
    (s, m), (t, n) = a, b
    if s == t: return (s, m + n)
    if abs(m - n) < 1e-12: return None
    return (s, m - n) if m > n else (t, n - m)

def solve(N, k, tau):
    sols = []
    for s in range(N):
        def g(m):                      # residual if the signs match, else None
            lhs = ((k * s) % N, m ** k)
            rhs = cm((s, m), (tau, 1.0))
            if rhs is None or rhs[0] != lhs[0]: return None
            return lhs[1] - rhs[1]
        ms = np.linspace(1e-6, 3, 30001)
        vals = [g(m) for m in ms]
        for i in range(len(ms) - 1):
            a, b = vals[i], vals[i + 1]
            if a is None or b is None: continue
            if a == 0 or a * b < 0:
                lo, hi = ms[i], ms[i + 1]
                for _ in range(60):
                    mid = (lo + hi) / 2; gm = g(mid)
                    if gm is None: break
                    if g(lo) * gm <= 0: hi = mid
                    else: lo = mid
                sols.append((s, round((lo + hi) / 2, 9)))
    return sols

def root(f):
    lo, hi = 0.0, 3.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if f(lo) * f(mid) <= 0: hi = mid
        else: lo = mid
    return round((lo + hi) / 2, 9)
RHO, KAP = root(lambda m: m**3 - m - 1), root(lambda m: m**3 + m - 1)
PHI, IPHI = root(lambda m: m**2 - m - 1), root(lambda m: m**2 + m - 1)

def predicted(N, k, tau, big, small):
    out = []
    for u in range(N):
        if (k * u) % N == tau % N:
            out.append((u, big if u == tau else small))
    return sorted(out)

ok = True
for N in (3, 9, 27, 5, 7, 15):
    for tau in range(N):
        got, want = sorted(solve(N, 3, tau)), predicted(N, 3, tau, RHO, KAP)
        if [(s, round(m, 6)) for s, m in got] != [(s, round(m, 6)) for s, m in want]:
            ok = False; print("mismatch", N, tau, got, want)
print("cubes, N in 3, 9, 27, 5, 7, 15, every unit c:", ok)
ok2 = True
for tau in range(4):
    got, want = sorted(solve(4, 2, tau)), predicted(4, 2, tau, PHI, IPHI)
    if [(s, round(m, 6)) for s, m in got] != [(s, round(m, 6)) for s, m in want]:
        ok2 = False; print("mismatch N=4", tau, got, want)
print("squares on four rays, every unit c:", ok2)
print("examples on nine rays (sign 1 = eta, 3 = -1, 6 = |1):")
for tau in (0, 3, 6, 1):
    print("  c = sign", tau, "->", solve(9, 3, tau))
