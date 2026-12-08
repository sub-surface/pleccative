"""k-nacci on the hedgehog with N rays: geometric solutions x = (s, m) of x^k = [x^(k-1), ..., x, +1] (flat sum).

Flat sum on N rays: pool magnitudes per ray; result = (top ray, top total - second total), or 0 on a tie.
For each k, N and sign s, list every magnitude m > 0 solving the equation.
    python notes/nacci/nacci_roots.py
"""
import numpy as np

def flat(N, s, m, k):
    T = np.zeros(N)
    for j in range(k): T[(j * s) % N] += m ** j
    order = np.argsort(-T)
    top, sec = T[order[0]], T[order[1]]
    return (order[0] if top > sec else None), top - sec

def solve(N, k, s, lo=1e-6, hi=4.0, steps=200000):
    ms = np.linspace(lo, hi, steps)
    def g(m):
        r, v = flat(N, s, m, k)
        return (v - m ** k) if r == (k * s) % N else np.nan
    vals = np.array([g(m) for m in ms])
    roots = []
    for i in range(steps - 1):
        a, b = vals[i], vals[i + 1]
        if np.isnan(a) or np.isnan(b): continue
        if a == 0 or a * b < 0:
            x0, x1 = ms[i], ms[i + 1]
            for _ in range(80):
                xm = (x0 + x1) / 2
                gm = g(xm)
                if np.isnan(gm): break
                if g(x0) * gm <= 0: x1 = xm
                else: x0 = xm
            roots.append(round((x0 + x1) / 2, 10))
    return roots

if __name__ == "__main__":
    for N in (3,):
        print(f"N = {N} rays")
        for k in range(2, 13):
            row = {s: solve(N, k, s) for s in range(N)}
            print(f"  k = {k:2d}:  + {row[0]}   - {row[1]}   | {row[2]}")

def predicted(N, k):
    """Root in (0,1) of m^k (1 + 1 + m + ... + m^(N-1)) = 1."""
    f = lambda m: m ** k * (1 + sum(m ** i for i in range(N))) - 1
    a, b = 0.0, 1.0
    for _ in range(100):
        c = (a + b) / 2
        if f(c) < 0: a = c
        else: b = c
    return round((a + b) / 2, 10)

def golden_other(N):
    f = lambda m: m ** N + m - 1
    a, b = 0.0, 1.0
    for _ in range(100):
        c = (a + b) / 2
        if f(c) < 0: a = c
        else: b = c
    return round((a + b) / 2, 10)

if __name__ == "__main__":
    from math import gcd
    print("\nGeneral N: roots on ray s != 0 exist iff N | k s; then the magnitude solves m^(k/d)... check:")
    ok = True
    for N in (2, 4, 5, 6, 9):
        for k in range(2, 2 * N + 2):
            for s in range(1, N):
                r = solve(N, k, s, steps=40000)
                exists = (k * s) % N == 0
                if bool(r) != exists: ok = False; print("  mismatch", N, k, s, r)
                if r:
                    Ne = N // gcd(N, s)               # the ray of s generates a sub-hedgehog with Ne rays
                    if abs(r[0] - predicted(Ne, k)) > 1e-7: ok = False; print("  value mismatch", N, k, s, r, predicted(Ne, k))
    print("  rule 'root iff N | k s, magnitude solves m^k (2 + m + ... + m^(M-1)) = 1 with M = N/gcd(N, s)':", ok)
    print("\nN-nacci and x^N = x (+) +1 share the other-ray root:")
    for N in range(2, 11):
        print(f"  N = {N:2d}: N-nacci {predicted(N, N)}   golden {golden_other(N)}")
