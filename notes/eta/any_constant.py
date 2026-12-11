"""x^k = x (+) c for a constant c = (sigma, a) of any magnitude a > 0, on N rays.

Predicted solutions (one-step lemma with step length a):
  outward:      r u_c        with r^k = r + a,          if k sigma = sigma
  through 0:    m u          with m^k + m = a,           u a k-th root of sigma, u != sigma
  inward:       m u          with m^k = m - a, m > a,    k s_u = s_u, s_u != sigma
Checked against a direct scan of every ray.   python notes/eta/any_constant.py
"""
import numpy as np, itertools

def cm(a, b):
    if a is None: return b
    if b is None: return a
    (s, m), (t, n) = a, b
    if s == t: return (s, m + n)
    if abs(m - n) < 1e-12: return None
    return (s, m - n) if m > n else (t, n - m)

def scan(N, k, c, top=4.0, n=40001):
    out = []
    for s in range(N):
        def g(m):
            r = cm((s, m), c)
            if r is None or r[0] != (k * s) % N: return None
            return m ** k - r[1]
        ms = np.linspace(1e-7, top, n); v = [g(m) for m in ms]
        for i in range(n - 1):
            a, b = v[i], v[i + 1]
            if a is None or b is None: continue
            if a == 0 or a * b < 0:
                lo, hi = ms[i], ms[i + 1]
                for _ in range(60):
                    mid = (lo + hi) / 2
                    if g(lo) * g(mid) <= 0: hi = mid
                    else: lo = mid
                out.append((s, round(lo, 5)))
    return sorted(out)

def pos_roots(f, lo, hi, n=200001):
    xs = np.linspace(lo, hi, n); ys = f(xs); r = []
    for i in range(n - 1):
        if ys[i] == 0 or ys[i] * ys[i + 1] < 0:
            a, b = xs[i], xs[i + 1]
            for _ in range(60):
                mid = (a + b) / 2
                if f(a) * f(mid) <= 0: b = mid
                else: a = mid
            r.append(a)
    return r

def predict(N, k, c):
    sig, a = c; out = []
    if (k * sig) % N == sig:
        for r in pos_roots(lambda m: m ** k - m - a, 1e-7, 10): out.append((sig, round(r, 5)))
    for m in pos_roots(lambda m: m ** k + m - a, 1e-7, 10):
        for u in range(N):
            if (k * u) % N == sig and u != sig: out.append((u, round(m, 5)))
    for m in pos_roots(lambda m: m ** k - m + a, a + 1e-9, 1.0):
        for u in range(N):
            if (k * u) % N == u and u != sig: out.append((u, round(m, 5)))
    return sorted(out)

ok = True
for N, k in [(3, 2), (3, 3), (9, 3), (4, 2), (5, 3), (9, 2)]:
    for sig in range(N):
        for a in (0.05, 0.2, 0.38, 0.5, 1.0, 2.0, 3.0):
            got, want = scan(N, k, (sig, a)), predict(N, k, (sig, a))
            if [(s, round(m, 3)) for s, m in got] != [(s, round(m, 3)) for s, m in want]:
                ok = False; print("mismatch", N, k, sig, a, got, want)
print("all cases agree:", ok)
print("tripod, c = +2:", scan(3, 3, (0, 2.0)))
print("nine rays, c = -2:", scan(9, 3, (3, 2.0)))
print("tripod, c = -0.2:", scan(3, 3, (1, 0.2)))
print("threshold 2/(3 sqrt 3) =", 2 / (3 * 3 ** 0.5))

def corollary_count(N, k, sig, a):
    """Cor. 'Number of solutions': exact count from g = gcd(k, N), h = gcd(k - 1, N) and e."""
    from math import gcd
    g, h = gcd(k, N), gcd(k - 1, N)
    ms = k ** (-1 / (k - 1)); astar = ms * (1 - 1 / k)
    e = 2 if a < astar - 1e-12 else (1 if abs(a - astar) <= 1e-12 else 0)
    if ((k - 1) * sig) % N == 0:
        return 1 + (g - 1) + e * (h - 1)
    t = g if sig % g == 0 else 0
    return t + e * h

if __name__ == "__main__":
    bad = 0; cases = 0
    for N in (2, 3, 4, 5, 6, 9, 12, 18):
        for k in (2, 3, 4):
            for sig in range(N):
                for a in (0.05, 0.2, 0.3, 1.0, 2.0):
                    cases += 1
                    if len(predict(N, k, (sig, a))) != corollary_count(N, k, sig, a): bad += 1; print("mismatch", N, k, sig, a)
    print(f"corollary count agrees with the predicted solutions in {cases - bad}/{cases} cases")
