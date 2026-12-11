"""Flat separation and zeros of flat polynomials on the tripod.

1. Flat separation: given ray totals t = (t0, t1, t2) of some terms and a target a, find all x with
   flatsum(terms, x) = a.  Compares a brute-force scan with the closed form of triaxial.typ.
2. Zeros of flat polynomials p(x) = [a0, a1 x, ..., an x^n]: robust and 60-digit zero counts, polynomials
   with 2n zeros for n <= 7, a ray with more zeros than changes of ray, and (with --search) the search.
    python notes/flat/flat_separation.py
"""
import random, itertools, sys
import numpy as np

def F(v):
    """Flat sum of a vector of ray totals: (sign, magnitude) or None for 0."""
    order = sorted(range(3), key=lambda i: -v[i])
    if abs(v[order[0]] - v[order[1]]) < 1e-9: return None
    return (order[0], v[order[0]] - v[order[1]])

def same(x, y, tol=1e-7):
    if x is None or y is None: return x is None and y is None
    return x[0] == y[0] and abs(x[1] - y[1]) < tol

def closed_form(t, a):
    """Solutions x = (s, m), m > 0, of F(t + m e_s) = a, as points (s, m) and intervals (s, lo, hi]."""
    pts, ivs = [], []
    if a is None:
        u = max(t)
        tops = [i for i in range(3) if abs(t[i] - u) < 1e-12]
        for s in range(3):
            if s in tops:
                continue
            if len(tops) >= 2:            # already tied: any m up to the tie keeps it
                ivs.append((s, 0.0, u - t[s]))
            else:
                pts.append((s, u - t[s]))
        return pts, ivs
    sg, al = a
    others = [i for i in range(3) if i != sg]
    m = al + max(t[i] for i in others) - t[sg]           # x on the ray of a
    if m > 1e-12: pts.append((sg, m))
    for s in others:                                       # x on another ray
        o = [i for i in others if i != s][0]
        if t[sg] - al > t[o] + 1e-12:
            m = t[sg] - al - t[s]
            if m > 1e-12: pts.append((s, m))
        elif abs(t[sg] - al - t[o]) <= 1e-12 and t[o] > t[s] + 1e-12:
            ivs.append((s, 0.0, t[o] - t[s]))
    return pts, ivs

def check_sep(trials=3000):
    rng = random.Random(1)
    for _ in range(trials):
        t = [rng.choice([0, 1, 2, 3, 5]) + rng.choice([0, 0.5]) for _ in range(3)]
        a = None if rng.random() < 0.2 else (rng.randrange(3), rng.choice([0.5, 1, 2, 3]))
        pts, ivs = closed_form(t, a)
        for s in range(3):
            for m in np.linspace(0.01, 12, 2397):
                v = list(t); v[s] += m
                ok = same(F(v), a)
                pred = any(p[0] == s and abs(p[1] - m) < 1e-9 for p in pts) or \
                       any(i[0] == s and i[1] < m <= i[2] + 1e-12 for i in ivs)
                if ok != pred:
                    return False, (t, a, s, m, pts, ivs)
            # isolated points must actually solve
            for p in pts:
                if p[0] == s:
                    v = list(t); v[s] += p[1]
                    if not same(F(v), a): return False, (t, a, p)
    return True, None

def ray_zeros(T):
    """(tripod and N rays) see ray_zeros_N."""
    return ray_zeros_N(T)

def ray_zeros_N(T):
    """Positive m at which the two largest of the polynomials T[0], T[1], T[2] (coefficient arrays,
    nonnegative, lowest degree first) are equal. Roots of each difference are polished by Newton's
    method, and the tie and ordering are tested with a relative tolerance."""
    found = []
    N = len(T)
    for r, q in itertools.combinations(range(N), 2):
        d = T[r] - T[q]
        if not d.any(): continue
        P = np.polynomial.Polynomial(d); dP = P.deriv()
        for z in P.roots():
            if abs(z.imag) > 1e-6 * abs(z) or z.real <= 0: continue
            m = z.real
            for _ in range(30):
                g = dP(m)
                if g == 0: break
                m2 = m - P(m) / g
                if m2 <= 0 or abs(m2 - m) < 1e-15 * m: break
                m = m2
            v = [np.polynomial.Polynomial(T[t])(m) for t in range(N)]
            top = max(v[r], v[q])
            if abs(v[r] - v[q]) <= 1e-8 * top and all(v[t] <= top * (1 + 1e-8) for t in range(N) if t not in (r, q)):
                if not any(abs(m - f) <= 1e-7 * m for f in found):
                    found.append(m)
    return sorted(found)

def zeros(coeffs, N=3):
    """Number of nonzero zeros of p(x) = [a_i x^i] on N rays (default the tripod); coeffs = [(sign, mag)]."""
    n = len(coeffs) - 1
    out = 0
    for s in range(N):
        T = [np.zeros(n + 1) for _ in range(N)]
        for i, (sg, al) in enumerate(coeffs):
            if al > 0: T[(sg + i * s) % N][i] += al
        out += len(ray_zeros(T))
    return out

RECORDS = {   # flat polynomials with 2n nonzero zeros; (sign, magnitude) of a_0, ..., a_n; signs 0 = +, 1 = -, 2 = |
    1: [(0, 1.0), (0, 1.0)],
    2: [(2, 0.003213), (2, 0.3722), (0, 5.693)],
    3: [(1, 0.0002839), (1, 0.3109), (1, 182.4), (1, 5.918e-05)],
    4: [(1, 0.394), (1, 1605.0), (1, 3349.0), (1, 817.5), (0, 1.369)],
    5: [(0, 0.000176), (2, 0.2092), (0, 10.02), (0, 3.719), (0, 0.1998), (2, 0.001025)],
    6: [(2, 6.521e-06), (1, 0.01978), (1, 2.325), (2, 8.656), (1, 0.3997), (0, 0.01205), (1, 1.423e-05)],
    7: [(0, 0.0001642), (1, 0.3907), (2, 122.6), (0, 462.5), (1, 580.8), (1, 98.32), (0, 0.4017), (2, 8.284e-06)],
}
RECORDS_N = {   # (N, n): flat polynomials on N rays with (N - 1) n nonzero zeros (Conjecture: zeros of flat polynomials)
    (4, 1): [(1, 0.0233), (1, 58.91)],
    (4, 2): [(2, 6.38e-05), (1, 1.489), (2, 1.713e-06)],
    (4, 3): [(3, 18.67), (1, 21170000.0), (1, 6965.0), (2, 7.307e-07)],
    (5, 2): [(0, 5.893), (0, 10.86), (2, 2.892)],
    (5, 3): [(0, 0.0008818), (1, 0.001765), (2, 0.0005416), (2, 2.104e-06)],
    (6, 2): [(5, 0.0009462), (5, 42210.0), (3, 0.0421)],
}
# one ray with more zeros than changes of ray (the remark after Prop. zeros in degree two)
RAY_EXAMPLE = list(zip([0, 0, 2, 2, 1, 0, 1, 2], [3.7247, 238.7987, 76.5197, 104.4999, 68.7005, 21.2865, 0.4517, 0.0003]))

def search(n, starts, steps, seed, N=3):
    """Random coefficients improved by small changes; returns the most zeros found and the polynomial."""
    rng = random.Random(seed); best, arg = 0, None
    for _ in range(starts):
        cs = [(rng.randrange(N), 10 ** rng.uniform(-3, 3)) for _ in range(n + 1)]; z = zeros(cs, N)
        for _ in range(steps):
            c2 = list(cs); i = rng.randrange(n + 1); sg, a = c2[i]
            if rng.random() < 0.15: sg = rng.randrange(N)
            else: a *= 10 ** rng.gauss(0, 0.35)
            c2[i] = (sg, a); z2 = zeros(c2, N)
            if z2 >= z: cs, z = c2, z2
        if z > best: best, arg = z, cs
    return best, arg

def zeros_exact(coeffs, N=3, dps=60):
    """The same count as zeros(), in 60-digit arithmetic with mpmath; for confirming examples."""
    import mpmath as mp
    mp.mp.dps = dps
    n = len(coeffs) - 1
    out = 0
    for s in range(N):
        T = [[mp.mpf(0)] * (n + 1) for _ in range(N)]
        for i, (sg, al) in enumerate(coeffs):
            if al > 0: T[(sg + i * s) % N][i] += mp.mpf(al)
        val = lambda t, m: sum(c * m ** i for i, c in enumerate(T[t]))
        found = []
        for r, q in itertools.combinations(range(N), 2):
            d = [a - b for a, b in zip(T[r], T[q])]
            while d and d[-1] == 0: d.pop()
            while d and d[0] == 0: d.pop(0)       # m = 0 is not a nonzero zero
            if len(d) < 2: continue
            for z in mp.polyroots(d[::-1], maxsteps=2000, extraprec=4 * dps):
                if abs(mp.im(z)) > mp.mpf(10) ** (-dps // 2) * abs(z) or mp.re(z) <= 0: continue
                m = mp.re(z); top = val(r, m)
                if all(val(t, m) <= top * (1 + mp.mpf(10) ** (-dps // 2)) for t in range(N) if t not in (r, q)):
                    if not any(abs(m - f) <= mp.mpf(10) ** (-dps // 3) * m for f in found):
                        found.append(m)
        out += len(found)
    return out

if __name__ == "__main__":
    ok, bad = check_sep()
    print("flat separation closed form agrees with scan:", ok, bad if bad else "")
    for n, cs in RECORDS.items():
        print(f"degree {n}: {zeros_exact(cs)} nonzero zeros (2n = {2 * n}), 60-digit count")
    print("ray example: total", zeros_exact(RAY_EXAMPLE), "zeros; 6 on the ray of + with 5 changes of ray")
    for (N, n), cs in RECORDS_N.items():
        print(f"N = {N}, degree {n}: {zeros_exact(cs, N)} nonzero zeros ((N - 1) n = {(N - 1) * n}), 60-digit count")
    if "--search" in sys.argv:        # slow: a fresh search for each degree
        for n in range(1, 8):
            print(f"degree {n}: search finds at most", search(n, 30, 600, 100 + n)[0])
        for N, n in RECORDS_N:
            print(f"N = {N}, degree {n}: search finds at most", search(n, 40, 400, N * 10 + n, N)[0])
