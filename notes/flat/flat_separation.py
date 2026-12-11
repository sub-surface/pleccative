"""Flat separation and zeros of flat polynomials on the tripod.

1. Flat separation: given ray totals t = (t0, t1, t2) of some terms and a target a, find all x with
   flatsum(terms, x) = a.  Compares a brute-force scan with the closed form of triaxial.typ.
2. Zeros of flat polynomials p(x) = [a0, a1 x, ..., an x^n]: random search for the largest number
   of zeros, against the Descartes bound 2n - 1 per ray.
    python notes/flat/flat_separation.py
"""
import random, itertools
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

def zeros(coeffs):
    """Nonzero zeros of p(x) = [a_i x^i] on the tripod; coeffs = [(sign, mag)] for i = 0..n."""
    n = len(coeffs) - 1
    out = 0
    for s in range(3):
        T = [np.zeros(n + 1) for _ in range(3)]
        for i, (sg, al) in enumerate(coeffs):
            if al > 0: T[(sg + i * s) % 3][i] += al
        cand = set()
        for r, q in itertools.combinations(range(3), 2):
            d = T[r] - T[q]
            if not d.any(): continue
            for z in np.roots(d[::-1]):
                if abs(z.imag) < 1e-9 and z.real > 1e-9: cand.add(round(z.real, 7))
        for m in cand:
            v = [np.polyval(T[r][::-1], m) for r in range(3)]
            if F(v) is None: out += 1
    return out

if __name__ == "__main__":
    ok, bad = check_sep()
    print("flat separation closed form agrees with scan:", ok, bad if bad else "")
    rng = random.Random(7)
    for n in (1, 2, 3, 4):
        best = 0; arg = None
        for _ in range(20000):
            cs = [(rng.randrange(3), rng.choice([0.0, rng.uniform(0.1, 5)]) if i not in (0, n) else rng.uniform(0.1, 5)) for i in range(n + 1)]
            z = zeros(cs)
            if z > best: best, arg = z, cs
        print(f"degree {n}: most nonzero zeros found {best}; Descartes bound 3(2n-1) = {3 * (2 * n - 1)};",
              "example", [(s, round(a, 2)) for s, a in arg])
    # random starts with magnitudes over six orders, improved by local moves
    rng = random.Random(3)
    def rand_cs(n):
        return [(rng.randrange(3), 10 ** rng.uniform(-3, 3) if (i in (0, n) or rng.random() < 0.8) else 0.0) for i in range(n + 1)]
    def mutate(cs):
        cs = list(cs); i = rng.randrange(len(cs)); s, a = cs[i]
        if rng.random() < 0.3: s = rng.randrange(3)
        else: a = (a if a > 0 else 1.0) * 10 ** rng.gauss(0, 0.5)
        cs[i] = (s, a); return cs
    for n in (1, 2, 3):
        best, arg = 0, None
        for _ in range(300):
            cs = rand_cs(n); z = zeros(cs)
            for _ in range(150):
                c2 = mutate(cs); z2 = zeros(c2)
                if z2 >= z: cs, z = c2, z2
            if z > best: best, arg = z, cs
        print(f"degree {n}, local search: most nonzero zeros {best}", [(s, round(a, 3)) for s, a in arg])
