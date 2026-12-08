"""Leppy's rule for three or more terms: the largest ray total minus the sum of the other two.
Compare with the flat sum and the bracketings (triaxial.typ, remark after Thm 'Bracket gap').
    python notes/leppy/top_against_rest.py
"""
import random, itertools
def cm(a, b):                      # numbers as (sign, magnitude) or None for 0
    if a is None: return b
    if b is None: return a
    (s, m), (t, n) = a, b
    if s == t: return (s, m + n)
    if m > n: return (s, m - n)
    if n > m: return (t, n - m)
    return None
def totals(xs):
    T = [0.0, 0.0, 0.0]
    for x in xs:
        if x: T[x[0]] += x[1]
    return T
def flat(xs):
    T = totals(xs); o = sorted(range(3), key=lambda i: -T[i])
    return None if T[o[0]] == T[o[1]] else (o[0], T[o[0]] - T[o[1]])
def leppy(xs):
    T = totals(xs); o = sorted(range(3), key=lambda i: -T[i])
    d = T[o[0]] - T[o[1]] - T[o[2]]
    if d < 0: return "undefined"
    return None if d == 0 else (o[0], d)
def close(a, b): return (a is None and b is None) or (a and b and a[0] == b[0] and abs(a[1] - b[1]) < 1e-9)
random.seed(1); ok = {"top-first bracketings": True, "midpoint": True, "binary": True}; undef = 0; n = 200000
for _ in range(n):
    m = sorted([random.random() for _ in range(3)], reverse=True)
    s = random.sample(range(3), 3)
    a, b, c = (s[0], m[0]), (s[1], m[1]), (s[2], m[2])
    L = leppy([a, b, c])
    if L == "undefined": undef += 1; continue
    if not (close(L, cm(cm(a, b), c)) and close(L, cm(cm(a, c), b))): ok["top-first bracketings"] = False
    mid = (s[0], ((m[0] - m[1] - m[2]) + (m[0] - m[1] + m[2])) / 2)   # midpoint of Leppy and the small-pair-first bracketing
    if not close(flat([a, b, c]), mid if mid[1] > 0 else None): ok["midpoint"] = False
    if not close(cm(a, cm(b, c)), (s[0], m[0] - m[1] + m[2])): ok["midpoint"] = False
    x, y = (random.randrange(3), random.random()), (random.randrange(3), random.random())
    if not close(leppy([x, y]), cm(x, y)): ok["binary"] = False
print(ok, " undefined share:", undef / n, "(exact value 1/2: the largest of three uniforms exceeds the sum of the others with probability 3 * 1/6)")
# grouping: combining parts first and then the results differs from Leppy's rule on the union
print("leppy(+2,-1,|1) =", leppy([(0,2),(1,1),(2,1)]), "  leppy(+3,-2,|1) =", leppy([(0,3),(1,2),(2,1)]))
print("leppy(+1,-1,|1) =", leppy([(0,1),(1,1),(2,1)]), "  leppy(+3,-2,|2) =", leppy([(0,3),(1,2),(2,2)]))
print("depends only on top total and the sum of the others:", leppy([(0,3),(1,2),(2,1)]) == leppy([(0,3),(1,1.5),(2,1.5)]))
