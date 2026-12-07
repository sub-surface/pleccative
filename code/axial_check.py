"""axial_check.py -- brute-force checks of the claims on the axes reference sheet (archive/v4/cheatsheet-arms.tex) and community/pinned.md.

A number on the arms is (arm, size) with arm in {0: +, 1: |, 2: -} (the community's blue ray; drawn where the Plane's |^2 sits) and size >= 0 (size 0 is the number 0).
The community's Stipulations 2-3 (tug of war) define x (o) y.  snap(totals) is the Plane's answer.
"""
import itertools

ARMS = range(3)
R = 7


def norm(x):
    return (0, 0) if x[1] == 0 else x


def oc(x, y):                                   # Stipulations 2 and 3
    (a, r), (b, s) = norm(x), norm(y)
    if r == 0:
        return norm(y)
    if s == 0:
        return norm(x)
    if a == b:
        return (a, r + s)
    if r > s:
        return (a, r - s)
    if s > r:
        return (b, s - r)
    return (0, 0)


def snap(tot):                                  # subtract the middle total, keep what sticks out
    m = sorted(tot)[1]
    k = max(ARMS, key=lambda i: tot[i])
    return norm((k, tot[k] - m))


def totals(*xs):
    t = [0, 0, 0]
    for a, r in xs:
        t[a] += r
    return t


nums = [(a, r) for a in ARMS for r in range(0, R + 1)]
nums = sorted(set(norm(x) for x in nums))

# 1. commutative, 0 is neutral, two-number combination = snap of the Plane sum
for x, y in itertools.product(nums, nums):
    assert oc(x, y) == oc(y, x)
    assert oc(x, (0, 0)) == x
    assert oc(x, y) == snap(totals(x, y)), (x, y)
print("commutative, identity 0, x(o)y = snap(x+y): ok")

# 2. brackets matter only when three different arms are present
bad_two_arm = 0; three_arm_fail = 0
for x, y, z in itertools.product(nums, nums, nums):
    arms = {a for a, r in (x, y, z) if r}
    same = oc(oc(x, y), z) == oc(x, oc(y, z))
    if len(arms) <= 2 and not same:
        bad_two_arm += 1
    if len(arms) == 3 and not same:
        three_arm_fail += 1
assert bad_two_arm == 0 and three_arm_fail > 0
print(f"associative whenever at most two arms occur; fails in {three_arm_fail} three-arm triples: ok")

# 3. the 'fair' n-ary combination snap(totals) = subtract the smallest total, then tug (the handwritten rule)
for x, y, z in itertools.product(nums, nums, nums):
    t = totals(x, y, z)
    lo = min(t)
    u = [(i, t[i] - lo) for i in ARMS]
    pos = [v for v in u if v[1] > 0]
    tug = (0, 0)
    for v in pos:
        tug = oc(tug, v)
    assert snap(t) == tug
print("snap(totals) = subtract smallest, then tug: ok")

# 4. solving a (o) z = b: always 1 or 2 solutions (big enough search range)
big = sorted(set(norm((a, r)) for a in ARMS for r in range(0, 3 * R + 1)))
counts = {}
for a_, b_ in itertools.product(nums, nums):
    sols = [z for z in big if oc(a_, z) == b_]
    counts[len(sols)] = counts.get(len(sols), 0) + 1
assert set(counts) <= {1, 2}, counts
print("a (o) z = b has 1 or 2 solutions:", counts)
P, B, M = 0, 1, 2       # + , | , - (the community's blue ray)
assert [z for z in big if oc((B, 1), z) == (B, 2)] == [(B, 1)]                      # |2 - |1 = |1
assert sorted(z for z in big if oc((B, 2), z) == (B, 1)) == [(P, 1), (M, 1)]        # |1 - |2 = +1 or -1

# 5. the community's examples (their '-' is arm 2)
assert oc((B, 5), (P, 4)) == (B, 1) and oc((B, 5), (M, 4)) == (B, 1)
assert oc((B, 4), (P, 5)) == (P, 1) and oc((B, 4), (M, 5)) == (M, 1)
assert oc((B, 4), (P, 4)) == (0, 0) and oc((B, 4), (M, 4)) == (0, 0)
ex = [(B, 5), (P, 4), (M, 4)]
r1 = oc(oc(ex[0], ex[1]), ex[2]); r2 = oc(oc(ex[1], ex[2]), ex[0]); r3 = oc(oc(ex[0], ex[2]), ex[1])
assert (r1, r2, r3) == ((M, 3), (B, 5), (P, 3)) and snap(totals(*ex)) == (B, 1)
print("community examples: -3, |5, 3 by order; fair answer |1: ok")

# 6. multiplication: sizes multiply, turns add; distributes over (o)
def mul(x, y):
    (a, r), (b, s) = norm(x), norm(y)
    return norm(((a + b) % 3, r * s))
for z, x, y in itertools.product(nums, nums, nums):
    assert mul(z, oc(x, y)) == oc(mul(z, x), mul(z, y))
print("z(x (o) y) = zx (o) zy: ok")

# 7. bracket gap (Olivia Maxwell, Thm 3.4; sharpened): for three nonzero numbers on three different rays, every
#    bracketing lands at path distance EXACTLY the smallest size from the flat sum.  (Path distance: |r - s| on
#    one ray, r + s across 0.)  With two rays or fewer, every bracketing equals the flat sum.
def dist(x, y):
    (a, r), (b, s) = norm(x), norm(y)
    return abs(r - s) if (r == 0 or s == 0 or a == b) else r + s
for x, y, z in itertools.product(nums, nums, nums):
    flat = snap(totals(x, y, z))
    rays = {a for a, r in (x, y, z) if r}
    for g in (oc(oc(x, y), z), oc(x, oc(y, z)), oc(oc(x, z), y)):
        if len(rays) == 3 and len({x[0], y[0], z[0]}) == 3:
            assert dist(g, flat) == min(x[1], y[1], z[1]), (x, y, z, g, flat)
        elif len(rays) <= 2:
            assert g == flat, (x, y, z, g, flat)
print("bracket gap: three rays -> distance = smallest size; two rays -> no gap: ok")

# 8. the flat exponential E(z) = [1, z, z^2/2!, ...] (Olivia Maxwell, Thm 9.1) is snap of the Plane exponential:
#    its ray totals are the recipe of e^{iota z}, and snap only sees the Plane point.  E(|r) = 0 exactly when
#    e^{r w} points along an honest negative (a half-turn direction), i.e. r = 2 pi (2m+1) / (3 sqrt 3).
import cmath, math
w = cmath.exp(2j * math.pi / 3)
def flat_exp_bar(r, terms=120):
    t = [0.0, 0.0, 0.0]; term = 1.0
    for n in range(terms):
        t[n % 3] += term; term *= r / (n + 1)
    m = sorted(t)[1]; k = max(range(3), key=lambda i: t[i])
    return k, t[k] - m, t
for r in [0.1 * j for j in range(1, 80)]:
    k, size, t = flat_exp_bar(r)
    z = cmath.exp(r * w)
    assert abs(t[0] + t[1] * w + t[2] * w * w - z) < 1e-9          # ray totals = recipe of e^{r w}
    ang = math.degrees(cmath.phase(z)) % 360                        # snap: nearest arm, size = gap to the middle
    near = min(range(3), key=lambda i: min(abs(ang - 120 * i), 360 - abs(ang - 120 * i)))
    assert size < 1e-9 or k == near
for m in range(4):
    rm = 2 * math.pi * (2 * m + 1) / (3 * math.sqrt(3))
    assert flat_exp_bar(rm)[1] < 1e-9 and flat_exp_bar(rm + 0.05)[1] > 1e-4
print("flat exponential E(|r) = snap(e^{r|1}); zeros at 2pi(2m+1)/(3 sqrt 3): ok")
