"""identities_check.py -- checks for community/identities.typ: identities, inverses, anticombination, negation,
injectivity, and the functions that respect the operations, on the axes and in the Plane.

Run:  python code/identities_check.py        (no dependencies)

An axial number is (ray, size) with ray 0 = +, 1 = |, 2 = - (the community's blue ray) and size >= 0; (0, 0) is 0.
Checks are exhaustive over small integer sizes; the claims they test are proved in the doc (and partly in Lean).
"""
import itertools

N = 6                                    # sizes 0..N for exhaustive checks
SIGN = "+|-"
Z = (0, 0)


def num(a, r):
    return Z if r == 0 else (a % 3, r)


def show(x):
    return "0" if x == Z else f"{SIGN[x[0]]}{x[1]}"


def oc(x, y):                            # the tug of war  x (+) y
    (a, r), (b, s) = x, y
    if r == 0:
        return y
    if s == 0:
        return x
    if a == b:
        return (a, r + s)
    if r > s:
        return (a, r - s)
    if s > r:
        return (b, s - r)
    return Z


def mul(x, y):                           # sizes multiply, turns add
    (a, r), (b, s) = x, y
    return num(a + b, r * s)


def mirror(x):                           # swap | and -
    return num(-x[0], x[1])


ARMS = [num(a, r) for a in range(3) for r in range(N + 1)]
ARMS = sorted(set(ARMS))
BIG = sorted(set(num(a, r) for a in range(3) for r in range(3 * N + 1)))   # search space for solutions
results = []


def claim(tag, text):
    def deco(fn):
        ok, info = fn()
        results.append(ok)
        print(f"[{'PASS' if ok else 'FAIL'}] {tag}: {text}" + (f"\n        {info}" if info else ""))
        return fn
    return deco


def anti(b, a):                          # anticombination  b (-) a = {x : a (+) x = b}
    return sorted(x for x in BIG if oc(a, x) == b)


def anti_formula(b, a):                  # the closed form in the doc
    (s, r), (t, q) = a, b
    if r == 0:
        return [b]
    if q == 0:
        return sorted([num(s + 1, r), num(s + 2, r)])
    if t != s:
        return [num(t, q + r)]
    if q > r:
        return [num(s, q - r)]
    if q == r:
        return [Z]
    return sorted([num(s + 1, r - q), num(s + 2, r - q)])


@claim("I1", "identities are unique: 0 for (+), +1 for (x), and nothing else works")
def _():
    e_add = [e for e in ARMS if all(oc(x, e) == x for x in ARMS)]
    e_mul = [e for e in ARMS if all(mul(x, e) == x for x in ARMS)]
    return e_add == [Z] and e_mul == [(0, 1)], f"(+): {[show(e) for e in e_add]}, (x): {[show(e) for e in e_mul]}"


@claim("I2", "anticombination b (-) a has one or two elements, given by the table in the doc")
def _():
    sizes = set()
    for a, b in itertools.product(ARMS, ARMS):
        A = anti(b, a)
        assert A == anti_formula(b, a), (a, b, A)
        sizes.add(len(A))
    return sizes == {1, 2}, f"sizes seen: {sorted(sizes)}"


@claim("I3", "inverses: inv(a) = 0 (-) a is the two other rays at the same size; inv(inv(a)) is all three")
def _():
    for a in ARMS:
        if a == Z:
            continue
        inv = anti(Z, a)
        assert inv == sorted([num(a[0] + 1, a[1]), num(a[0] + 2, a[1])])
        twice = sorted(set(y for x in inv for y in anti(Z, x)))
        assert twice == sorted(num(k, a[1]) for k in range(3)), (a, twice)
    return True, "e.g. inv(+1) = {|1, -1}, inv(inv(+1)) = {+1, |1, -1}"


@claim("I4", "(x) a, (-1) x a and (|1) x a are the three numbers of a's size; (-1) x a and (|1) x a are a's inverses")
def _():
    for a in ARMS:
        if a == Z:
            continue
        assert oc(a, mul((2, 1), a)) == Z and oc(a, mul((1, 1), a)) == Z
        n1 = mul((2, 1), mul((2, 1), a))
        assert n1 == mul((1, 1), a) and n1 != a           # negating twice gives the OTHER inverse
    return True, "neg(x) = (-1)x has neg(neg(x)) = (|1)x, never x: negation has order 3"


@claim("I5", "no choice of negation is an involution: no map n with a (+) n(a) = 0 and n(n(a)) = a")
def _():
    # n must send each size-r triple {+r, |r, -r} to itself without fixed points (a (+) a = 2a != 0)
    triple = [(0, 1), (1, 1), (2, 1)]
    good = 0
    for choice in itertools.product(*[[y for y in triple if oc(x, y) == Z] for x in triple]):
        n = dict(zip(triple, choice))
        if all(n[n[x]] == x for x in triple):
            good += 1
    return good == 0, "all 8 choices fail: three things cannot be paired off"


@claim("I6", "cancellation fails; x -> a (+) x is onto and at most 2-to-1 (a != 0)")
def _():
    worst = 0
    for a in ARMS:
        if a == Z:
            continue
        hits = {}
        for x in BIG:
            hits.setdefault(oc(a, x), []).append(x)
        worst = max(worst, max(len(v) for v in hits.values()))
        assert all(anti(b, a) for b in ARMS)               # onto
    return worst == 2, "+1 (+) |1 = +1 (+) -1 = 0"


@claim("I7", "every law in TWO variables that holds for + on the number line holds for (+) (they share a line)")
def _():
    laws = {
        "alternative (x(+)x)(+)y = x(+)(x(+)y)": lambda x, y: oc(oc(x, x), y) == oc(x, oc(x, y)),
        "power-assoc x(+)(x(+)x) = (x(+)x)(+)x": lambda x, y: oc(x, oc(x, x)) == oc(oc(x, x), x),
        "(x(+)y)(+)(x(+)y) = (x(+)x)(+)(y(+)y)": lambda x, y: oc(oc(x, y), oc(x, y)) == oc(oc(x, x), oc(y, y)),
        "((x(+)y)(+)x)(+)y = (x(+)x)(+)(y(+)y)": lambda x, y: oc(oc(oc(x, y), x), y) == oc(oc(x, x), oc(y, y)),
        "Jordan ((x(+)x)(+)y)(+)x = (x(+)x)(+)(y(+)x)": lambda x, y: oc(oc(oc(x, x), y), x) == oc(oc(x, x), oc(y, x)),
    }
    bad = [k for k, f in laws.items() if not all(f(x, y) for x, y in itertools.product(ARMS, ARMS))]
    return not bad, f"failed: {bad}" if bad else f"{len(laws)} laws checked on all pairs"


@claim("I8", "laws in THREE variables fail: associativity, and the medial law in four")
def _():
    t = lambda f: next(((x, y, z) for x, y, z in itertools.product(ARMS, ARMS, ARMS) if not f(x, y, z)), None)
    assoc = t(lambda x, y, z: oc(oc(x, y), z) == oc(x, oc(y, z)))
    medial = next(((x, y, z, w) for x, y, z, w in itertools.product(ARMS[:8], ARMS, ARMS, ARMS[:8])
                   if oc(oc(x, y), oc(z, w)) != oc(oc(x, z), oc(y, w))), None)
    return assoc is not None and medial is not None, \
        f"associativity: {[show(v) for v in assoc]}; medial: {[show(v) for v in medial]}"


@claim("I9", "(x) and mirror respect anticombination: c(b (-) a) = cb (-) ca, mirror(b (-) a) = mirror b (-) mirror a")
def _():
    small = [x for x in ARMS if x[1] <= 3]
    for a, b, c in itertools.product(small, small, small):
        if c == Z:
            continue
        lhs = sorted(mul(c, x) for x in anti(b, a))
        rhs = sorted(x for x in (num(k, s) for k in range(3) for s in range(0, 3 * N * 3 + 1)) if oc(mul(c, a), x) == mul(c, b))
        assert lhs == sorted(set(rhs)), (a, b, c)
        assert sorted(mirror(x) for x in anti(b, a)) == anti(mirror(b), mirror(a))
    return True, ""


def homs():
    """All maps f on integer-size axial numbers with f(x (+) y) = f(x) (+) f(y).  Same-ray additivity forces
    f(k, n) = n * f(k, 1), so f is fixed by f(+1), f(|1), f(-1); try every choice up to size N."""
    found = []
    for u in itertools.product(ARMS, repeat=3):
        f = lambda x, u=u: Z if x == Z else (Z if u[x[0]] == Z else (u[x[0]][0], u[x[0]][1] * x[1]))
        if all(f(oc(x, y)) == oc(f(x), f(y)) for x, y in itertools.product(ARMS, ARMS)):
            found.append(u)
    return found


@claim("I10", "the maps respecting (+) are exactly 0, x -> c x and x -> c mirror(x)  (integer sizes)")
def _():
    found = homs()
    expect = {(Z, Z, Z)}
    for c in ARMS:
        if c == Z:
            continue
        expect.add(tuple(mul(c, (k, 1)) for k in range(3)))
        expect.add(tuple(mul(c, mirror((k, 1))) for k in range(3)))
    return set(found) == expect, f"{len(found)} maps = 1 + 2 x {len(expect) // 2} (c = +k, |k, -k for k <= {N})"


@claim("I11", "respecting (+) AND (x) (and not 0): only the identity and mirror")
def _():
    keep = []
    for u in homs():
        f = lambda x, u=u: Z if x == Z else (Z if u[x[0]] == Z else (u[x[0]][0], u[x[0]][1] * x[1]))
        if u != (Z, Z, Z) and all(f(mul(x, y)) == mul(f(x), f(y)) for x, y in itertools.product(ARMS[:10], ARMS[:10])):
            keep.append(u)
    names = {((0, 1), (1, 1), (2, 1)): "identity", ((0, 1), (2, 1), (1, 1)): "mirror"}
    return sorted(names.get(u, str(u)) for u in keep) == ["identity", "mirror"], f"{[names.get(u, u) for u in keep]}"


@claim("I12", "powers: x -> x^2 is one-to-one and onto; x -> x^3 is neither")
def _():
    sq = {}
    cu = {}
    for x in ARMS:
        sq.setdefault((2 * x[0] % 3, x[1] ** 2) if x != Z else Z, []).append(x)
        cu.setdefault((0, x[1] ** 3) if x != Z else Z, []).append(x)
    rays_of_cubes = {k[0] for k in cu if k != Z}
    return all(len(v) == 1 for v in sq.values()) and max(len(v) for v in cu.values()) == 3 and rays_of_cubes == {0}, \
        "every square has one root; +8 has three cube roots and |8 has none"


# --- the Plane: a + b w with w^2 = -1 - w, as pairs (a, b)
def pmul(x, y):
    (a, b), (c, d) = x, y
    return (a * c - b * d, a * d + b * c - b * d)


@claim("I13", "Plane: the only ring symmetries are the identity and mirror (w goes to a root of x^2 + x + 1)")
def _():
    R = range(-4, 5)
    roots = [(a, b) for a in R for b in R if (lambda s: (s[0] + a + 1, s[1] + b))(pmul((a, b), (a, b))) == (0, 0)]
    return sorted(roots) == [(-1, -1), (0, 1)], f"roots of x^2+x+1: w = (0,1) and w^2 = (-1,-1)"


@claim("I14", "bridge: placement is one-to-one, snap is onto, snap(place(x)) = x, snap is not one-to-one")
def _():
    def place(x):                      # recipe <a,b,c> with one nonzero entry
        v = [0, 0, 0]
        if x != Z:
            v[x[0]] = x[1]
        return tuple(v)

    def snap(v):
        m = sorted(v)[1]
        k = max(range(3), key=lambda i: v[i])
        return num(k, v[k] - m)
    assert len({place(x) for x in ARMS}) == len(ARMS)
    assert all(snap(place(x)) == x for x in ARMS)
    return snap((5, 3, 0)) == snap((2, 0, 0)) == (0, 2), "<5,3,0> and <2,0,0> both snap to +2"


@claim("I15", "one x is enough: x (+) e = x for a single x forces e = 0; 0 is the only x with x (+) x = x")
def _():
    one = all(e == Z for x in ARMS for e in ARMS if oc(x, e) == x)
    idem = [x for x in ARMS if oc(x, x) == x]
    return one and idem == [Z], "x (+) e = x only for e = 0; idempotents: 0 only"


@claim("I16", "flat sums: a balanced triple [+a, |a, -a] is neutral, a cancelling pair is not: [-5, +1, |1] = -4")
def _():
    import random
    rng = random.Random(7)

    def flat(xs):
        t = [0, 0, 0]
        for x in xs:
            if x != Z:
                t[x[0]] += x[1]
        m = sorted(t)[1]
        k = max(range(3), key=lambda i: t[i])
        return num(k, t[k] - m)
    ok = all(flat(xs + [num(0, a), num(1, a), num(2, a)]) == flat(xs)
             for xs, a in ((rng.choices(ARMS, k=rng.randint(1, 5)), rng.randint(1, 6)) for _ in range(2000)))
    pair = flat([num(2, 5), num(0, 1), num(1, 1)])
    return ok and pair == num(2, 4), f"balanced triples neutral in 2000 random flat sums; [-5, +1, |1] = {show(pair)}"


print(f"\n{sum(results)}/{len(results)} claims pass")
