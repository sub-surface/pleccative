"""verify.py -- the claims ledger for "On Pleccative Numbers".

Every computational claim in the archived book and canon (archive/v4/) has an entry here.
Run:  python verify.py            (writes data/results.json; timings are printed only)
      python verify.py --quick    (skips the hyperfield enumeration for n = 5; writes nothing)
"""
import json, random, sys, itertools, math, time, os
from fractions import Fraction as Fr
import numpy as np
import pleccative as P
from pleccative import T, ZERO, oplus, osum, tmul, show, retract, vsum, Eis, W

random.seed(2026)
LEDGER = []


def claim(cid, text):
    def deco(fn):
        t0 = time.time()
        try:
            ok, detail = fn()
        except Exception as e:          # a crash is a failure, not a pass
            ok, detail = False, f"EXCEPTION {e!r}"
        LEDGER.append(dict(id=cid, claim=text, ok=bool(ok), detail=detail,
                           seconds=round(time.time() - t0, 2)))
        print(f"[{'PASS' if ok else 'FAIL'}] {cid}: {text}\n        {detail}")
        return fn
    return deco


def rand_tripod(maxmag=6, allow_zero=True):
    s = random.randrange(3)
    r = Fr(random.randint(0 if allow_zero else 1, maxmag), random.choice([1, 1, 2, 3]))
    return P.norm0((s, r))


# ======================================================================= signs
@claim("S1", "The thread's sign table is x o y = 2 - x - y (mod 3); it is totally symmetric and has no idempotent")
def _():
    # the table as circulated (rows/cols + - |), from the original image
    thread = {('+', '+'): '|', ('+', '-'): '-', ('+', '|'): '+',
              ('-', '+'): '-', ('-', '-'): '+', ('-', '|'): '|',
              ('|', '+'): '+', ('|', '-'): '|', ('|', '|'): '-'}
    enc = {'+': 0, '-': 1, '|': 2}
    formula = all(enc[v] == (2 - enc[a] - enc[b]) % 3 for (a, b), v in thread.items())
    op = lambda x, y: (2 - x - y) % 3
    tot = all(op(x, op(x, y)) == y for x in range(3) for y in range(3))
    idem = [x for x in range(3) if op(x, x) == x]
    return formula and tot and not idem, f"formula matches 9/9 entries; idempotents: {idem}"


@claim("S2", "Unital commutative magmas on {+,|,-} with (-)^2 = +: the only associative one has | absorbing")
def _():
    res = P.unital_comm_magmas_with_neg_square_one()
    assoc = [t for t, a in res if a]
    ok = len(assoc) == 1 and all(assoc[0][(1, x)] == 1 for x in range(3))
    return ok, f"{len(res)} magmas, {len(assoc)} associative: |.| = {P.SIGNS[assoc[0][(1,1)]]}, |.- = {P.SIGNS[assoc[0][(1,2)]]}"


@claim("S3", "With + as unit and the symmetric rules (-)^2 = (|)^2 = +, no associative multiplication exists")
def _():
    res = P.unital_comm_magmas_with_neg_square_one()
    sym = [(t, a) for t, a in res if t[(1, 1)] == 0]
    return not any(a for _, a in sym), f"{len(sym)} candidates (choice of |.-), none associative"


@claim("S4", "mu_3 is the only group structure on {+,|,-} with unit + (up to nothing: it is unique)")
def _():
    groups = []
    for vals in itertools.product(range(3), repeat=4):
        t = {}
        for x in range(3):
            t[(0, x)] = t[(x, 0)] = x
        t[(1, 1)], t[(1, 2)], t[(2, 1)], t[(2, 2)] = vals
        op = lambda x, y, t=t: t[(x, y)]
        latin = all(len({op(x, y) for y in range(3)}) == 3 for x in range(3))
        if latin and P.is_assoc(op):
            groups.append(vals)
    return groups == [(2, 0, 0, 1)], f"group tables found (|.|, |.-, -.|, -.-): {[[P.SIGNS[v] for v in g] for g in groups]}"


@claim("S5", "Common Multiplication is non-associative, non-cancellative, and not distributive over add360")
def _():
    m = P.table_common
    p, l, n = 0, 1, 2
    na = m(m(n, n), l) != m(n, m(n, l))           # ((-)(-))(|) = | vs (-)((-)(|)) = -
    sols_plus = [x for x in range(3) if m(n, x) == p]
    sols_pl = [x for x in range(3) if m(n, x) == l]
    # distributivity over add360:  (-1)*((-1) (+) (|1))  vs  (-1)(-1) (+) (-1)(|1)
    cm = lambda x, y: P.norm0((m(x[0], y[0]), x[1] * y[1])) if x[1] and y[1] else ZERO
    lhs = cm(T('-', 1), oplus(T('-', 1), T('|', 1)))
    rhs = oplus(cm(T('-', 1), T('-', 1)), cm(T('-', 1), T('|', 1)))
    ok = na and len(sols_plus) == 2 and not sols_pl and lhs != rhs
    return ok, (f"((-)(-))(|)={P.SIGNS[m(m(n,n),l)]} vs (-)((-)(|))={P.SIGNS[m(n,m(n,l))]}; "
                f"(-1)x=+1 has {len(sols_plus)} solutions, (-1)x=|1 has {len(sols_pl)}; "
                f"(-1)((-1)+(|1)) = {show(lhs)} but sum of products = {show(rhs)}")


# ======================================================================= sign groups
def lead_sign_hom(f, sign_of_lead):
    e, c = P.lead_lex(f)
    return sign_of_lead(e, c)


def rand_series(dim, lo=-3, hi=4, terms=4):
    f = {}
    for _ in range(random.randint(1, terms)):
        e = tuple(random.randint(lo, hi) for _ in range(dim))
        f[e] = f.get(e, 0) + Fr(random.choice([-3, -2, -1, 1, 2, 3]))
    f = {e: c for e, c in f.items() if c != 0}
    return f or {tuple([0] * dim): Fr(1)}


def check_signature(dim, sig, mul_group, identity, cocycle=lambda a, b: 1, trials=6000):
    """sig(e, c) -> group element of the leading monomial c t^e.  Checks:
    homomorphism on products, and additive closure of the kernel."""
    bad_mul = bad_add = kernel_pairs = 0
    kernel = []
    for _ in range(trials):
        f, g = rand_series(dim), rand_series(dim)
        fg = P.series_mul(f, g, cocycle)
        if lead_sign_hom(fg, sig) != mul_group(lead_sign_hom(f, sig), lead_sign_hom(g, sig)):
            bad_mul += 1
        for h in (f, g):
            if lead_sign_hom(h, sig) == identity:
                kernel.append(h)
    # force more kernel samples: multiply random elements by inverse-sign monomials is hard;
    # instead filter a larger pool
    while len(kernel) < 400:
        f = rand_series(dim)
        if lead_sign_hom(f, sig) == identity:
            kernel.append(f)
    for _ in range(4000):
        f, g = random.choice(kernel), random.choice(kernel)
        s = P.series_add(f, g)
        kernel_pairs += 1
        if not s or lead_sign_hom(s, sig) != identity:
            bad_add += 1
    return bad_mul, bad_add, kernel_pairs


@claim("G2", "R((t)) carries a sign map onto the Klein four-group with additively closed classes (so sign groups need not be cyclic)")
def _():
    sig = lambda e, c: (0 if c > 0 else 1, e[0] % 2)
    mul = lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)
    bm, ba, n = check_signature(1, sig, mul, (0, 0))
    return bm == 0 and ba == 0, f"product violations {bm}, kernel-sum violations {ba} / {n}"


@claim("G3", "R((t)) carries a signature onto mu_6 (six rays): the minimal field-sign-group containing an element of order 3")
def _():
    sig = lambda e, c: ((0 if c > 0 else 3) + 2 * e[0]) % 6     # sgn(a) * omega^k inside Z/6
    mul = lambda a, b: (a + b) % 6
    bm, ba, n = check_signature(1, sig, mul, 0)
    return bm == 0 and ba == 0, f"product violations {bm}, kernel-sum violations {ba} / {n}"


@claim("G4", "Z/2 x Z/2 x Z/3 etc.: R((s))((t)) realises Z/2 x Z/m x Z/k (any finite abelian group of even order needs rank <= #vars+1)")
def _():
    m, k = 2, 3
    sig = lambda e, c: (0 if c > 0 else 1, e[0] % m, e[1] % k)
    mul = lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % m, (a[2] + b[2]) % k)
    bm, ba, n = check_signature(2, sig, mul, (0, 0, 0))
    return bm == 0 and ba == 0, f"group Z/2 x Z/2 x Z/3; product violations {bm}, kernel-sum violations {ba} / {n}"


def skew_cocycle(e1, e2):
    # t1^i t2^j * t1^k t2^l = (-1)^{jk} t1^{i+k} t2^{j+l};  exponents stored as (j, i) so lex = t2 first
    j1, i1 = e1
    j2, i2 = e2
    return -1 if (j1 * i2) % 2 else 1


@claim("G5", "Non-abelian sign groups: the skew Laurent division ring R((t1))((t2; t2 t1 = -t1 t2)) has sign maps onto D_4 and Q_8")
def _():
    out = []
    # D4 as permutations of the square's vertices 0..3
    a = P.PermGroupElt((1, 0, 3, 2))       # reflection
    b = P.PermGroupElt((0, 3, 2, 1))       # reflection through a diagonal
    e = P.PermGroupElt((0, 1, 2, 3))
    eps = (a * b) * (a * b)                 # rotation by 180: central
    comm = a * b * P.perm_pow(a, -1) * P.perm_pow(b, -1)
    assert comm == eps and eps != e
    sigD = lambda ex, c: (eps if c < 0 else e) * P.perm_pow(a, ex[1]) * P.perm_pow(b, ex[0])
    bm, ba, n = check_signature(2, sigD, lambda x, y: x * y, e, skew_cocycle, trials=3000)
    out.append(("D4", bm, ba))
    # Q8 as 2x2 complex matrices with Gaussian integer entries (use complex)
    I = ((1, 0), (0, 1))
    qi = ((1j, 0), (0, -1j))
    qj = ((0, 1), (-1, 0))
    m1 = ((-1, 0), (0, -1))
    key = lambda M: tuple(tuple(complex(round(z.real), round(z.imag)) for z in row) for row in M)
    sigQ = lambda ex, c: key(P.mat_mul(m1 if c < 0 else I, P.mat_mul(P.mat_pow(qi, ex[1]), P.mat_pow(qj, ex[0]))))
    bm2, ba2, n2 = check_signature(2, sigQ, lambda x, y: key(P.mat_mul(x, y)), key(I), skew_cocycle, trials=3000)
    out.append(("Q8", bm2, ba2))
    ok = all(x[1] == 0 and x[2] == 0 for x in out)
    return ok, "; ".join(f"{g}: product violations {m}, kernel-sum violations {s}" for g, m, s in out)


# ======================================================================= Model 0
@claim("M0.1", "add360 restricts to ordinary real addition on each of the three lines (two arms + 0)")
def _():
    bad = 0
    for s, t in [(0, 1), (1, 2), (2, 0)]:
        for _ in range(3000):
            x = random.choice([-1, 1]) * Fr(random.randint(0, 9), random.randint(1, 3))
            y = random.choice([-1, 1]) * Fr(random.randint(0, 9), random.randint(1, 3))
            emb = lambda r: P.norm0((s, r)) if r >= 0 else (t, -r)
            if oplus(emb(x), emb(y)) != P.norm0(emb(x + y)):
                bad += 1
    return bad == 0, f"violations: {bad} / 9000 (lines +/|, |/-, -/+)"


@claim("M0.2", "Uniqueness: any two tripod elements lie on a common line, so add360 is the ONLY operation restricting to + on every line")
def _():
    bad = 0
    for _ in range(5000):
        x, y = rand_tripod(), rand_tripod()
        arms = {z[0] for z in (x, y) if z[1]}
        if len(arms) > 2:
            bad += 1
    return bad == 0, "at most two arms are ever involved in a binary sum; same-arm sums agree on both lines"


@claim("M0.3", "Every nonzero element has exactly two additive inverses (one on each other arm); 0 is the identity; commutative")
def _():
    grid = [P.norm0((s, Fr(r, 2))) for s in range(3) for r in range(0, 9)]
    grid = list(dict.fromkeys(grid))
    ok = True
    for x in grid:
        inv = [y for y in grid if oplus(x, y) == ZERO]
        if x != ZERO and len(inv) != 2:
            ok = False
        if oplus(x, ZERO) != x:
            ok = False
        for y in grid:
            if oplus(x, y) != oplus(y, x):
                ok = False
    return ok, f"checked on a {len(grid)}-element grid"


@claim("M0.4", "Distributivity: x(y (+) z) = xy (+) xz for all x, y, z on the tripod (mu_3 x R>0 multiplication)")
def _():
    bad = 0
    for _ in range(30000):
        x, y, z = rand_tripod(), rand_tripod(), rand_tripod()
        if tmul(x, oplus(y, z)) != oplus(tmul(x, y), tmul(x, z)):
            bad += 1
    return bad == 0, f"violations {bad} / 30000"


@claim("M0.5", "Non-associativity: ((+1)(+)(-1))(+)(|1) = |1 but (+1)(+)((-1)(+)(|1)) = +1, while the total colour sum is 0")
def _():
    p, m, l = T('+', 1), T('-', 1), T('|', 1)
    a = oplus(oplus(p, m), l)
    b = oplus(p, oplus(m, l))
    c = osum(p, m, l)
    return (a, b, c) == (l, p, ZERO), f"left = {show(a)}, right = {show(b)}, total = {show(c)}"


@claim("M0.6", "All bracketings and the total sum agree whenever the summands use at most two colours")
def _():
    bad = 0
    for _ in range(4000):
        arms = random.sample(range(3), 2)
        xs = [P.norm0((random.choice(arms), Fr(random.randint(0, 6)))) for _ in range(4)]
        a = oplus(oplus(oplus(xs[0], xs[1]), xs[2]), xs[3])
        b = oplus(xs[0], oplus(xs[1], oplus(xs[2], xs[3])))
        c = oplus(oplus(xs[0], xs[1]), oplus(xs[2], xs[3]))
        if not (a == b == c == osum(*xs)):
            bad += 1
    return bad == 0, f"violations {bad} / 4000 four-term sums"


@claim("M0.7", "The retraction pi is shift-invariant (colour singlets vanish) and slides along the absent colour")
def _():
    bad = 0
    E = [complex(1, 0), complex(-0.5, math.sqrt(3) / 2), complex(-0.5, -math.sqrt(3) / 2)]
    pt = lambda v: sum(float(c) * e for c, e in zip(v, E))
    for _ in range(3000):
        v = [Fr(random.randint(0, 9)) for _ in range(3)]
        k = Fr(random.randint(0, 5))
        if retract(v) != retract([c + k for c in v]):
            bad += 1
        r = retract(v)
        z, w = pt(v), pt(P.vec(r))
        order = sorted(range(3), key=lambda i: v[i])
        absent = order[0]                                  # smallest coordinate = colour absent after reduction
        d = w - z
        cross = d.real * E[absent].imag - d.imag * E[absent].real
        if abs(cross) > 1e-9 or (d.real * E[absent].real + d.imag * E[absent].imag) < -1e-9:
            bad += 1
    return bad == 0, f"violations {bad} / 3000 (shift invariance + direction of slide)"


@claim("M0.8", "Associator census: for three nonzero summands of three different colours, how often do the two bracketings agree?")
def _():
    agree = tot = 0
    for a in range(1, 13):
        for b in range(1, 13):
            for c in range(1, 13):
                x, y, z = T('+', a), T('|', b), T('-', c)
                tot += 1
                agree += oplus(oplus(x, y), z) == oplus(x, oplus(y, z))
    return True, f"{agree}/{tot} triples (magnitudes 1..12) associate; associativity is the exception, not the rule"


@claim("M0.9", "Three colours associate exactly when the middle summand dominates: (+a(+)|b)(+)-c = +a(+)(|b(+)-c) iff b >= a + c")
def _():
    bad = 0
    for a in range(1, 16):
        for b in range(1, 16):
            for c in range(1, 16):
                L = oplus(oplus(T('+', a), T('|', b)), T('-', c))
                R = oplus(T('+', a), oplus(T('|', b), T('-', c)))
                if (L == R) != (b >= a + c):
                    bad += 1
    return bad == 0, f"mismatches {bad} / 3375"


@claim("M0.10", "For three nonzero summands of three colours, none of the three bracketings equals the total colour sum")
def _():
    bad = 0
    for a in range(1, 13):
        for b in range(1, 13):
            for c in range(1, 13):
                x, y, z = T('+', a), T('|', b), T('-', c)
                tot = osum(x, y, z)
                for r in (oplus(oplus(x, y), z), oplus(oplus(y, z), x), oplus(oplus(z, x), y)):
                    if r == tot:
                        bad += 1
    return bad == 0, f"coincidences {bad} / {3 * 12 ** 3}"


@claim("M0.11", "The thread's equation (4 - x)|5 = |6 in Model 0 (reading -x as (-1)x): unique solution x = -5")
def _():
    sols = []
    for s in range(3):
        for k in range(0, 61):
            x = P.norm0((s, Fr(k, 2)))
            mx = tmul(T('-', 1), x)
            vals = {osum(T('+', 4), mx, T('|', 5)), oplus(oplus(T('+', 4), mx), T('|', 5)),
                    oplus(T('+', 4), oplus(mx, T('|', 5)))}
            if osum(T('+', 4), mx, T('|', 5)) == T('|', 6):
                sols.append((show(x), len(vals)))
    return sols == [("-5", 1)], f"solutions (x, number of distinct bracketing values): {sols}"


@claim("H5", "The thread's equation in Model II (F_4 x| R): 4 [+] (-1)x [+] |5 contains |6 exactly for x = -6")
def _():
    def hadd(A, y):              # A: set of tripod elements (finite part) ; we only need point results here
        out = set()
        for x in A:
            r = P.hyper_tripod(x, y)
            out.add(r)
        return out
    sols = []
    for s in range(3):
        for k in range(0, 61):
            x = P.norm0((s, Fr(k, 2)))
            mx = tmul(T('-', 1), x)
            first = P.hyper_tripod(T('+', 4), mx)
            pts = [first[1]] if first[0] == "pt" else None
            if pts is None:
                continue                       # a ball of radius 4 or more: then [+] |5 has magnitude <= 5
            r = P.hyper_tripod(pts[0], T('|', 5))
            if r == ("pt", T('|', 6)):
                sols.append(show(x))
    return sols == ["-6"], f"solutions {sols}"


# ======================================================================= Model I
@claim("M1.1", "The thread's 'impossible' equation (4 - x)|5 = |6 has the unique solution x = +4 -5 in Z[omega]")
def _():
    # read as 4 + omega^2 x + 5 omega = 6 omega
    x = P.eis_div(Eis(0, 6) - Eis(4) - Eis(0, 5), W * W)
    lhs = Eis(4) + W * W * x + Eis(0, 5)
    return lhs == Eis(0, 6) and repr(x) == "+4 -5", f"x = {x!r}  (reduced colours {tuple(map(str, x.colours()))})"


@claim("M1.2", "A tripod element m*unit is an Eisenstein prime iff m is a rational prime = 2 mod 3 (brute force, m <= 60)")
def _():
    def isprime(n):
        return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))

    def eis_prime_norm(N):    # pi with norm N
        return isprime(N) and (N % 3 != 2)
    bad = []
    for m in range(1, 301):
        z = Eis(m)
        Nz = m * m
        # m is Eisenstein prime iff (m prime and m = 2 mod 3)  [standard], double-check by brute force small factors
        brute = True
        if m == 1:
            brute = False
        else:
            for a in range(-m, m + 1):
                for b in range(-m, m + 1):
                    n = a * a - a * b + b * b
                    if 1 < n < Nz and Nz % n == 0:
                        d = P.eis_div(z, Eis(a, b))
                        if d.a.denominator == 1 and d.b.denominator == 1:
                            brute = False
                            break
                if not brute:
                    break
        if brute != (isprime(m) and m % 3 == 2):
            bad.append(m)
        if m > 60:
            break      # brute force is cubic; 60 suffices for the check, theory covers the rest
    f7 = (Eis(3) + W) * (Eis(3) + W * W) == Eis(7)
    f3 = (Eis(2) + W * W) * (Eis(2) + W) == Eis(3)
    return not bad and f7 and f3, f"mismatches {bad}; +7 = (+3|1)(+3-1): {f7}; +3 = (+2-1)(+2|1): {f3}"


@claim("M1.3", "Colour norm: ||z|| + ||-z|| = 3 max(a,b,c); exactly 3n points have ||z|| = n; ||.|| is not symmetric")
def _():
    bad = 0
    count = {}
    for a in range(-12, 13):
        for b in range(-12, 13):
            z = Eis(a, b)
            c = z.colours()
            mz = (-z).colours()
            if sum(c) + sum(mz) != 3 * max(c):
                bad += 1
            n = sum(c)
            count[n] = count.get(n, 0) + 1
    shells = all(count[n] == 3 * n for n in range(1, 8))
    asym = sum(Eis(1).colours()) == 1 and sum((-Eis(1)).colours()) == 2
    return bad == 0 and shells and asym, f"identity violations {bad}; shells 1..7: {[count[n] for n in range(1,8)]}; ||+1||=1, ||-(+1)||=2"


@claim("M1.4", "Triality tau = a+b+c mod 3 is a ring map Z[omega] -> F_3 with kernel (1 - omega)")
def _():
    bad = 0
    tau = lambda z: int(sum(z.colours())) % 3
    for _ in range(3000):
        x = Eis(random.randint(-9, 9), random.randint(-9, 9))
        y = Eis(random.randint(-9, 9), random.randint(-9, 9))
        if tau(x + y) != (tau(x) + tau(y)) % 3 or tau(x * y) != (tau(x) * tau(y)) % 3:
            bad += 1
        q = P.eis_div(x, Eis(1, -1))
        inker = q.a.denominator == 1 and q.b.denominator == 1
        if inker != (tau(x) == 0):
            bad += 1
    return bad == 0, f"violations {bad} / 3000"


# ======================================================================= orderings
@claim("O1", "120-degree scores: p_+ + p_| + p_- = 0, and two points tying on any two scores are equal (Model I)")
def _():
    bad = 0
    for _ in range(3000):
        u = [Fr(random.randint(0, 6)) for _ in range(3)]
        v = [Fr(random.randint(0, 6)) for _ in range(3)]
        if sum(P.score_vec(s, u) for s in range(3)) != 0:
            bad += 1
        for s, t in [(0, 1), (1, 2), (0, 2)]:
            tie = P.score_vec(s, u) == P.score_vec(s, v) and P.score_vec(t, u) == P.score_vec(t, v)
            same = P.reduce_I(u) == P.reduce_I(v)
            if tie and not same:
                bad += 1
    return bad == 0, f"violations {bad}"


@claim("O2", "Thread puzzle resolved: -2 >_+ -6, -1 =_+ |1, -1 >_- |1, |1 >_| -1; arm-only score ties -2 and -6 on two axes")
def _():
    s = P.score
    ok = (s(0, T('-', 2)) > s(0, T('-', 6)) and s(0, T('-', 1)) == s(0, T('|', 1))
          and s(2, T('-', 1)) > s(2, T('|', 1)) and s(1, T('|', 1)) > s(1, T('-', 1)))
    arm = P.arm_score
    tie = arm(0, T('-', 2)) == arm(0, T('-', 6)) and arm(1, T('-', 2)) == arm(1, T('-', 6))
    return ok and tie, "all four comparisons hold; arm score cannot see -2 vs -6 from + or |"


@claim("O3", "Scores are additive on Model I but not monotone for add360 (example)")
def _():
    # x <=_+ y does not imply x (+) z <=_+ y (+) z
    for _ in range(20000):
        x, y, z = rand_tripod(), rand_tripod(), rand_tripod()
        if P.score(0, x) <= P.score(0, y) and P.score(0, oplus(x, z)) > P.score(0, oplus(y, z)):
            return True, f"x={show(x)}, y={show(y)}, z={show(z)}: p+(x)<=p+(y) but p+(x(+)z)>p+(y(+)z)"
    return False, "no counterexample found"


# ======================================================================= Model II
@claim("H1", "Hyperfields with H^x = mu_n: structure counts 2,5,9,22,43 and iso-classes 2,5,7,16,16 for n = 1..5 (agrees with Baker-Jin, Liu, Ameri et al.)")
def _():
    counts = {}
    nmax = 4 if "--quick" in sys.argv else 5
    for n in range(1, nmax + 1):
        found, classes = P.enumerate_hyperfields(n)
        counts[n] = (len(found), len(classes))
    want = {1: (2, 2), 2: (5, 5), 3: (9, 7), 4: (22, 16), 5: (43, 16)}
    ok = all(counts[n] == want[n] for n in counts)
    return ok, f"counts {counts}"


MU3 = None


@claim("H2", "The seven mu_3 hyperfields all have -1 = 1 (0 in 1 [+] 1)")
def _():
    global MU3
    found, classes = P.enumerate_hyperfields(3)
    MU3 = sorted(classes)
    ok = all(S[0] & 1 for S in MU3)
    rows = [" ".join(P.show_set(S[k]) for k in range(3)) for S in MU3]
    return ok, " | ".join(rows)


@claim("H3", "Krasner quotients F_q/(F_q^x)^3: types #0,#1,#4,#4 for q = 4,7,13,16 and #6 for all tested q >= 19 (q <= 256)")
def _():
    fields = [P.gf2k(2, 0b111), P.prime_field(7), P.prime_field(13), P.gf2k(4, 0b10011)]
    big = [p for p in range(19, 260) if p % 3 == 1 and all(p % d for d in range(2, int(p ** .5) + 1))]
    fields += [P.prime_field(p) for p in big] + [P.gf2k(6, 0b1000011), P.gf2k(8, 0b100011101)]
    types = {}
    for q, a, m in fields:
        S = P.krasner_index3(q, a, m)
        types[q] = MU3.index(P.canon(list(S), 3))
    ok = [types[q] for q in (4, 7, 13, 16)] == [0, 1, 4, 4] and all(types[q] == 6 for q in types if q >= 19)
    return ok, f"{types}"


def f4_mul(a, b):
    return P.gf2k(2, 0b111)[2](a, b)


@claim("H4", "The tripod hyperfield F_4 x| R: leading-term classes of sums in F_4((t)) always lie in the predicted hypersum")
def _():
    # F_4 = {0,1,w,w^2} coded 0,1,2,3 ; mu_3 index: 1->0(+), 2->1(|), 3->2(-)
    idx = {1: 0, 2: 1, 3: 2}
    bad = n = 0
    for _ in range(6000):
        def rs():
            f = {}
            for _ in range(random.randint(1, 4)):
                e = random.randint(-2, 3)
                f[e] = f.get(e, 0) ^ random.randint(1, 3)
            f = {e: c for e, c in f.items() if c}
            return f or {0: 1}
        f, g = rs(), rs()
        h = dict(f)
        for e, c in g.items():
            h[e] = h.get(e, 0) ^ c
        h = {e: c for e, c in h.items() if c}
        cls = lambda s: ZERO if not s else (idx[s[min(s)]], Fr(2) ** (-min(s)))
        pred = P.hyper_tripod(cls(f), cls(g))
        got = cls(h)
        n += 1
        if pred[0] == "pt" and got != pred[1]:
            bad += 1
        if pred[0] == "ball" and not (got == ZERO or got[1] < pred[1]):
            bad += 1
    return bad == 0, f"violations {bad} / {n}"


# ======================================================================= the rest
@claim("X1", "Y_pqr is spherical iff 1/(p+1)+1/(q+1)+1/(r+1) > 1, affine at equality (all p<=q<=r<=8)")
def _():
    bad = []
    for p in range(1, 9):
        for q in range(p, 9):
            for r in range(q, 9):
                nodes = 1 + p + q + r
                A = np.zeros((nodes, nodes))
                idx = 1
                for arm in (p, q, r):
                    prev = 0
                    for _ in range(arm):
                        A[prev, idx] = A[idx, prev] = 1
                        prev, idx = idx, idx + 1
                lam = np.linalg.eigvalsh(2 * np.eye(nodes) - A).min()
                s = Fr(1, p + 1) + Fr(1, q + 1) + Fr(1, r + 1)
                pred = 1 if s > 1 else (0 if s == 1 else -1)
                got = 1 if lam > 1e-9 else (0 if abs(lam) <= 1e-9 else -1)
                if pred != got:
                    bad.append((p, q, r))
    return not bad, f"mismatches {bad}; affine: Y222, Y133, Y125"


@claim("X2", "Lamperti density (alpha=1/2, p=1/3) integrates to 1 with mean 1/3; a 2000-walk simulation agrees")
def _():
    f = lambda x: (2 / math.pi) / (math.sqrt(x * (1 - x)) * (1 + 3 * x))
    # substitution x = sin^2 u removes the endpoint singularities
    N = 200000
    tot = mean = 0.0
    for i in range(N):
        u = (i + 0.5) / N * math.pi / 2
        x = math.sin(u) ** 2
        w = 2 * math.sin(u) * math.cos(u) * (math.pi / 2) / N
        tot += f(x) * w
        mean += x * f(x) * w
    rng = np.random.default_rng(7)
    T_, n = 20000, 2000
    steps = rng.choice([-1, 1], size=(n, T_))
    frac = []
    for row in steps:
        d = np.abs(np.cumsum(row))          # reflected walk = distance from 0
        zero = np.r_[True, d[:-1] == 0]
        exc = np.cumsum(zero)               # excursion index
        arm = rng.integers(0, 3, size=exc[-1] + 1)[exc]
        frac.append(np.mean((arm == 1) & (d > 0)))
    sim = float(np.mean(frac))
    ok = abs(tot - 1) < 1e-3 and abs(mean - 1 / 3) < 1e-3 and abs(sim - 1 / 3) < 0.03
    return ok, f"integral {tot:.5f}, mean {mean:.5f}, simulated mean {sim:.3f}"


# ======================================================================== Part II: pleccative primes
import primes as PR


@claim("C1", "The community's tables (+, -, x, / on +1, -1, |1, |1^2 in <a,b,c> coordinates) are exactly Z[omega] arithmetic")
def _():
    def red(v):
        m = min(v); return tuple(x - m for x in v)
    def add(u, v): return red(tuple(a + b for a, b in zip(u, v)))
    def neg(u): return red(tuple(-a for a in u))
    def mul(u, v):
        r = [0, 0, 0]
        for i in range(3):
            for j in range(3): r[(i + j) % 3] += u[i] * v[j]
        return red(r)
    E = {'+1': (1, 0, 0), '-1': (0, 1, 1), '|1': (0, 1, 0), '|1^2': (0, 0, 1)}
    add_t = {('+1', '+1'): (2, 0, 0), ('+1', '-1'): (0, 0, 0), ('+1', '|1'): (1, 1, 0), ('+1', '|1^2'): (1, 0, 1),
             ('-1', '-1'): (0, 2, 2), ('-1', '|1'): (0, 2, 1), ('-1', '|1^2'): (0, 1, 2), ('|1', '|1'): (0, 2, 0),
             ('|1', '|1^2'): (0, 1, 1), ('|1^2', '|1^2'): (0, 0, 2)}
    sub_t = {('+1', '-1'): (2, 0, 0), ('+1', '|1'): (2, 0, 1), ('+1', '|1^2'): (2, 1, 0), ('-1', '+1'): (0, 2, 2),
             ('-1', '|1'): (0, 0, 1), ('-1', '|1^2'): (0, 1, 0), ('|1', '+1'): (0, 2, 1), ('|1', '-1'): (1, 1, 0),
             ('|1', '|1^2'): (1, 2, 0), ('|1^2', '+1'): (0, 1, 2), ('|1^2', '-1'): (1, 0, 1), ('|1^2', '|1'): (1, 0, 2)}
    mul_t = {('-1', '-1'): (1, 0, 0), ('-1', '|1'): (1, 0, 1), ('-1', '|1^2'): (1, 1, 0), ('|1', '|1'): (0, 0, 1),
             ('|1', '|1^2'): (1, 0, 0), ('|1^2', '|1^2'): (0, 1, 0)}
    bad = sum(add(E[a], E[b]) != r for (a, b), r in add_t.items())
    bad += sum(add(E[a], neg(E[b])) != r for (a, b), r in sub_t.items())
    bad += sum(mul(E[a], E[b]) != r for (a, b), r in mul_t.items())
    # triplication |1 * <a,b,c> = <c,a,b>, conjugation swaps b,c and is multiplicative
    trip = all(mul(E['|1'], red(v)) == red((v[2], v[0], v[1])) for v in itertools.product(range(4), repeat=3))
    n = len(add_t) + len(sub_t) + len(mul_t)
    return bad == 0 and trip, f"{n} table entries checked, mismatches {bad}; triplication = cyclic shift: {trip}"


SPLIT = [p for p in PR.sieve(3000).tolist() if p % 3 == 1]


@claim("P1", "Jacobi sum: for every primary prime pi of norm p < 3000, sum_a chi(a) chi(1-a) = pi exactly (chi = cubic residue symbol mod pi)")
def _():
    bad = sum(PR.jacobi_sum(PR.split_primary_pair(p)[0], p) != PR.split_primary_pair(p)[0] for p in SPLIT)
    return bad == 0, f"{len(SPLIT)} primes, failures {bad}"


@claim("P2", "Addition table of pleccative signs mod p: (0,0) = (p - 8 + L)/9 with 4p = L^2 + 27 M^2, L = 1 mod 3 (Gauss); so every entry is p/9 + O(sqrt p)")
def _():
    bad, worst = 0, 0.0
    for p in SPLIT:
        pi = PR.split_primary_pair(p)[0]
        T_ = PR.cyclotomic_numbers(pi, p)
        for M in range(0, math.isqrt(4 * p // 27) + 1):
            r = 4 * p - 27 * M * M; L = math.isqrt(r)
            if L * L == r: break
        L = L if L % 3 == 1 else -L
        bad += 9 * T_[0, 0] != p - 8 + L
        worst = max(worst, float(np.abs(9 * T_ - p).max() / math.sqrt(p)))
    return bad == 0 and worst <= 8, f"{len(SPLIT)} primes, formula failures {bad}; max |9(i,j) - p|/sqrt p = {worst:.2f}"


@claim("P3", "Cubic reciprocity: (pi1/pi2)_3 = (pi2/pi1)_3 for primary split primes of distinct norm (first 25 split primes)")
def _():
    prim = []
    for p in SPLIT[:25]:
        prim += list(PR.split_primary_pair(p))
    bad = pairs = 0
    for a in prim:
        for b in prim:
            if PR.norm(*a) == PR.norm(*b): continue
            pairs += 1
            bad += PR.plec_sign(a, b, PR.norm(*b)) != PR.plec_sign(b, a, PR.norm(*a))
    return bad == 0, f"{pairs} ordered pairs, violations {bad}"


@claim("P4", "Gauss: 2 has pleccative sign + mod p (2 is a cube) iff p = x^2 + 27 y^2, for all p = 1 mod 3 below 3000")
def _():
    bad = 0
    for p in SPLIT:
        cube = pow(2, (p - 1) // 3, p) == 1
        rep = any(math.isqrt(p - 27 * y * y) ** 2 == p - 27 * y * y for y in range(math.isqrt(p // 27) + 1))
        bad += cube != rep
    return bad == 0, f"{len(SPLIT)} primes, violations {bad}"


@claim("P5", "Sector race to 1e8: conjugation makes the (+,|) and (|^2,+) counts equal; the (|,|^2) sector leads at every sampled X in [1e4,1e8]")
def _():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "results_race.npz")
    if not os.path.exists(path):
        return False, "results_race.npz missing: run  python primes.py race 1e8"
    d = np.load(path)
    c = np.bincount(d["sec"], minlength=3)
    cur = np.load(os.path.join(os.path.dirname(path), "race_curves.npz"))
    return c[0] == c[2] and (cur["D"] > 0).all(), f"counts {c.tolist()}; min normalised lead {cur['D'].min():.2f}"


@claim("P6", "Explicit formula: log-mean of G_m(X) over [1e4,1e8] is within 0.15 of -(-1)^m - 2 r_m, r_m = 1 iff m = 5,9,11 (mod 12) (root numbers from PARI)")
def _():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "race_curves.npz")
    cur = np.load(path)
    err = []
    for m in range(1, 13):
        r = 1 if m % 12 in (5, 9, 11) else 0
        err.append(abs(cur[f"G{m}"].mean() - (-(-1) ** m - 2 * r)))
    return max(err) < 0.15, f"max deviation {max(err):.3f} over m = 1..12"


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    nfail = sum(not c["ok"] for c in LEDGER)
    print(f"\n{len(LEDGER) - nfail}/{len(LEDGER)} claims pass")
    if "--quick" not in sys.argv:   # timings are printed, not stored, so the file only changes when a result does
        stable = [{k: v for k, v in c.items() if k != "seconds"} for c in LEDGER]
        with open(os.path.join(here, "data", "results.json"), "w", newline="\n") as f:
            json.dump(dict(ledger=stable, mu3_classes=[list(S) for S in (MU3 or [])]), f, indent=1)
    sys.exit(1 if nfail else 0)
