"""pleccative.py -- reference implementation for "On Pleccative Numbers".

Every model in the paper is implemented here so that every claim can be checked
by `verify.py`.  Exact arithmetic (Fraction) throughout.

Conventions
-----------
Signs are indexed 0, 1, 2 for  +, |, -   (positive, pleccative, negative),
i.e. sign k <-> omega^k with omega = e^{2 pi i/3}.  So  | <-> omega,  - <-> omega^2.
A tripod element is a pair (k, r) with r > 0, or ZERO.
A colour vector is (a0, a1, a2) = amounts of +, |, -  (non-negative).
"""
from fractions import Fraction as Fr
import itertools

SIGNS = "+|-"
ZERO = (0, Fr(0))


def T(s, r):
    """tripod element from a sign character and a magnitude, e.g. T('-', 5)"""
    r = Fr(r)
    if r == 0:
        return ZERO
    return (SIGNS.index(s), r)


def show(x):
    return "0" if x[1] == 0 else f"{SIGNS[x[0]]}{x[1]}"


def norm0(x):
    return ZERO if x[1] == 0 else x


# ---------------------------------------------------------------- colour vectors
def vec(x):
    v = [Fr(0)] * 3
    if x[1]:
        v[x[0]] += x[1]
    return v


def vsum(*xs):
    v = [Fr(0)] * 3
    for x in xs:
        for i, c in enumerate(vec(x)):
            v[i] += c
    return v


def reduce_I(v):
    """Model I: subtract the smallest coordinate -> reduced form, min = 0."""
    m = min(v)
    return tuple(c - m for c in v)


def retract(v):
    """pi: colour vector (or plane point) -> tripod.  Subtract the MIDDLE coordinate.
    Geometrically: slide along the direction of the absent colour onto the tripod."""
    order = sorted(range(3), key=lambda i: v[i])
    L, M = v[order[2]], v[order[1]]
    return ZERO if L == M else (order[2], L - M)


# ---------------------------------------------------------------- Model 0: add360
def oplus(x, y):
    """binary add360 on the tripod"""
    return retract(vsum(x, y))


def osum(*xs):
    """the n-ary (total colour) sum: retract the Model-I sum"""
    return retract(vsum(*xs))


def anticombine(b, a):
    """b ⊖ a: every x with a ◎ x = b (one or two of them). See community/identities.typ §4."""
    (s, r), (t, q) = a, b
    if r == 0:
        return [norm0(b)]
    if q == 0:
        return [((s + 1) % 3, r), ((s + 2) % 3, r)]
    if t != s:
        return [(t, q + r)]
    if q > r:
        return [(s, q - r)]
    if q == r:
        return [ZERO]
    return [((s + 1) % 3, r - q), ((s + 2) % 3, r - q)]


def tmul(x, y):
    """tripod multiplication: signs in mu_3, magnitudes multiply"""
    if x[1] == 0 or y[1] == 0:
        return ZERO
    return ((x[0] + y[0]) % 3, x[1] * y[1])


def line_of(x, y):
    """the (unordered) pair of arms whose union contains x and y, if unique"""
    s = {z[0] for z in (x, y) if z[1]}
    return s


# ---------------------------------------------------------------- Model I: Z[omega]
class Eis:
    """a + b*omega, omega^2 = -1 - omega"""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(s, o): return Eis(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Eis(s.a - o.a, s.b - o.b)
    def __neg__(s): return Eis(-s.a, -s.b)

    def __mul__(s, o):
        a, b, c, d = s.a, s.b, o.a, o.b
        return Eis(a * c - b * d, a * d + b * c - b * d)

    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))

    def norm(s): return s.a * s.a - s.a * s.b + s.b * s.b

    def colours(s):
        """reduced colour vector (+, |, -): a + b w = a*1 + b*w + 0*w^2"""
        return reduce_I([s.a, s.b, Fr(0)])

    def __repr__(s):
        a, b, c = s.colours()
        parts = [f"{SIGNS[i]}{x}" for i, x in enumerate((a, b, c)) if x]
        return " ".join(parts) or "0"


W = Eis(0, 1)
UNIT = [Eis(1), W, W * W]          # +1, |1, -1


def eis_from_vec(v):
    return UNIT[0] * Eis(v[0]) + UNIT[1] * Eis(v[1]) + UNIT[2] * Eis(v[2])


def eis_from_tripod(x):
    return eis_from_vec(vec(x))


def eis_div(x, y):
    """exact division in Q(omega)"""
    n = y.norm()
    conj = Eis(y.a - y.b, -y.b)            # conj(a + b w) = a + b w^2 = (a-b) - b w
    p = x * conj
    return Eis(p.a / n, p.b / n)


# ---------------------------------------------------------------- sign tables
def table_thread(x, y):      # x o y = 2 - x - y mod 3 in the encoding + = 0, - = 1, | = 2
    enc = {0: 0, 2: 1, 1: 2}         # our index -> thread encoding
    dec = {v: k for k, v in enc.items()}
    return dec[(2 - enc[x] - enc[y]) % 3]


def table_mu3(x, y):
    return (x + y) % 3


def table_common(x, y):
    """'Common Multiplication': +1 unit, (-1)^2 = (|1)^2 = +1, (-1)(|1) = +1"""
    if x == 0:
        return y
    if y == 0:
        return x
    return 0


def is_assoc(op, S=range(3)):
    return all(op(op(x, y), z) == op(x, op(y, z)) for x in S for y in S for z in S)


def unital_comm_magmas_with_neg_square_one():
    """All commutative magmas on {+, |, -} with unit + and (-)^2 = +.
    Returns list of (table dict, associative?)."""
    out = []
    P, L, N = 0, 1, 2
    free = [(L, L), (L, N)]
    for vals in itertools.product(range(3), repeat=len(free)):
        t = {}
        for x in range(3):
            t[(P, x)] = t[(x, P)] = x
        t[(N, N)] = P
        for (x, y), v in zip(free, vals):
            t[(x, y)] = t[(y, x)] = v
        op = lambda x, y, t=t: t[(x, y)]
        out.append((t, is_assoc(op)))
    return out


# ---------------------------------------------------------------- orderings
# 120-degree projection score p_s(x) = <e_s, x>, other arms count -1/2
def score(s, x):
    v = vec(x)
    return v[s] - (sum(v) - v[s]) / 2


def score_vec(s, v):
    return v[s] - (sum(v) - v[s]) / 2


def arm_score(s, x):
    return x[1] if (x[1] and x[0] == s) else Fr(0)


# ---------------------------------------------------------------- hyperfields
def rot(mask, i, n):
    out = mask & 1
    for k in range(n):
        if mask >> (k + 1) & 1:
            out |= 1 << (((k + i) % n) + 1)
    return out


def build_table(S, n):
    N = n + 1
    add = [[0] * N for _ in range(N)]
    for x in range(N):
        for y in range(N):
            if x == 0:
                add[x][y] = 1 << y
            elif y == 0:
                add[x][y] = 1 << x
            else:
                i, j = x - 1, y - 1
                add[x][y] = rot(S[(j - i) % n], i, n)
    return add


def setadd(mask, z, add, N):
    out = 0
    for a in range(N):
        if mask >> a & 1:
            out |= add[a][z]
    return out


def is_hyperfield(add, n):
    N = n + 1
    for x in range(N):
        for y in range(N):
            if add[x][y] == 0 or add[x][y] != add[y][x]:
                return False
    neg = [None] * N
    for x in range(N):
        inv = [y for y in range(N) if add[x][y] & 1]
        if len(inv) != 1:
            return False
        neg[x] = inv[0]
    for x in range(N):
        for y in range(N):
            for z in range(N):
                if setadd(add[x][y], z, add, N) != setadd(add[y][z], x, add, N):
                    return False
    for x in range(N):
        for y in range(N):
            for z in range(N):
                if add[y][z] >> x & 1 and not (add[x][neg[y]] >> z & 1):
                    return False
    return True


def canon(S, n):
    from math import gcd
    best = None
    for u in range(1, n + 1):
        if n > 1 and gcd(u, n) != 1:
            continue

        def relab(mask):
            out = mask & 1
            for k in range(n):
                if mask >> (k + 1) & 1:
                    out |= 1 << (((u * k) % n) + 1)
            return out
        Tt = [None] * n
        for k in range(n):
            Tt[(u * k) % n] = relab(S[k])
        t = tuple(Tt)
        if best is None or t < best:
            best = t
    return best


def enumerate_hyperfields(n):
    N = n + 1
    reps = [k for k in range(n) if k <= (-k) % n]
    choices = []
    for k in reps:
        opts = []
        for m in range(1, 1 << N):
            if (-k) % n == k and rot(m, (-k) % n, n) != m:
                continue
            opts.append(m)
        choices.append(opts)
    found = []
    for combo in itertools.product(*choices):
        S = [None] * n
        for k, m in zip(reps, combo):
            S[k] = m
            S[(-k) % n] = rot(m, (-k) % n, n)
        if sum(S[k] & 1 for k in range(n)) != 1:
            continue
        if is_hyperfield(build_table(S, n), n):
            found.append(tuple(S))
    classes = {}
    for S in found:
        classes.setdefault(canon(S, n), []).append(S)
    return found, classes


def show_set(mask, n=3):
    names = {0: "0", 1: "+", 2: "|", 3: "-"}
    return "{" + ",".join(names[a] for a in range(n + 1) if mask >> a & 1) + "}"


def gf2k(k, poly):
    q = 2 ** k

    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return r
    return q, (lambda a, b: a ^ b), mul


def prime_field(p):
    return p, (lambda a, b: (a + b) % p), (lambda a, b: a * b % p)


def krasner_index3(q, add, mul):
    elems = list(range(1, q))
    for g in elems:
        x, order = g, 1
        while x != 1:
            x = mul(x, g)
            order += 1
        if order == q - 1:
            break
    log, x = {}, 1
    for e in range(q - 1):
        log[x] = e
        x = mul(x, g)
    cls = lambda a: 0 if a == 0 else (log[a] % 3) + 1
    G = [a for a in elems if log[a] % 3 == 0]

    def hsum(a, b):
        m = 0
        for s in (mul(a, h) for h in G):
            for t in (mul(b, h) for h in G):
                m |= 1 << cls(add(s, t))
        return m
    return (hsum(1, 1), hsum(1, g), hsum(1, mul(g, g)))


# ---------------------------------------------------------------- Model II: T_Y = F4 x| R
def hyper_tripod(x, y):
    """the tripod hyperfield F_4 x| R, magnitudes |x| = e^{-v}.
    Returns a description: ('pt', z) or ('ball', r) meaning {0} u {|y| < r}."""
    if x[1] == 0:
        return ("pt", y)
    if y[1] == 0:
        return ("pt", x)
    if x[1] > y[1]:
        return ("pt", x)
    if y[1] > x[1]:
        return ("pt", y)
    if x[0] == y[0]:
        return ("ball", x[1])
    return ("pt", (3 - x[0] - y[0], x[1]))   # the third sign


# ---------------------------------------------------------------- generalised Laurent series
def lead_lex(f):
    """f: dict exponent-tuple -> nonzero Fraction.  Leading = lexicographically least."""
    k = min(f)
    return k, f[k]


def series_add(f, g):
    h = dict(f)
    for e, c in g.items():
        h[e] = h.get(e, 0) + c
    return {e: c for e, c in h.items() if c != 0}


def series_mul(f, g, cocycle=lambda e1, e2: 1):
    h = {}
    for e1, c1 in f.items():
        for e2, c2 in g.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            h[e] = h.get(e, 0) + cocycle(e1, e2) * c1 * c2
    return {e: c for e, c in h.items() if c != 0}


# ---------------------------------------------------------------- small finite groups
class PermGroupElt(tuple):
    def __mul__(a, b):            # (a*b)(i) = a(b(i))
        return PermGroupElt(a[b[i]] for i in range(len(a)))


def perm_pow(g, k, order_hint=64):
    n = len(g)
    e = PermGroupElt(range(n))
    if k < 0:
        inv = [0] * n
        for i, gi in enumerate(g):
            inv[gi] = i
        g, k = PermGroupElt(inv), -k
    r = e
    for _ in range(k):
        r = r * g
    return r


def mat_mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def mat_pow(A, k):
    I = ((1, 0), (0, 1))
    if k < 0:
        # all our matrices have finite order 4 -> A^{-1} = A^3
        k = k % 4
    R = I
    for _ in range(k):
        R = mat_mul(R, A)
    return R
