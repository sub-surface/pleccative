"""Which of the ten field axioms hold for each pleccative system?  Brute force over small numbers.

add360: numbers on the tripod (arm i, size n >= 0), x (+) y = colour of the largest entry of the
summed recipe, size largest - middle.  Multiplication: sizes multiply, turns add.
Z[w] / Q(w): recipes <a,b,c> with <1,1,1> = 0, usual arithmetic.
"""
from fractions import Fraction as F
from itertools import product

GL = ["+", "|", "|²"]


# ---------------------------------------------------------------- add360 on the tripod
def t_norm(x):
    i, n = x
    return (0, F(0)) if n == 0 else (i % 3, F(n))


def t_add(x, y):
    v = [F(0)] * 3
    for i, n in (x, y):
        v[i] += n
    s = sorted(range(3), key=lambda k: -v[k])
    big, mid = v[s[0]], v[s[1]]
    return t_norm((s[0], big - mid))


def t_mul(x, y):
    return t_norm(((x[0] + y[0]) % 3, x[1] * y[1]))


def t_show(x):
    return "0" if x[1] == 0 else f"{GL[x[0]]}{x[1]}"


sizes = [F(0), F(1, 2), F(1), F(2), F(3)]
T = sorted({t_norm((i, n)) for i in range(3) for n in sizes})
ZERO, ONE = (0, F(0)), (0, F(1))


def check(name, cond, elems, k):
    bad = [c for c in product(elems, repeat=k) if not cond(*c)]
    return name, len(bad), len(elems) ** k, bad[:1]


def report(title, rows, show):
    print(f"\n== {title}")
    held = 0
    for name, nbad, tot, ex in rows:
        ok = nbad == 0
        held += ok
        exs = "" if ok else "   e.g. " + ", ".join(show(e) for e in ex[0])
        print(f"  {'HOLDS ' if ok else 'FAILS '} {name:34s} ({nbad}/{tot} counterexamples){exs}")
    print(f"  -> {held} of {len(rows)} hold")


rows = [
    check("+ associativity", lambda a, b, c: t_add(t_add(a, b), c) == t_add(a, t_add(b, c)), T, 3),
    check("+ commutativity", lambda a, b: t_add(a, b) == t_add(b, a), T, 2),
    check("distributivity a(b+c) = ab+ac", lambda a, b, c: t_mul(a, t_add(b, c)) == t_add(t_mul(a, b), t_mul(a, c)), T, 3),
    check("+ identity (0)", lambda a: t_add(a, ZERO) == a == t_add(ZERO, a), T, 1),
    check("+ inverses exist", lambda a: any(t_add(a, b) == ZERO for b in T), T, 1),
    check("× associativity", lambda a, b, c: t_mul(t_mul(a, b), c) == t_mul(a, t_mul(b, c)), T, 3),
    check("× commutativity", lambda a, b: t_mul(a, b) == t_mul(b, a), T, 2),
    check("distributivity (a+b)c = ac+bc", lambda a, b, c: t_mul(t_add(a, b), c) == t_add(t_mul(a, c), t_mul(b, c)), T, 3),
    check("× identity (+1)", lambda a: t_mul(a, ONE) == a == t_mul(ONE, a), T, 1),
    check("× inverses (a != 0)", lambda a: a == ZERO or t_mul(a, ((3 - a[0]) % 3, 1 / a[1])) == ONE, T, 1),
]
report("add360 + turn multiplication (sizes 0, 1/2, 1, 2, 3)", rows, t_show)
inv = {t_show(a): [t_show(b) for b in T if t_add(a, b) == ZERO] for a in [(0, F(1)), (1, F(2))]}
print("  additive inverses are not unique:", inv)
print("  extra: arms closed (|2 (+) |3 = |5)?", t_show(t_add((1, F(2)), (1, F(3)))))


# ---------------------------------------------------------------- Z[w] and Q(w)
def red(v):
    m = min(v)
    return tuple(x - m for x in v)


def r_add(x, y):
    return red(tuple(a + b for a, b in zip(x, y)))


def r_mul(x, y):
    a, b, c = x
    d, e, f = y
    return red((a * d + b * f + c * e, a * e + b * d + c * f, a * f + b * e + c * d))


def r_neg(x):
    a, b, c = x
    return red((b + c, a + c, a + b))


def r_norm(x):
    a, b, c = x
    return a * a + b * b + c * c - a * b - b * c - c * a


def r_inv(x):  # 1/x = conj(x)/N(x), as a rational recipe
    n = r_norm(x)
    a, b, c = x
    return red((F(a, n), F(c, n), F(b, n)))


Z0, Z1 = (0, 0, 0), (1, 0, 0)
R = sorted({red(v) for v in product(range(3), repeat=3)})
Q = sorted({red(v) for v in product([F(0), F(1, 2), F(1), F(3, 2)], repeat=3)})


def field_rows(E, int_only):
    return [
        check("+ associativity", lambda a, b, c: r_add(r_add(a, b), c) == r_add(a, r_add(b, c)), E, 3),
        check("+ commutativity", lambda a, b: r_add(a, b) == r_add(b, a), E, 2),
        check("distributivity a(b+c) = ab+ac", lambda a, b, c: r_mul(a, r_add(b, c)) == r_add(r_mul(a, b), r_mul(a, c)), E, 3),
        check("+ identity (0)", lambda a: r_add(a, Z0) == a, E, 1),
        check("+ inverses exist", lambda a: r_add(a, r_neg(a)) == Z0, E, 1),
        check("× associativity", lambda a, b, c: r_mul(r_mul(a, b), c) == r_mul(a, r_mul(b, c)), E, 3),
        check("× commutativity", lambda a, b: r_mul(a, b) == r_mul(b, a), E, 2),
        check("distributivity (a+b)c = ac+bc", lambda a, b, c: r_mul(r_add(a, b), c) == r_add(r_mul(a, c), r_mul(b, c)), E, 3),
        check("× identity (+1)", lambda a: r_mul(a, Z1) == a, E, 1),
        check("× inverses (a != 0)",
              (lambda a: a == Z0 or all(float(t).is_integer() for t in r_inv(a)) and r_mul(a, r_inv(a)) == Z1)
              if int_only else (lambda a: a == Z0 or r_mul(a, r_inv(a)) == Z1), E, 1),
    ]


show_r = lambda v: "<" + ",".join(str(t) for t in v) + ">"
report("pleccative integers Z[w] (recipes with entries 0..2)", field_rows(R, True), show_r)
report("pleccative fractions Q(w) (entries 0, 1/2, 1, 3/2)", field_rows(Q, False), show_r)
