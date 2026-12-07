"""Computations for 'On Pleccative Numbers'.
Elements of H = {0} u mu_n are coded: 0 -> zero, k+1 -> zeta^k (k = 0..n-1).
Subsets of H are bitmasks over n+1 bits.
"""
import itertools, json, sys, time
from fractions import Fraction
import numpy as np

# ---------------------------------------------------------------- hyperfields
def rot(mask, i, n):
    """multiply every element of the subset by zeta^i"""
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
    """canonical form under Aut(mu_n) = (Z/n)^x acting on exponents"""
    best = None
    for u in range(1, n + 1):
        if np.gcd(u, n) != 1 and n > 1:
            continue
        # relabel zeta^k -> zeta^{uk}
        def relab(mask):
            out = mask & 1
            for k in range(n):
                if mask >> (k + 1) & 1:
                    out |= 1 << (((u * k) % n) + 1)
            return out
        T = [None] * n
        for k in range(n):
            T[(u * k) % n] = relab(S[k])
        t = tuple(T)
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
        # quick prune: exactly one k with 0 in S_k
        if sum(S[k] & 1 for k in range(n)) != 1:
            continue
        add = build_table(S, n)
        if is_hyperfield(add, n):
            found.append(tuple(S))
    classes = {}
    for S in found:
        classes.setdefault(canon(S, n), []).append(S)
    return found, classes

def show(mask, n, names):
    return "{" + ",".join(names[a] for a in range(n + 1) if mask >> a & 1) + "}"

# ---------------------------------------------------------------- finite fields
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
    """quotient F_q / G with [F_q^x : G] = 3; return S_0 = [1]+[1], S_1 = [1]+[g]"""
    elems = list(range(1, q))
    # find generator
    for g in elems:
        x, order = g, 1
        while x != 1:
            x = mul(x, g); order += 1
        if order == q - 1:
            break
    log = {}
    x = 1
    for e in range(q - 1):
        log[x] = e
        x = mul(x, g)
    cls = lambda a: 0 if a == 0 else (log[a] % 3) + 1
    G = [a for a in elems if log[a] % 3 == 0]
    def hsum(a, b):
        A = [mul(a, h) for h in G]
        B = [mul(b, h) for h in G]
        m = 0
        for s in A:
            for t in B:
                m |= 1 << cls(add(s, t))
        return m
    return (hsum(1, 1), hsum(1, g), hsum(1, mul(g, g)))

# ---------------------------------------------------------------- main
if __name__ == "__main__":
    results = {}
    names3 = {0: "0", 1: "+", 2: "|", 3: "-"}   # zeta^0=+, zeta^1=|, zeta^2=-
    counts = {}
    for n in range(1, 6):
        t0 = time.time()
        found, classes = enumerate_hyperfields(n)
        counts[n] = (len(found), len(classes))
        print(f"n={n}: {len(found)} hyperfield structures, {len(classes)} up to iso  ({time.time()-t0:.1f}s)")
        if n == 3:
            hf3 = []
            for c in sorted(classes):
                desc = {f"1+z^{k}": show(c[k], 3, names3) for k in range(3)}
                hf3.append(desc)
                print("   ", desc)
            results["mu3_classes"] = hf3
            results["mu3_canon"] = [list(c) for c in sorted(classes)]
    results["counts"] = counts

    # Krasner quotients of index 3
    fields = []
    for p in [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199]:
        fields.append(prime_field(p))
    fields.insert(0, gf2k(2, 0b111))
    fields.insert(3, gf2k(4, 0b10011))
    fields.append(gf2k(6, 0b1000011))
    fields.append(gf2k(8, 0b100011101))
    canon3 = [tuple(c) for c in results["mu3_canon"]]
    kr = []
    for q, a, m in fields:
        S = krasner_index3(q, a, m)
        c = canon(list(S), 3)
        idx = canon3.index(c) if c in canon3 else -1
        kr.append((q, idx, [show(s, 3, names3) for s in S]))
        print(f"F_{q}/G: class #{idx}:", [show(s, 3, names3) for s in S])
    results["krasner"] = kr

    # signature on R((t)) onto mu_{2m}: check numerically with random Laurent polys
    rng = np.random.default_rng(1)
    def lead(c):  # c: dict exponent->Fraction
        k = min(e for e, v in c.items() if v != 0)
        return k, c[k]
    def sig(c, m):  # returns index in Z/2m: sign part * zeta_m^k  -> encode as (s, k mod m)
        k, a = lead(c)
        return (0 if a > 0 else 1, k % m)
    def rand_poly():
        c = {}
        for e in rng.integers(-4, 6, size=rng.integers(1, 5)):
            c[int(e)] = Fraction(int(rng.integers(-5, 6)))
        if all(v == 0 for v in c.values()):
            c[0] = Fraction(1)
        return c
    def padd(a, b):
        c = dict(a)
        for e, v in b.items():
            c[e] = c.get(e, 0) + v
        return {e: v for e, v in c.items() if v != 0}
    def pmul(a, b):
        c = {}
        for e, v in a.items():
            for f, w in b.items():
                c[e + f] = c.get(e + f, 0) + v * w
        return {e: v for e, v in c.items() if v != 0}
    m = 3; bad = 0; trials = 20000; kerchecks = 0
    for _ in range(trials):
        a, b = rand_poly(), rand_poly()
        if not a or not b:
            continue
        sa, sb, sab = sig(a, m), sig(b, m), sig(pmul(a, b), m)
        if sab != ((sa[0] + sb[0]) % 2, (sa[1] + sb[1]) % m):
            bad += 1
        if sa == (0, 0) and sb == (0, 0):
            kerchecks += 1
            s = padd(a, b)
            if not s or sig(s, m) != (0, 0):
                bad += 1
    print("R((t)) mu6 signature: violations", bad, "kernel-sum checks", kerchecks)
    results["signature_check"] = dict(trials=trials, violations=bad, kernel_checks=kerchecks)

    # Eisenstein: verify the thread's 'impossible' equation (4 - x) | 5 = | 6
    # model: +a -> a, |a -> a w, -a -> a w^2 ; x = 4 + 5 w^2
    def emul(u, v):  # u=(a,b) means a + b w, w^2 = -1 - w
        a, b = u; c, d = v
        return (a * c - b * d, a * d + b * c - b * d)
    def eadd(u, v): return (u[0] + v[0], u[1] + v[1])
    w = (0, 1); w2 = emul(w, w)
    x = eadd((4, 0), emul((5, 0), w2))
    lhs = eadd(eadd((4, 0), emul(x, w2)), emul((5, 0), w))
    rhs = emul((6, 0), w)
    print("Eisenstein check:", lhs, rhs, lhs == rhs)
    results["eisenstein_check"] = lhs == rhs

    # Coxeter Y_pqr: smallest eigenvalue of Cartan matrix 2I - A
    def ygraph(p, q, r):
        nodes = 1 + p + q + r
        A = np.zeros((nodes, nodes))
        idx = 1
        for arm in (p, q, r):
            prev = 0
            for _ in range(arm):
                A[prev, idx] = A[idx, prev] = 1
                prev = idx; idx += 1
        return A
    cox = {}
    for p in range(1, 9):
        for q in range(p, 9):
            for r in range(q, 9):
                A = ygraph(p, q, r)
                lam = np.linalg.eigvalsh(2 * np.eye(len(A)) - A).min()
                cox[f"{p}{q}{r}"] = float(lam)
    results["coxeter_min_eig"] = cox
    for k in ["124", "125", "222", "133", "444", "555"]:
        print("Y" + k, round(cox[k], 6))
    json.dump(results, open("/home/claude/pl/results.json", "w"), indent=1, default=str)
