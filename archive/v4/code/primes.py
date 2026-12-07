"""primes.py -- pleccative primes: Eisenstein primes, the pleccative sign of a residue
(cubic residue symbol), Jacobi sums, and the colour-sector prime race.

Conventions (paper v3): an Eisenstein integer is a + b*w, w = e^{2 pi i/3}.
Colour coordinates <x, y, z> = x + y w + z w^2 (the community's notation), defined mod <1,1,1>.
Arms: + (1), | (w), |^2 (w^2).  Negation is ordinary negation.
A prime pi is *primary* if pi = 2 mod 3, i.e. a = 2, b = 0 (mod 3).  [Ireland-Rosen 9.3]
Sectors (by the argument of pi, w at +120 deg):
   S0 = (+,|)   0..120     S1 = (|,|^2) 120..240     S2 = (|^2,+) 240..360
python primes.py race 1e8    -> data/results_race.npz (+ prints a summary)
python primes.py checks      -> Jacobi sums, reciprocity, Gauss's cube criterion
"""
import math, sys, time, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def sieve(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i::2 * i] = False
    return np.nonzero(s)[0]


def sqrt_mod(a, p):
    """Tonelli-Shanks"""
    a %= p
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def x2_plus_3y2(p):
    """Cornacchia: p = x^2 + 3 y^2 for p = 1 mod 3"""
    r = sqrt_mod(-3, p)
    if r < p // 2:
        r = p - r
    a, b = p, r
    lim = math.isqrt(p)
    while b > lim:
        a, b = b, a % b
    x = b
    y2 = (p - x * x) // 3
    y = math.isqrt(y2)
    assert x * x + 3 * y * y == p, p
    return x, y


def associates(a, b):
    """the six associates of a + b w"""
    out = []
    z = (a, b)
    for _ in range(3):
        out.append(z)
        out.append((-z[0], -z[1]))
        a_, b_ = z
        z = (-b_, a_ - b_)          # multiply by w: (a + b w) w = -b + (a - b) w
    return out


def primary(a, b):
    for x, y in associates(a, b):
        if x % 3 == 2 and y % 3 == 0:
            return x, y
    raise ValueError


def split_primary_pair(p):
    """the two primary primes of norm p (p = 1 mod 3), as (a, b) with pi = a + b w"""
    x, y = x2_plus_3y2(p)
    # x + y sqrt(-3) = x + y (1 + 2w) = (x + y) + 2y w
    pi = primary(x + y, 2 * y)
    a, b = pi
    conj = primary(a - b, -b)        # conj(a + b w) = a + b w^2 = (a - b) - b w
    return pi, conj


def angle(a, b):
    return math.atan2(b * math.sqrt(3) / 2, a - b / 2) % (2 * math.pi)


def norm(a, b):
    return a * a - a * b + b * b


# ---------------------------------------------------------------- pleccative sign of a residue
def omega_mod(pi, p):
    """w modulo pi, as an element of F_p (pi = a + b w, b != 0 mod p)"""
    a, b = pi
    return (-a * pow(b, -1, p)) % p


def plec_sign(alpha, pi, p):
    """cubic residue symbol (alpha/pi)_3 in {0: +, 1: |, 2: |^2} for alpha in Z[w] coprime to pi"""
    r = omega_mod(pi, p)
    al = (alpha[0] + alpha[1] * r) % p
    v = pow(al, (p - 1) // 3, p)
    for k, u in enumerate((1, r, r * r % p)):
        if v == u:
            return k
    raise ValueError("not coprime")


def jacobi_sum(pi, p):
    """J(chi, chi) = sum_a chi(a) chi(1 - a), chi = (./pi)_3, returned as (x, y) = x + y w"""
    cnt = [0, 0, 0]
    for a in range(2, p):
        k = (plec_sign((a, 0), pi, p) + plec_sign(((1 - a) % p, 0), pi, p)) % 3
        cnt[k] += 1
    # cnt0 + cnt1 w + cnt2 w^2 = (cnt0 - cnt2) + (cnt1 - cnt2) w
    return cnt[0] - cnt[2], cnt[1] - cnt[2]


def cyclotomic_numbers(pi, p):
    """(i,j) = #{a: sign(a) = i, sign(a+1) = j}, the addition table of pleccative signs mod p"""
    T = np.zeros((3, 3), int)
    for a in range(1, p - 1):
        T[plec_sign((a, 0), pi, p), plec_sign((a + 1, 0), pi, p)] += 1
    return T


# ---------------------------------------------------------------- the race
def race(X):
    t0 = time.time()
    P = sieve(int(X))
    split = P[P % 3 == 1]
    inert = P[P % 3 == 2]
    n = len(split)
    ang = np.empty(2 * n, np.float64)
    nrm = np.empty(2 * n, np.int64)
    for k, p in enumerate(split.tolist()):
        for j, (a, b) in enumerate(split_primary_pair(p)):
            ang[2 * k + j] = angle(a, b)
            nrm[2 * k + j] = p
        if k % 200000 == 0:
            print(f"  {k}/{n}  p={p}  {time.time() - t0:.0f}s", flush=True)
    sec = (ang // (2 * math.pi / 3)).astype(np.int8)
    np.savez_compressed(os.path.join(HERE, "data", "results_race.npz"), ang=ang.astype(np.float32), nrm=nrm, sec=sec,
                        inert=inert)
    c = np.bincount(sec, minlength=3)
    print(f"X={X:.0e}: primary split primes {2 * n}, sectors (+|),(| |2),(|2 +) = {c.tolist()}, "
          f"mean {2 * n / 3:.1f}; inert primes <= sqrt(X): {np.sum(inert <= math.isqrt(int(X)))}; {time.time() - t0:.0f}s")


def checks():
    P = sieve(400)
    split = [p for p in P.tolist() if p % 3 == 1]
    bad_j = bad_rec = bad_gauss = 0
    for p in split:
        pi, pib = split_primary_pair(p)
        J = jacobi_sum(pi, p)
        if J not in (pi, pib) or norm(*J) != p:
            bad_j += 1
        # Gauss: 2 is a cube mod p  <=>  p = x^2 + 27 y^2
        cube2 = pow(2, (p - 1) // 3, p) == 1
        rep27 = any(math.isqrt(p - 27 * y * y) ** 2 == p - 27 * y * y for y in range(0, math.isqrt(p // 27) + 1))
        bad_gauss += cube2 != rep27
    # cubic reciprocity for primary primes of distinct norms
    prim = []
    for p in split[:25]:
        prim += list(split_primary_pair(p))
    for p in [q for q in P.tolist() if q % 3 == 2][1:10]:
        prim.append((p, 0) if p % 3 == 2 else (-p, 0))
    pairs = 0
    for (a1, b1) in prim:
        for (a2, b2) in prim:
            n1, n2 = norm(a1, b1), norm(a2, b2)
            if n1 == n2 or b1 % (n1 if b1 else 1) == 0 and b1 == 0 or b2 == 0:
                continue          # restrict to split primes for the F_p model of Z[w]/pi
            pairs += 1
            s12 = plec_sign((a1, b1), (a2, b2), n2)
            s21 = plec_sign((a2, b2), (a1, b1), n1)
            bad_rec += s12 != s21
    print(f"Jacobi sum is a primary prime of norm p: {len(split) - bad_j}/{len(split)}")
    print(f"cubic reciprocity (pi1/pi2) = (pi2/pi1) on {pairs} pairs of primary split primes: violations {bad_rec}")
    print(f"Gauss: 2 cube mod p <=> p = x^2+27y^2 for p<400, p=1 mod 3: violations {bad_gauss}")
    p = 103
    pi, _ = split_primary_pair(p)
    print("addition table of pleccative signs mod 103:\n", cyclotomic_numbers(pi, p), " J =", jacobi_sum(pi, p))
    return bad_j == 0 and bad_rec == 0 and bad_gauss == 0


if __name__ == "__main__":
    if sys.argv[1] == "race":
        race(float(sys.argv[2]))
    else:
        checks()
