"""Exact certificates that the zero-counting conjecture for flat polynomials is false.

The conjecture (Conjecture 13.1 of paper/triaxial.typ) says that a flat polynomial of degree n on N rays has at most
(N - 1) n nonzero zeros. Everything here is exact rational arithmetic: at each sample point the ray with the strictly
largest total is recorded, and between two consecutive samples with different top rays there is a zero, by the
intermediate value theorem. So each count printed is a proved lower bound.

Paper: paper/pleccative-algebra.typ, section "Zeros of flat polynomials". The cubic on three rays is also proved to have
exactly eight zeros in Lean (lean/Beyond.lean, eight_zeros and not_zeroConjecture).

Run:  python notes/flat/zero_counterexamples.py        (a few seconds; exit status 1 if any count is not as claimed)
"""
import math
import sys
from fractions import Fraction as Q


def top_rays(N, signs, mags, ray, samples):
    """The sequence of strictly largest rays of the flat polynomial sum (signs[j], mags[j]) x^j along x = (ray, m)."""
    seq = []
    for m in samples:
        totals, power = [Q(0)] * N, Q(1)
        for j, a in enumerate(mags):
            totals[(signs[j] + j * ray) % N] += a * power
            power *= m
        best = max(totals)
        winners = [k for k in range(N) if totals[k] == best]
        if len(winners) == 1 and best > 0 and (not seq or seq[-1] != winners[0]):
            seq.append(winners[0])
    return seq


def zeros(N, signs, mags, samples):
    """A proved lower bound for the number of nonzero zeros."""
    return sum(len(top_rays(N, signs, mags, ray, samples)) - 1 for ray in range(N))


def grid(lo=-5.0, hi=5.0, steps=1200):
    return [Q(0)] + [Q(math.exp(lo + (hi - lo) * i / steps)).limit_denominator(10 ** 6) for i in range(steps + 1)] + [Q(10 ** 6)]


def least_prime_factor(N):
    return next(p for p in range(2, N + 1) if N % p == 0)


# Three rays, all coefficients on the ray of +.
TRIPOD = {
    2: ([2, 5, 2], 4),
    3: ([10, 19, 19, 10], 8),
    4: ([22, 58, 100, 80, 44], 10),
    5: ([56, 163, 297, 300, 182, 59], 14),
    6: ([2140, 5466, 9789, 10000, 7731, 3411, 1056], 18),
    7: ([43, 262, 961, 2089, 3000, 2868, 1620, 566], 20),
}


def family(N):
    """The counterexample on N rays used in the proof: (signs, magnitudes, sample points, number of zeros)."""
    if N % 2 == 0:
        extra = 1 if N % 3 else (2 if N == 6 else 3)
        return [0, 1, N - 1, 0], [Q(10), Q(19), Q(19), Q(10)], grid(steps=300), 3 * (N - 1) + extra
    p = least_prime_factor(N)
    touch = [(j / (p - j)) ** (1 / p) for j in range(1, p)]          # where x^j is tangent to 1 + x^p
    mags = [Q(1)] + [Q(round((1 + m ** p) / m ** j * 10001 * 1000), 10 ** 7) for j, m in enumerate(touch, 1)] + [Q(1)]
    pts = grid(-4, 4, 160) + [Q(m).limit_denominator(10 ** 6) for m in touch]
    pts += [Q(math.sqrt(a * b)).limit_denominator(10 ** 6) for a, b in zip(touch, touch[1:])]
    return [0] * (p + 1), mags, sorted(set(pts)), (N - 1) * p + (p - 1) * (p - 2)


def separated(n):
    """Coefficients for which every term leads in turn: (N - 1) n zeros on N rays, for every N."""
    return [Q(1, 100 ** (j * (j - 1) // 2)) for j in range(n + 1)], [Q(10) * Q(100) ** (j - 2) for j in range(n + 3)]


def glued(k):
    """k copies of the sextic at scales 1, 10^6, 10^12, ...: degree 6k with 18k zeros on three rays."""
    a, base = TRIPOD[6][0], [Q(round(1000 * 1.01 ** i), 1000) for i in range(-150, 151)]
    mags, scale, pts = {}, Q(1), []
    for i in range(k):
        d = Q(1, 10 ** (6 * i))
        for j, x in enumerate(a):
            mags[6 * i + j] = scale * x * d ** j
        scale *= d ** 6 * Q(a[6], a[0])
        pts += [m / d for m in base]
    return [mags[j] for j in range(6 * k + 1)], pts


def main():
    ok = True
    print("three rays:  degree, coefficients, zeros, conjectured maximum")
    for n, (a, want) in TRIPOD.items():
        got = zeros(3, [0] * (n + 1), [Q(x) for x in a], grid())
        ok &= got == want
        print(f"  {n}  {a}  {got}  {2 * n}{'   exceeds it' if got > 2 * n else ''}{'' if got == want else '   NOT AS CLAIMED'}")
    print("N rays:  N, degree, zeros, conjectured maximum")
    for N in [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 21, 25, 35]:
        signs, mags, pts, want = family(N)
        n, got = len(mags) - 1, zeros(N, signs, mags, pts)
        ok &= got == want and got > (N - 1) * n
        print(f"  {N:2d}  {n}  {got}  {(N - 1) * n}{'' if got == want else '   NOT AS CLAIMED'}")
    low = all(zeros(N, [0] * (n + 1), *separated(n)) >= (N - 1) * n for N in range(2, 10) for n in range(1, 8))
    print("(N - 1) n zeros are reached for N = 2..9 and n = 1..7:", low)
    ok &= low
    for k in (2, 3):
        mags, pts = glued(k)
        got = zeros(3, [0] * len(mags), mags, pts)
        ok &= got == 18 * k
        print(f"glued sextics: degree {6 * k}, zeros {got}, claimed {18 * k}")
    print("all as claimed" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
