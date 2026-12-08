"""Galois groups of the magnitudes of x^N = x (+) +1 on N rays, by factoring modulo primes (Dedekind).

The root on the ray of + solves x^N - x - 1; the root on the other rays solves x^N + x - 1, or its
cofactor after removing x^2 - x + 1 when N = 5 mod 6.  For each polynomial f of degree n we find primes
p (not dividing the discriminant) where f mod p factors as
    [n]          an n-cycle in Gal(f), so f is irreducible and Gal(f) is transitive,
    [1, n-1]     an (n-1)-cycle, so Gal(f) is doubly transitive, hence primitive,
    [2, odd...]  with distinct odd parts: a power of it is a transposition.
A primitive group containing a transposition is S_n.  We also compare the share of primes p for which f
has a root mod p with the share of permutations in S_n with a fixed point (Chebotarev).
"""
from math import factorial
from sympy import symbols, Poly, discriminant, primerange, div
x = symbols('x')

def pattern(f, p):
    return sorted(Poly(g, x, modulus=p).degree() for g, e in Poly(f, x, modulus=p).factor_list()[1] for _ in range(e))

def with_fixed_point(n):
    der = sum((-1) ** k * factorial(n) // factorial(k) for k in range(n + 1))
    return 1 - der / factorial(n)

def certify(f, n, bound=20000):
    D = int(discriminant(f, x))
    found = {}
    for p in primerange(2, bound):
        if D % p == 0: continue
        pat = pattern(f, p)
        if len(pat) == 1 and 'n' not in found: found['n'] = p
        elif pat == [1, n - 1] and 'n-1' not in found: found['n-1'] = p
        elif pat.count(2) == 1 and all(d % 2 for d in pat if d != 2) and len(set(d for d in pat if d > 1)) == len([d for d in pat if d > 1]) and 'tr' not in found:
            found['tr'] = (p, pat)
        if len(found) == 3: break
    return D, found

def root_share(f, bound=30000):
    ps = [p for p in primerange(5, bound)]
    return sum(1 for p in ps if any(Poly(f, x, modulus=p).eval(a) % p == 0 for a in range(p))) / len(ps) if bound < 3000 else None

for N in range(4, 13):
    plus = x**N - x - 1
    minus = x**N + x - 1
    if N % 6 == 5: minus = div(minus, x**2 - x + 1, x)[0]
    for name, f in (('+', plus), ('other', minus)):
        n = Poly(f, x).degree()
        D, found = certify(f, n)
        ok = len(found) == 3
        print(f"N={N:2d} {name:5s} degree {n:2d}: S_{n} {'proved' if ok else 'NOT proved'}  n-cycle p={found.get('n')}, (n-1)-cycle p={found.get('n-1')}, transposition {found.get('tr')}")

print("\nShare of primes p < 20000 for which x^N = x + 1 has a root mod p, against Chebotarev:")
for N in (2, 3, 5, 9):
    f = x**N - x - 1
    D = int(discriminant(f, x))
    ps = [p for p in primerange(2, 20000) if D % p]
    share = sum(1 for p in ps if 1 in pattern(f, p)) / len(ps)
    print(f"  N={N}: {share:.4f}   predicted {with_fixed_point(N):.4f}")
print("  limit 1 - 1/e =", round(1 - 2.718281828459045 ** -1, 4))
for N in (4, 6, 8):
    r = [z for z in Poly(x**N - x - 1, x).nroots() if abs(z.as_real_imag()[1]) < 1e-12 and z < 0][0]
    k = [z for z in Poly(x**N + x - 1, x).nroots() if abs(z.as_real_imag()[1]) < 1e-12 and z > 0][0]
    print(f"  N={N}: other-ray root {k:.6f} = -(negative root of x^N - x - 1) = {-r:.6f}")
