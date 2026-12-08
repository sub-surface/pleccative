"""Frobenius elements as symmetries of the tower of signs.
Checks: (1) p splits in Q(zeta_9) into 6/ord_9(p) factors (factor x^6+x^3+1 mod p);
(2) for p = 1 mod 3, the sign - (omega) is a cube mod p  <=>  p = 1 mod 9  <=>  Frob_p fixes eta;
(3) Dickson polynomials D_p(x) = x^p mod p (so x^2 - 2 lifts Frobenius at 2);
(4) the smallest primes naming each symmetry of the nine signs."""
from sympy import primerange, Poly, symbols, factor_list, GF
x = symbols('x')
def order(a, n):
    k, b = 1, a % n
    while b != 1: b = b * a % n; k += 1
    return k
ok1 = ok2 = 0
for p in primerange(2, 400):
    if p == 3: continue
    nf = len(Poly(x**6 + x**3 + 1, x, modulus=p).factor_list()[1])
    assert nf == 6 // order(p, 9), p; ok1 += 1
    if p % 3 == 1:
        r = next(a for a in range(2, p) if pow(a, 3, p) == 1)          # an image of omega mod p
        is_cube = pow(r, (p - 1) // 3, p) == 1
        assert is_cube == (p % 9 == 1), p; ok2 += 1
print("splitting matches Frobenius order for", ok1, "primes; omega-cube test for", ok2, "primes")
def dickson(n):   # D_n(z + 1/z) = z^n + z^-n
    a, b = Poly(2, x), Poly(x, x)
    for _ in range(n - 1): a, b = b, x * b - a
    return b
for p in primerange(2, 40):
    d = (dickson(p) - Poly(x**p, x)).all_coeffs()
    assert all(c % p == 0 for c in d), p
print("D_p(x) = x^p mod p for all p < 40;  D_2 =", dickson(2).as_expr())
names = {u: [p for p in primerange(2, 200) if p % 9 == u][:4] for u in (1, 2, 4, 5, 7, 8)}
print("symmetry u of nine signs  <-  primes p = u mod 9:", names)
