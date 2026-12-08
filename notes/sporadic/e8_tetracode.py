"""E8 from the tetracode and triaxial signs, in the Eisenstein integers Z[w] (w = e^{2 pi i/3}).
An element a + b w is (a, b); its norm is a^2 - ab + b^2; reduction mod theta = sqrt(-3) is a + b mod 3."""
import itertools
from collections import Counter
F3 = range(3)
tetracode = {(a, b, (a + b) % 3, (a - b) % 3) for a in F3 for b in F3}
print("tetracode: 9 words, weights", Counter(sum(1 for c in w if c) for w in tetracode))
R = range(-2, 3)
elems = [(a, b) for a in R for b in R]
norm = lambda z: z[0]*z[0] - z[0]*z[1] + z[1]*z[1]
res = lambda z: (z[0] + z[1]) % 3
small = [z for z in elems if norm(z) <= 3]
mins = []
for v in itertools.product(small, repeat=4):
    if tuple(res(z) for z in v) in tetracode and sum(norm(z) for z in v) == 3:
        mins.append(v)
print("minimal vectors (norm 3):", len(mins))
units = {(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)}
signs = {(1, 0): '+', (0, 1): '-', (-1, -1): '|'}          # 1, w, w^2 = the three triaxial unit numbers
kinds = Counter()
for v in mins:
    nz = [z for z in v if z != (0, 0)]
    kinds['theta * unit in one coordinate' if len(nz) == 1 else 'three units (a codeword with signs)'] += 1
print(kinds)
one = {z for z in units if res(z) == 1}
print("units congruent to 1 mod theta:", sorted(signs.get(z, z) for z in one), "  (exactly the three triaxial signs)")
# inner products between minimal vectors (real part of sum x conj(y), scaled): check it's a root system of E8 type
def herm_re(x, y):  # Re(sum x_i conj(y_i)) for a+bw: Re((a+bw)(c+d w^2)) = ac + bd - (ad+bc)/2
    return sum(a*c + b*d - (a*d + b*c)/2 for (a, b), (c, d) in zip(x, y))
ips = Counter(round(2*herm_re(mins[0], y)/3, 6) for y in mins)   # scaled so norm = 2
print("inner products with one minimal vector (norm scaled to 2):", dict(sorted(ips.items())))
