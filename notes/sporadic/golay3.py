"""The extended ternary Golay code G12, read as words of 12 triaxial signs (0 = +, 1 = -, 2 = |)."""
import itertools
from collections import Counter
A = [[0,1,1,1,1,1],[1,0,1,2,2,1],[1,1,0,1,2,2],[1,2,1,0,1,2],[1,2,2,1,0,1],[1,1,2,2,1,0]]
G = [[int(i == j) for j in range(6)] + A[i] for i in range(6)]
code = {tuple(sum(c*g[k] for c, g in zip(cs, G)) % 3 for k in range(12)) for cs in itertools.product(range(3), repeat=6)}
w = lambda v: sum(1 for x in v if x)
print("words:", len(code), " min distance:", min(w(v) for v in code if any(v)))
print("self-dual:", all(sum(a*b for a, b in zip(u, v)) % 3 == 0 for u in code for v in code))
print("weight distribution:", dict(sorted(Counter(w(v) for v in code).items())))
comp = Counter(tuple(sorted((v.count(0), v.count(1), v.count(2)), reverse=True)) for v in code)
print("ray totals (largest first) of the 12 unit numbers in a codeword:", dict(sorted(comp.items(), reverse=True)))
# flat sum of the 12 unit numbers (sg_i, 1): zero iff the two largest ray totals tie
z = sum(1 for v in code if sorted((v.count(0), v.count(1), v.count(2)))[1:] in ([4,4],[6,6],[3,6][::-1]) or
        sorted((v.count(0), v.count(1), v.count(2)))[2] == sorted((v.count(0), v.count(1), v.count(2)))[1])
print("codewords whose flat sum is 0:", z, "of", len(code))
print("all-+ word, all-- word, all-| word in code:", (0,)*12 in code, (1,)*12 in code, (2,)*12 in code)
# the code is closed under the mirror (negate every sign) and under 'rotation' (fuse every sign with -1: add 1 everywhere)?
print("closed under mirror:", all(tuple((-x) % 3 for x in v) in code for v in code))
print("closed under fusing every coordinate with -1 (add 1):", all(tuple((x+1) % 3 for x in v) in code for v in code))
