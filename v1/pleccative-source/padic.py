# Krasner quotients Q_p / G, G = ker(psi), psi(p^v u) = a*v + b*chi(u) mod 3,
# chi = cube class of residue (p = 1 mod 3). Leading-digit computation, N=3 digits.
import itertools, compute
def run(p, a, b, N=3):
    M = p**N
    g = next(x for x in range(2, p) if all(pow(x, (p-1)//q, p) != 1 for q in set(f for f in range(2,p) if (p-1)%f==0 and all(f%d for d in range(2,f)))))
    log = {pow(g, e, p): e for e in range(p-1)}
    chi = lambda u: log[u % p] % 3
    psi = lambda v, u: (a*v + b*chi(u)) % 3
    units = [u for u in range(1, p*p) if u % p][:: (3 if p>7 else 1)]
    S = []
    for k in range(3):
        cls = set()
        for v1 in range(6):
            for v2 in range(6):
                for u1 in units:
                    if psi(v1, u1) != 0: continue
                    for u2 in units:
                        if psi(v2, u2) != k: continue
                        m0=min(v1,v2); s = (p**(v1-m0)*u1 + p**(v2-m0)*u2) % M
                        if s == 0: continue
                        v = m0
                        while s % p == 0: s//=p; v+=1
                        cls.add(psi(v, s) + 1)
        if k == 0: cls.add(0)   # -1 is a cube of a unit, so 0 in [1]+[1]
        S.append(sum(1<<c for c in cls))
    return S
canon3 = [tuple(c) for c in __import__('json').load(open('results.json'))['mu3_canon']]
for p in (7, 13, 19):
    for a, b in [(0,1),(1,0),(1,1),(1,2)]:
        S = run(p, a, b)
        assert compute.is_hyperfield(compute.build_table(S, 3), 3), (p,a,b)
        print(p, (a,b), "class #", canon3.index(compute.canon(S, 3)))
