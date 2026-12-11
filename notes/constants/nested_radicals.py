"""nested_radicals.py -- iterate x -> (c (+) x)^(1/k) on the hedgehog T (k prime to 3, so the k-th root is unique)
from random starts, and report the fixed points and cycles reached. Backs the section Nested radicals of constants.typ.

    python notes/constants/nested_radicals.py
"""
import random
def cm(x,y):
    (s,a),(t,b)=x,y
    if a==0: return y
    if b==0: return x
    if s==t: return (s,a+b)
    if a>b: return (s,a-b)
    if b>a: return (t,b-a)
    return (0,0.0)
def root(x,k):
    s,a=x
    inv=pow(k,-1,3)
    return ((s*inv)%3, a**(1/k))
def run(c,k,x,n=400):
    for _ in range(n): x=root(cm(c,x),k)
    return x
for k in (2,4,5,7):
  for c in [(0,1.0),(1,1.0),(2,1.0),(0,0.3),(1,0.3),(1,3.0)]:
    ends=set()
    for _ in range(300):
        x=(random.randrange(3),random.expovariate(0.3))
        y=run(c,k,x)
        ends.add((y[0],round(y[1],6)))
    print(k,c,sorted(ends))
print('--- cycles')
def orbit(c,k,x):
    x=run(c,k,x,2000)
    seen=[x]
    for _ in range(30):
        x=root(cm(c,x),k)
        if abs(x[1]-seen[0][1])<1e-9 and x[0]==seen[0][0]: return seen
        seen.append(x)
    return None
for k in (2,4,5,7,8):
  for c in [(0,1.0),(1,1.0),(0,0.3),(1,0.3),(1,3.0),(0,3.0)]:
    cyc=set()
    for _ in range(300):
        o=orbit(c,k,(random.randrange(3),random.expovariate(0.3)))
        if o: cyc.add(tuple(sorted((s,round(m,5)) for s,m in o)))
        else: cyc.add('none')
    print(k,c,[(len(o) if o!='none' else o, o) for o in cyc])
