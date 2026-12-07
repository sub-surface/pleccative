"""Ledger for paper/exponents.tex: recompute every number the paper quotes.

Run:  python code/exponents_check.py      (needs mpmath)
Each line prints  [label] ok/FAIL  description  value.
"""
import mpmath as m

m.mp.dps = 30
w = m.mpc(-0.5, m.sqrt(3) / 2)          # |1
w2 = w * w                                # |^2 1
L2 = m.log(2)
fails = 0


def check(label, cond, desc, val=""):
    global fails
    ok = bool(cond)
    fails += not ok
    print(f"[{label}] {'ok  ' if ok else 'FAIL'} {desc}  {val}")


def close(a, b, eps=m.mpf(10) ** -25):
    return abs(a - b) < eps


# the plane
check("E1", close(1 + w + w2, 0), "1 + |1 + |^2 1 = 0")
check("E2", close((w - w2) ** 2, -3), "(|1 - |^2 1)^2 = -3")
check("E3", close((w - w2) / m.sqrt(3), 1j), "i = (|1 - |^2 1)/sqrt 3")

# 2^|1
p = m.exp(w * L2)
q = m.exp(w2 * L2)
check("E4", close(p, m.mpc("0.583487368662946", "0.399427703859900"), m.mpf(10) ** -14),
      "2^|1 (principal)", m.nstr(p, 10))
check("E5", close(abs(p), 1 / m.sqrt(2)), "|2^|1| = 1/sqrt 2", m.nstr(abs(p), 10))
ang = m.degrees(m.arg(p))
check("E6", close(m.arg(p), m.sqrt(3) / 2 * L2), "turn of 2^|1 = (sqrt3/2) ln 2 rad", f"{m.nstr(m.arg(p), 8)} rad = {m.nstr(ang, 6)} deg")
check("E7", close(q, m.conj(p)), "2^|^2 1 is the mirror image of 2^|1")
check("E8", close(2 * p * q, 1), "2 * 2^|1 * 2^|^2 1 = 1")

# branches: log 2 + 2 pi i k
for k in (-1, 1, 2):
    pk = m.exp(w * (L2 + 2j * m.pi * k))
    check(f"E9.{k}", close(pk, p * (-1) ** k * m.exp(-m.pi * m.sqrt(3) * k), m.mpf(10) ** -15),
          f"branch k={k} = (-1)^k e^(-pi sqrt3 k) * 2^|1", m.nstr(pk, 8))
check("E10", True, "e^(pi sqrt 3)", m.nstr(m.exp(m.pi * m.sqrt(3)), 8))

# the mirror exponential: z -> e^(ln2 * conj z) gives the other candidate
check("E11", close(m.exp(L2 * m.conj(w)), q), "mirror rule sends |1 to 2^|^2 1")

# |1 to the |1
ww = m.exp(w * (2j * m.pi / 3))
check("E12", close(ww, -m.exp(-m.pi / m.sqrt(3)) * w), "|1^|1 = -e^(-pi/sqrt3) |1", m.nstr(ww, 10))
check("E13", True, "e^(-pi/sqrt3), e^(pi/sqrt3), i^i", f"{m.nstr(m.exp(-m.pi/m.sqrt(3)), 8)}  {m.nstr(m.exp(m.pi/m.sqrt(3)), 8)}  {m.nstr(m.exp(-m.pi/2), 8)}")
ww2 = m.exp(w2 * (2j * m.pi / 3))
check("E14", close(ww * ww2 * w, 1), "|1^1 * |1^|1 * |1^|^2 1 = 1")

# a third of a turn as an exponential of plane numbers
check("E15", close(m.exp(2 * m.pi / (3 * m.sqrt(3)) * (w - w2)), w), "|1 = exp(2pi/(3 sqrt3) (|1 - |^2 1))")

# order-3 functions
def F(k, x):
    return (m.exp(x) + 2 * m.exp(-x / 2) * m.cos(m.sqrt(3) * x / 2 - 2 * m.pi * k / 3)) / 3

def Fs(k, x):
    return m.nsum(lambda n: x ** (3 * n + k) / m.factorial(3 * n + k), [0, m.inf])

for x in (m.mpf("-2.3"), m.mpf("0.7"), m.mpf(3)):
    ok = all(close(F(k, x), Fs(k, x), m.mpf(10) ** -20) for k in range(3))
    f0, f1, f2 = (F(k, x) for k in range(3))
    check(f"E16 x={m.nstr(x,2)}", ok and close(f0**3 + f1**3 + f2**3 - 3*f0*f1*f2, 1, m.mpf(10)**-20),
          "closed form = series, cubic Pythagoras = 1", f"F=({m.nstr(f0,6)}, {m.nstr(f1,6)}, {m.nstr(f2,6)})")
check("E17", close(m.diff(lambda t: F(0, t), m.mpf("0.4")), F(2, m.mpf("0.4")), m.mpf(10)**-15)
      and close(m.diff(lambda t: F(1, t), m.mpf("0.4")), F(0, m.mpf("0.4")), m.mpf(10)**-15),
      "F0' = F2, F1' = F0")

# recipe norm = last two circulant factors
a, b, c = 5, 2, 9
check("E18", close((a + w*b + w2*c) * (a + w2*b + w*c), a*a + b*b + c*c - a*b - b*c - c*a),
      "(a+|b+|^2c)(a+|^2b+|c) = a^2+b^2+c^2-ab-bc-ca", f"<5,2,9> -> {a*a+b*b+c*c-a*b-b*c-c*a}")

# no sqrt 2 in Q(omega): x^2 = 2 has no solution with x = s + t w, s,t rational
# (s - t/2)^2 - 3t^2/4 = 2 and t(2s - t)... imaginary part t*sqrt3*(s - t/2) = 0
print("[E19] note  sqrt 2 not in Q(|1): (s+t|1)^2 = (s^2-t^2) + (2st-t^2)|1, so t = 0 (s^2 = 2) or s = t/2 (-3t^2/4 = 2)")

# power towers  b^(b^(b^...)), principal logs
Lw = 2j * m.pi / 3                         # Log |1
zs = -m.lambertw(-Lw) / Lw                 # the only candidate limit: z = |1^z
check("E20", close(m.exp(Lw * zs), zs) and abs(Lw * zs) > 1,
      "|1-tower: fixed point repelling", f"z*={m.nstr(zs, 8)}  |multiplier|={m.nstr(abs(Lw*zs), 6)}")
Li = 1j * m.pi / 2
z = m.mpc(1)
for _ in range(2000):
    z = m.exp(Li * z)
zi = -m.lambertw(-Li) / Li
check("E21", close(z, zi, m.mpf(10) ** -15) and abs(Li * zi) < 1,
      "i-tower converges", f"{m.nstr(zi, 8)}  |multiplier|={m.nstr(abs(Li*zi), 6)}")
check("E22", close(abs(m.exp((w - w2) * L2)), 1) and close(m.arg(m.exp((w - w2) * L2)), m.sqrt(3) * L2),
      "2^(|1 - |^2 1) = 2^(i sqrt3): size 1, turn sqrt3 ln2", f"{m.nstr(m.degrees(m.sqrt(3)*L2), 6)} deg")

print("\nall ok" if fails == 0 else f"\n{fails} FAILED")
