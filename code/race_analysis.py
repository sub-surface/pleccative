"""Explicit-formula diagnostics for the colour-sector race.
phi = angle of the generator = 1 mod 3 (= -primary), so lambda_m(p) = e^{i m phi} is a Hecke character.
G_m(X) = sum_{split p, Np<=X} cos(m phi) log Np / sqrt(X).
Explicit formula prediction for its log-mean:  -(-1)^m  (inert primes, all at phi = pi)  - 2 r_m  (central zeros)."""
import numpy as np, math, json, os
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
d = np.load(os.path.join(DATA, "results_race.npz"))
phi = (d["ang"].astype(np.float64) + math.pi) % (2 * math.pi)
N = d["nrm"].astype(np.float64)
o = np.argsort(N, kind="stable"); phi, N = phi[o], N[o]
L = np.log(N)
Xs = np.exp(np.linspace(math.log(1e4), math.log(1e8), 400))
idx = np.searchsorted(N, Xs, side="right")
out = {}
for m in range(1, 13):
    c = np.cumsum(np.cos(m * phi) * L)
    G = c[idx - 1] / np.sqrt(Xs)
    out[m] = (G.mean(), G[-1], G.min(), G.max())
    print(f"m={m:2d}  logmean {G.mean():+.3f}   G(1e8) {G[-1]:+.3f}   range [{G.min():+.2f},{G.max():+.2f}]   pred(no central zero) {-(-1)**m:+d}")
# sector S1 = theta in [120,240) = phi in [-60,60)
s1 = ((phi < math.pi / 3) | (phi >= 5 * math.pi / 3))
cnt = np.cumsum(s1) - np.arange(1, len(N) + 1) / 3
D = cnt[idx - 1] * np.log(Xs) / np.sqrt(Xs)
print("normalised S1 lead D(X)=(#S1 - #/3) logX/sqrtX: logmean %.3f, final %.3f, min %.2f max %.2f" % (D.mean(), D[-1], D.min(), D.max()))
print("fraction of log-scale X in [1e4,1e8] where S1 leads:", (D > 0).mean())
np.savez(os.path.join(DATA, "race_curves.npz"), Xs=Xs, D=D, **{f"G{m}": (np.cumsum(np.cos(m * phi) * L)[idx - 1] / np.sqrt(Xs)) for m in range(1, 13)})
