"""Export precomputed data for the site (pleccative.subsurfaces.net) into site/public/data/.

race.json: checkpoints X, cumulative counts of primes dominated by red / green / blue,
the normalised lead D(X) and the harmonics G_1..G_12.
Sector convention (see primes.py, race_analysis.py): sec is the sector of the primary prime's
angle theta; the generator = 1 mod 3 is its negative, so sec 1 -> red, sec 2 -> green, sec 0 -> blue.
"""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "site", "public", "data")
os.makedirs(OUT, exist_ok=True)

z = np.load(os.path.join(HERE, "data", "results_race.npz"))
c = np.load(os.path.join(HERE, "data", "race_curves.npz"))
nrm, sec = z["nrm"], z["sec"]
order = np.argsort(nrm, kind="stable")
nrm, sec = nrm[order], sec[order]
Xs = c["Xs"]
cnt = {}
for name, s in (("red", 1), ("green", 2), ("blue", 0)):
    cum = np.cumsum(sec == s)
    idx = np.searchsorted(nrm, Xs, side="right")
    cnt[name] = [int(cum[i - 1]) if i > 0 else 0 for i in idx]
data = {
    "X": [float(x) for x in Xs],
    "counts": cnt,
    "D": [round(float(v), 4) for v in c["D"]],
    "G": {str(m): [round(float(v), 4) for v in c[f"G{m}"]] for m in range(1, 13)},
    "Gmean": {str(m): round(float(np.mean(c[f"G{m}"])), 3) for m in range(1, 13)},
    "central_zeros": [5, 9, 11, 17, 21, 23],
    "total": {k: v[-1] for k, v in cnt.items()},
}
with open(os.path.join(OUT, "race.json"), "w") as f:
    json.dump(data, f, separators=(",", ":"))
print("race.json", data["total"], "Gmean", data["Gmean"])
