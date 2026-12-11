"""prime_figures.py -- the prime races of the tower of signs, for paper/triaxial.typ (Primes on the tower).

    python tools/prime_figures.py      writes paper/figures/primes/race.png (needs numpy and matplotlib)

Every prime p other than 3 names a symmetry of the tower: multiply every sign by p. At level 1 that is the
identity (p = 1 mod 3) or the mirror (p = 2 mod 3); at level 2 one of the six symmetries u = p mod 9.
Dirichlet: each symmetry is named equally often in the long run. Chebyshev: the mirror is ahead for a very
long time (the first lead change is at 608 981 813 029). The figure shows both races up to 10^8.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
OUT = os.path.join(ROOT, "paper", "figures", "primes")
X = 10**8
COL = ["#E5262D", "#1F5FFF", "#12A150"]                  # +, -, |  (triaxial-lib.typ)


def primes(n):
    s = np.ones(n + 1, bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    p = np.nonzero(s)[0]
    return p[p != 3]


def mix(a, b, t):
    a, b = (np.array([int(c[i:i + 2], 16) for i in (1, 3, 5)]) / 255 for c in (a, b))
    return tuple((1 - t) * a + t * b)


def ninecol(k):                                          # the colour of sign k of nine, as in triaxial-lib.typ
    q, r = divmod(k, 3)
    return mix(COL[q], COL[(q + 1) % 3], r / 3)


def main():
    os.makedirs(OUT, exist_ok=True)
    P = primes(X)
    idx = np.unique(np.geomspace(1, len(P) - 1, 6000).astype(int))
    x = P[idx]
    plt.rcParams.update({"font.family": "serif", "font.size": 11, "mathtext.fontset": "cm"})
    fig, (a, b) = plt.subplots(1, 2, figsize=(11, 3.9))

    lead = np.cumsum(np.where(P % 3 == 2, 1, -1))[idx] / (np.sqrt(x) / np.log(x))
    a.fill_between(x, 0, lead, color=COL[1], alpha=0.25, lw=0)
    a.plot(x, lead, color=COL[1], lw=1.1)
    a.axhline(0, color="0.4", lw=0.6)
    a.set_xscale("log")
    a.set_xlabel("$x$")
    a.set_title(r"level 1: (mirror $-$ identity) $/\ (\sqrt{x} / \log x)$", fontsize=11)

    expected = np.arange(1, len(P) + 1)[idx] / 6
    for u in (1, 2, 4, 5, 7, 8):
        c = np.cumsum(P % 9 == u)[idx]
        b.plot(x, (c - expected) / (np.sqrt(x) / np.log(x)), color=ninecol(u), lw=1.0,
               ls="-" if u % 3 == 2 else (0, (3, 1.5)), label=f"$u = {u}$")
    b.axhline(0, color="0.4", lw=0.6)
    b.set_xscale("log")
    b.set_xlabel("$x$")
    b.set_title("level 2: each symmetry minus its share, same scale", fontsize=11)
    b.legend(fontsize=8.5, ncol=3, frameon=False, loc="lower right")
    for ax in (a, b):
        ax.spines[["top", "right"]].set_visible(False)
        ax.set_xlim(100, X)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "race.png"), dpi=200)
    print("wrote paper/figures/primes/race.png")


if __name__ == "__main__":
    main()
