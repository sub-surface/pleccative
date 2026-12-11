"""Figure 9 of paper/triaxial.typ: the 729 signs of level 6 of the tower of signs, and power maps on them.

Panels: (a) the signs by level; (b)-(d) chords s -> n s for n = 2, 3, 7 (envelopes: cardioid, nephroid,
six-cusped epicycloid); (e) n = -2: the chords extend to the tangents of a deltoid circumscribing the circle,
each cut by it in a segment of length 4 (Kakeya's needle); (f) n = -1: parallel chords (the mirror).

    python tools/tower_729.py      ->  paper/figures/tower/*.png

Sign s (0 <= s < 729) is the fraction s/729 of a full turn, drawn at angle 30° + 360° s/729, so that
+, -, | sit where they do on the tripod.  The level of s is the first level of the tower containing it:
0 for s = 0, and 6 - v_3(s) otherwise.
"""
import os, math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({"font.family": "STIXGeneral", "mathtext.fontset": "stix"})
from matplotlib.path import Path
from matplotlib.patches import PathPatch
from matplotlib.collections import LineCollection

N = 729
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "paper", "figures", "tower")
os.makedirs(OUT, exist_ok=True)
RED, BLUE, GREEN = "#E5262D", "#1F5FFF", "#12A150"

def v3(s):
    v = 0
    while s % 3 == 0 and v < 6: s //= 3; v += 1
    return v
def level(s): return 0 if s == 0 else 6 - v3(s)
def ang(s): return math.radians(30 + 360 * s / N)
def branch(s):
    """Which of +, -, | the sign eventually cubes to: the sign of s^(3^5) at level 1, read at level 6."""
    t = (s * 243) % N
    return {0: 0, 243: 1, 486: 2}[t]
COLS = [RED, BLUE, GREEN]

LEVEL_COL = {0: RED, 1: None, 2: "#7a4fd1", 3: "#c27c0e", 4: "#1b9aaa", 5: "#9a9a9a", 6: "#c9c9c9"}

def old_col(s):
    return [RED, BLUE, GREEN][s // 243]

def col_of(s):
    L = level(s)
    return old_col(s) if L <= 1 else LEVEL_COL[L]

def tower(ax):
    """729 rays; earlier levels drawn longer and thicker."""
    for s in range(N):
        L = level(s)
        r = {0: 1.0, 1: 1.0, 2: 0.86, 3: 0.74, 4: 0.64, 5: 0.56, 6: 0.5}[L]
        lw = {0: 2.4, 1: 2.4, 2: 1.4, 3: 0.9, 4: 0.6, 5: 0.4, 6: 0.25}[L]
        ax.plot([0, r * math.cos(ang(s))], [0, r * math.sin(ang(s))], color=col_of(s), lw=lw, solid_capstyle="round", zorder=7 - L)
    for k, lab in enumerate(["+1", "−1", "|1"]):
        a = ang(243 * k)
        ax.text(1.12 * math.cos(a), 1.12 * math.sin(a), lab, ha="center", va="center", fontsize=18, color=old_col(243 * k))
    for s, lab in ((81, "η"), (162, "μ")):
        a = ang(s)
        ax.text(0.99 * math.cos(a), 0.99 * math.sin(a), lab, ha="center", va="center", fontsize=18, color=LEVEL_COL[2])

def chords(ax, k, title):
    """Chords from each sign s to k s: the power map x -> x^k on the signs."""
    segs, cols, lws = [], [], []
    for s in range(N):
        t = (k * s) % N
        if t == s: continue
        segs.append([(math.cos(ang(s)), math.sin(ang(s))), (math.cos(ang(t)), math.sin(ang(t)))])
        L = level(s)
        cols.append(col_of(s) if L >= 2 else old_col(s))
        lws.append({1: 1.4, 2: 0.9, 3: 0.6, 4: 0.45, 5: 0.35, 6: 0.25}[L])
    ax.add_collection(LineCollection(segs, colors=cols, linewidths=lws, alpha=0.6))
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, lw=0.6, color="#bbb"))
    for j in range(3):
        a = ang(243 * j)
        ax.scatter([math.cos(a)], [math.sin(a)], s=40, color=old_col(243 * j), zorder=5)

def envelope(k, n=4000):
    """Envelope of the chords from angle t to angle k t, by intersecting neighbouring chords."""
    pts = []
    ts = np.linspace(0, 2 * np.pi, n, endpoint=False) + math.radians(30)
    off = math.radians(30)
    def line(t):
        u = t - off
        P = np.array([math.cos(t), math.sin(t)]); Q = np.array([math.cos(k * u + off), math.sin(k * u + off)])
        return P, Q - P
    for t in ts:
        (P1, d1), (P2, d2) = line(t), line(t + 1e-4)
        A = np.array([d1, -d2]).T
        if abs(np.linalg.det(A)) < 1e-14: continue
        lam = np.linalg.solve(A, P2 - P1)[0]
        pts.append(P1 + lam * d1)
    return np.array(pts)

def needle(E, P, d):
    """Endpoints of the part of the line P + l d inside the closed curve E (a polygon)."""
    n = np.array([-d[1], d[0]])
    h = (E - P) @ n
    ls = []
    for a in range(len(E)):
        b = (a + 1) % len(E)
        if h[a] == 0 or h[a] * h[b] < 0:
            w = h[a] / (h[a] - h[b]) if h[a] != h[b] else 0
            X = E[a] + w * (E[b] - E[a])
            ls.append((X - P) @ d)
    return P + min(ls) * d, P + max(ls) * d

def line_of(s):
    """The line through sign s and sign -2s on the unit circle."""
    P = np.array([math.cos(ang(s)), math.sin(ang(s))])
    Q = np.array([math.cos(ang(-2 * s)), math.sin(ang(-2 * s))])
    if np.allclose(P, Q):          # a fixed point: the tangent line to the circle
        d = np.array([-P[1], P[0]])
    else:
        d = (Q - P) / np.linalg.norm(Q - P)
    return P, d

def deltoid_panel(ax):
    """Kakeya's needle: the lines through s and -2s are the tangents of a deltoid circumscribing the circle
    of signs; inside the deltoid each is a segment of length 4, turning through every direction."""
    E = envelope(-2)
    segs, cols, lws = [], [], []
    for s in range(N):
        A, B = needle(E, *line_of(s))
        segs.append([A, B]); L = level(s)
        cols.append(col_of(s) if L >= 2 else old_col(s))
        lws.append({0: 2.2, 1: 2.2, 2: 1.2, 3: 0.7, 4: 0.45, 5: 0.3, 6: 0.18}[L])
    ax.add_collection(LineCollection(segs, colors=cols, linewidths=lws, alpha=0.55))
    ax.plot(np.append(E[:, 0], E[0, 0]), np.append(E[:, 1], E[0, 1]), color="#222", lw=1.3, zorder=6)
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, lw=0.9, color="#555", zorder=6))
    for j in range(3):
        a = ang(243 * j)
        ax.scatter([math.cos(a)], [math.sin(a)], s=22, color=old_col(243 * j), zorder=8)

def figure():
    fig, axs = plt.subplots(2, 3, figsize=(15, 10.6), dpi=200)
    panels = [(tower, None, "(a) the 729 signs of level 6"),
              (chords, 2, r"(b) squaring, $x \mapsto x^2$"),
              (chords, 3, r"(c) cubing, $x \mapsto x^3$"),
              (chords, 7, r"(d) the seventh power, $x \mapsto x^7$"),
              (deltoid_panel, None, r"(e) $x \mapsto x^{-2}$: Kakeya's needle"),
              (chords, -1, r"(f) the reciprocal, $x \mapsto x^{-1}$")]
    for ax, (f, k, title) in zip(axs.flat, panels):
        ax.set_aspect("equal"); ax.axis("off")
        if k is None: f(ax)
        else: f(ax, k, title)
        lim = 3.25 if f is deltoid_panel else 1.22
        ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim)
        ax.set_title(title, fontsize=19, y=-0.05)
    fig.subplots_adjust(wspace=0.02, hspace=0.08, left=0.01, right=0.99, top=0.99, bottom=0.03)
    fig.savefig(os.path.join(OUT, "tower-729.png"), bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)

if __name__ == "__main__":
    figure(); print("written to", os.path.normpath(OUT))
