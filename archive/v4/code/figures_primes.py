"""figures_primes.py -- the Part II figures (pleccative primes) of 'On Pleccative Numbers' v3.

python figures_primes.py [name]   -> ../paper/figs/
Imports the palette and helpers from figures.py; data from primes.py, results_race.npz, race_curves.npz.
"""
import math, os, sys
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Wedge, Rectangle
import figures as F
from figures import POS, PLC, NEG, INK, GREY, LIGHT, GOLD, COL, E, pt, mix, tint, blank, rays, title, save
import primes as PR

HERE = os.path.dirname(os.path.abspath(__file__))
FIGS = {}


def figure(fn):
    FIGS[fn.__name__] = fn
    return fn


def red(a, b):
    v = (a, b, 0)
    m = min(v)
    return tuple(x - m for x in v)


def is_eis_prime(a, b):
    N = a * a - a * b + b * b
    if F.is_prime(N):
        return True
    r = math.isqrt(N)
    return r * r == N and F.is_prime(r) and r % 3 == 2 and (a == 0 or b == 0 or a == b)


# angular sectors in the drawing's orientation: the sector *between* arms i and j
def sector_wedge(ax, i, j, R, colour, alpha=0.08):
    a1 = math.degrees(math.atan2(E[i, 1], E[i, 0]))
    a2 = math.degrees(math.atan2(E[j, 1], E[j, 0]))
    lo, hi = sorted([a1, a2])
    if hi - lo > 180:
        lo, hi = hi, lo + 360
    ax.add_patch(Wedge((0, 0), R, lo, hi, color=colour, alpha=alpha, lw=0, zorder=0))


@figure
def fig_primes():
    fig = plt.figure(figsize=(11.0, 4.6))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.25, 1.0, 0.82], wspace=0.12)

    # (a) the pleccative primes in the plane
    ax = fig.add_subplot(gs[0])
    R = 7.4
    blank(ax, R + 0.6, (-R - 2.2, R + 0.2))
    for (i, j) in ((0, 1), (1, 2), (2, 0)):
        sector_wedge(ax, i, j, R, mix([1 if k in (i, j) else 0 for k in range(3)]), 0.07)
    K = 10
    for a in range(-K, K + 1):
        for b in range(-K, K + 1):
            if (a, b) == (0, 0):
                continue
            v = red(a, b)
            p = pt(v)
            if np.linalg.norm(p) > R:
                continue
            if is_eis_prime(a, b):
                on_arm = sum(1 for c in v if c) == 1
                prim = a % 3 == 2 and b % 3 == 0
                ax.plot(*p, "o", ms=6.2 if prim else 4.2, color=mix(v), mec=INK if prim else "none", mew=0.9,
                        zorder=4)
                if on_arm:
                    ax.plot(*p, "s", ms=7.0, mfc="none", mec=GOLD, mew=1.3, zorder=5)
            else:
                ax.plot(*p, "o", ms=1.4, color=LIGHT, zorder=2)
    rays(ax, R, lw=1.1, alpha=0.55, z=1, labels=True, lab_r=R + 0.45)
    ax.text(0, -R - 0.75, "dots: pleccative primes;  ringed: the primary one of each six\n"
            "gold squares: primes on the tripod ($p\\equiv2$ mod 3)", fontsize=7.6, va="top", ha="center",
            linespacing=1.35)
    title(ax, "(a) the pleccative primes")

    # (b) the necklace: pleccative signs mod 31
    ax = fig.add_subplot(gs[1])
    p = 31
    pi, _ = PR.split_primary_pair(p)
    blank(ax, 1.42, (-1.5, 1.42))
    ax.add_patch(Circle((0, 0), 1.0, fill=False, ec=LIGHT, lw=0.8))
    for x in range(1, p):
        s = PR.plec_sign((x, 0), pi, p)
        ang = math.pi / 2 - 2 * math.pi * x / p
        q = np.array([math.cos(ang), math.sin(ang)])
        ax.add_patch(Circle(q, 0.072, color=COL[s], zorder=3))
        ax.text(*(1.19 * q), str(x), fontsize=6.6, ha="center", va="center", color=INK)
    ax.add_patch(Circle((0, 1.0), 0.072, fc="white", ec=INK, lw=0.8, zorder=3))
    ax.text(0, 1.19, "0", fontsize=6.6, ha="center", va="center")
    counts = [sum(PR.plec_sign((x, 0), pi, p) == k for x in range(1, p)) for k in range(3)]
    for k, lab in enumerate([r"$+$: the cubes", r"$|$", r"$|^2$"]):
        ax.plot(-0.55 + 0.0, 0.3 - 0.22 * k, "o", color=COL[k], ms=6)
        ax.text(-0.45, 0.3 - 0.22 * k, f"{lab}  ({counts[k]})", fontsize=7.8, va="center")
    ax.text(0, -0.55, r"$x\mapsto x^{(p-1)/3}$", fontsize=8.5, ha="center")
    title(ax, f"(b) the pleccative sign of a residue, mod {p}")

    # (c) the addition table of signs mod 103 and its prime
    ax = fig.add_subplot(gs[2])
    p = 103
    pi, _ = PR.split_primary_pair(p)
    T = PR.cyclotomic_numbers(pi, p)
    ax.imshow(T - (p - 2) / 9, cmap="RdBu_r", vmin=-4, vmax=4, extent=[0, 3, 3, 0])
    for i in range(3):
        for j in range(3):
            ax.text(j + 0.5, i + 0.5, str(T[i, j]), ha="center", va="center", fontsize=11, color=INK)
    lab = [r"$+$", r"$|$", r"$|^2$"]
    ax.set_xticks([0.5, 1.5, 2.5]); ax.set_yticks([0.5, 1.5, 2.5])
    ax.set_xticklabels(lab, fontsize=11); ax.set_yticklabels(lab, fontsize=11)
    for t, c in zip(ax.get_xticklabels(), COL): t.set_color(c)
    for t, c in zip(ax.get_yticklabels(), COL): t.set_color(c)
    ax.set_xlabel(r"sign of $x+1$", fontsize=8.5); ax.set_ylabel(r"sign of $x$", fontsize=8.5)
    ax.tick_params(length=0)
    for sp in ax.spines.values(): sp.set_visible(False)
    J = PR.jacobi_sum(pi, p)
    ax.text(1.5, 3.75, rf"mean $(p-2)/9={(p - 2) / 9:.1f}$" "\n" rf"Jacobi sum $={J[0]}{J[1]:+d}\omega=\pi$, $N(\pi)={p}$",
            ha="center", va="top", fontsize=7.8, linespacing=1.4)
    title(ax, f"(c) how signs add, mod {p}")
    save(fig, "fig_primes")


@figure
def fig_weil():
    fig, axs = plt.subplots(1, 2, figsize=(10.4, 4.0), gridspec_kw=dict(width_ratios=[1, 1.5], wspace=0.25))
    P_ = [p for p in PR.sieve(200000).tolist() if p % 3 == 1]
    ang, dev, ps = [], [], []
    for p in P_:
        for (a, b) in PR.split_primary_pair(p):          # both conjugates: one alone is biased
            ang.append(PR.angle(a, b))
        x, y = PR.x2_plus_3y2(p)
        # 4p = L^2 + 27 M^2 with L = 1 mod 3: L = 2x up to sign (4p = (2x)^2 + 27 (2y/3)^2 ... use direct search)
        for M in range(0, math.isqrt(4 * p // 27) + 1):
            r = 4 * p - 27 * M * M; L = math.isqrt(r)
            if L * L == r: break
        L = L if L % 3 == 1 else -L
        dev.append((L - 8) / math.sqrt(p)); ps.append(p)
    ang = np.array(ang)
    # (a) J/sqrt p on the unit circle
    ax = axs[0]
    blank(ax, 1.45)
    ax.add_patch(Circle((0, 0), 1.0, fill=False, ec=LIGHT, lw=0.8))
    sel = ang[: 1400]
    ax.scatter(np.cos(sel), np.sin(sel), s=7, c=[COL[int(t // (2 * math.pi / 3))] for t in sel], alpha=0.8, lw=0, zorder=3)
    h, edges = np.histogram(ang, bins=60, range=(0, 2 * math.pi))
    h = h / h.mean()
    for k in range(60):
        t = (edges[k] + edges[k + 1]) / 2
        r0, r1 = 1.08, 1.08 + 0.22 * h[k]
        ax.plot([r0 * math.cos(t), r1 * math.cos(t)], [r0 * math.sin(t), r1 * math.sin(t)], color=GREY, lw=2.2,
                solid_capstyle="butt")
    for k, lab in enumerate([r"$+$", r"$|$", r"$|^2$"]):
        t = 2 * math.pi * k / 3
        ax.plot([0, 0.92 * math.cos(t)], [0, 0.92 * math.sin(t)], color=COL[k], lw=1.0, alpha=0.7)
        ax.text(0.7 * math.cos(t + 0.32), 0.7 * math.sin(t + 0.32), lab, color=COL[k], fontsize=10, ha="center", va="center")
    ax.text(0, -1.42, f"$J/\\sqrt{{p}}=\\pi/|\\pi|$, both conjugates, {len(P_)} primes $p<2\\cdot10^5$\n(grey: angle histogram, flat = Hecke)",
            fontsize=7.6, ha="center", va="top")
    title(ax, "(a) every Jacobi sum lies on the circle of radius $\\sqrt{p}$")
    # (b) the Weil band
    ax = axs[1]
    ax.scatter(ps, dev, s=1.2, color=NEG, alpha=0.5, lw=0)
    ax.axhline(2, color=GOLD, lw=1.2); ax.axhline(-2, color=GOLD, lw=1.2)
    ax.set_xscale("log")
    ax.set_ylim(-3.6, 3.6)
    ax.set_xlabel("$p$", fontsize=9)
    ax.set_ylabel(r"$\left(9\,(+,+)_p-p\right)/\sqrt{p}$", fontsize=9)
    ax.text(1.6e5, 2.15, r"$\pm2$: the Riemann hypothesis for $u^3+v^3=w^3$", fontsize=8, ha="right", va="bottom",
            color="#6b5520")
    ax.tick_params(labelsize=8)
    title(ax, "(b) how often $x$ and $x+1$ are both cubes, normalised")
    save(fig, "fig_weil")


@figure
def fig_race():
    cur = np.load(os.path.join(HERE, "data", "race_curves.npz"))
    fig, axs = plt.subplots(1, 2, figsize=(10.6, 3.9), gridspec_kw=dict(width_ratios=[1.35, 1], wspace=0.24))
    ax = axs[0]
    X = cur["Xs"]
    ax.fill_between(X, 0, cur["D"], color=tint(mix([1, 0, 0]), 0.55), lw=0)
    ax.plot(X, cur["D"], color=mix([1, 0, 0]), lw=1.1)
    ax.axhline(1 / 3, color=INK, lw=0.8, ls=(0, (4, 3)))
    box = dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.9)
    ax.text(1.5e7, 1 / 3 - 0.09, "primes on the arms alone: $1/3$", fontsize=7.8, va="top", ha="center", bbox=box)
    pred = 1 / 3 + 2 * math.sqrt(3) / math.pi * (1 / 5 + 1 / 11)
    ax.axhline(pred, color=GOLD, lw=1.0)
    ax.text(1.25e4, 3.45, r"gold line: $1/3$ $+$ central zeros at $m=5,11$", fontsize=7.8, color="#6b5520", bbox=box)
    ax.set_xscale("log")
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_ylim(-0.3, 3.8)
    ax.set_xlabel("$X$", fontsize=9)
    ax.set_ylabel(r"red's lead, $\times\log X/\sqrt{X}$", fontsize=8.5)
    ax.tick_params(labelsize=8)
    title(ax, r"(a) the colour race: primary primes up to $10^8$")
    ax = axs[1]
    ms = np.arange(1, 13)
    obs = np.array([cur[f"G{m}"].mean() for m in ms])
    pred0 = -(-1.0) ** ms
    zero = np.array([m % 12 in (5, 9, 11) for m in ms])
    ax.bar(ms, obs, 0.62, color=[GOLD if z else tint(INK, 0.55) for z in zero], lw=0)
    ax.scatter(ms, pred0, marker="_", s=180, color=INK, lw=1.4, zorder=4, label="no central zero: $-(-1)^m$")
    ax.scatter(ms[zero], pred0[zero] - 2, marker="_", s=180, color="#8a5a00", lw=1.4, zorder=4,
               label="with a central zero: $-(-1)^m-2$")
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xticks(ms)
    ax.set_ylim(-2.1, 2.1)
    ax.set_xlabel("$m$", fontsize=9)
    ax.set_ylabel(r"log-mean of $\sum\cos(m\varphi_\pi)\log N\pi/\sqrt{X}$", fontsize=8)
    ax.legend(frameon=False, fontsize=7.4, loc="upper right", ncol=1)
    ax.tick_params(labelsize=8)
    title(ax, "(b) where the lead comes from")
    save(fig, "fig_race")


@figure
def doodle_minusone():
    """the honest minus one: two colours, squaring to +"""
    fig, ax = F.doodle(2.4, 2.3)
    blank(ax, 1.5, (-1.35, 1.45))
    for i in range(3):
        ax.plot(*F.wobble(np.array([[0, 0], 1.15 * E[i]]), 0.015, seed=i).T, color=COL[i], lw=1.6)
        ax.text(*(1.33 * E[i]), F.LBLm[i], color=COL[i], fontsize=10, ha="center", va="center")
    m1 = pt((0, 1, 1))
    ax.plot(*F.wobble(np.array([E[1], m1, E[2]]), 0.012, seed=7).T, color=GREY, lw=0.7, ls=(0, (2, 2)))
    ax.plot(*m1, "o", mfc="white", mec=mix([0, 1, 1]), mew=1.7, ms=8)
    ax.text(*(m1 + np.array([-0.05, 0.27])), r"$-1=\langle0,1,1\rangle$", fontsize=7.5, ha="center")
    ax.text(0, -1.3, r"$(-1)^2=+1$,  $(|1)^3=+1$", fontsize=7.5, ha="center")
    save(fig, "doodle_minusone")


if __name__ == "__main__":
    want = sys.argv[1:]
    for name, fn in FIGS.items():
        if not want or any(w in name for w in want):
            fn()
