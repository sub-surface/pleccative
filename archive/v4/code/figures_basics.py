"""figures_basics.py -- the gentle figures of Part I (v3): multiplication as turning, addition as walking,
and one-picture intuitions for each model.   python figures_basics.py [name]  -> ../paper/figs/
"""
import math, sys
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle, Arc
import figures as F
from figures import POS, PLC, NEG, INK, GREY, LIGHT, GOLD, COL, E, pt, mix, tint, blank, rays, title, save

FIGS = {}
LAB = [r"$+$", r"$|$", r"$|^2$"]


def figure(fn):
    FIGS[fn.__name__] = fn
    return fn


def ang(i):
    return math.atan2(E[i, 1], E[i, 0])


def arc_arrow(ax, a0, a1, r, color, lw=1.4, z=3, txt=None, tr=None, fs=9):
    """arrow along a circle of radius r from angle a0 to a1 (radians, a1 may be < a0)"""
    ts = np.linspace(a0, a1, 60)
    ax.plot(r * np.cos(ts), r * np.sin(ts), color=color, lw=lw, zorder=z, solid_capstyle="round")
    p, q = ts[-4], ts[-1]
    ax.annotate("", (r * math.cos(q), r * math.sin(q)), (r * math.cos(p), r * math.sin(p)),
                arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, mutation_scale=11), zorder=z)
    if txt:
        m = (a0 + a1) / 2
        rr = tr or r + 0.28
        ax.text(rr * math.cos(m), rr * math.sin(m), txt, color=color, fontsize=fs, ha="center", va="center")


def arrow(ax, a, b, color, lw=1.8, ms=12, z=4):
    ax.annotate("", b, a, arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, mutation_scale=ms,
                                          shrinkA=0, shrinkB=0), zorder=z)


@figure
def fig_turns():
    fig, axs = plt.subplots(1, 3, figsize=(11.0, 3.9))
    plt.subplots_adjust(wspace=0.1)
    # (a) the old line: multiplying by -1 is a half turn
    ax = axs[0]
    blank(ax, 1.75, (-2.05, 1.6))
    ax.plot([-1.4, 1.4], [0, 0], color=INK, lw=1.0)
    for x, c, l in ((1.2, POS, r"$+1$"), (-1.2, NEG, r"$-1$")):
        ax.plot(x, 0, "o", color=c, ms=8, zorder=4)
        ax.text(x, -0.28, l, color=c, ha="center", va="top", fontsize=10)
    ax.plot(0, 0, "o", color=INK, ms=4)
    arc_arrow(ax, 0.08, math.pi - 0.08, 1.2, GREY, txt=r"$\times(-1)$: half a turn", tr=1.48)
    arc_arrow(ax, math.pi + 0.08, 2 * math.pi - 0.08, 1.2, tint(GREY, 0.3))
    ax.text(0, -1.55, "two half turns make a whole turn:\n" r"$(-1)\times(-1)=+1$", ha="center", va="top",
            fontsize=8.5, linespacing=1.4)
    title(ax, "(a) two arms: a sign is a half turn")
    # (b) three arms: multiplying by |1 is a third of a turn
    ax = axs[1]
    blank(ax, 1.75, (-2.05, 1.6))
    for i in range(3):
        ax.plot([0, 1.2 * E[i, 0]], [0, 1.2 * E[i, 1]], color=COL[i], lw=2.4, solid_capstyle="round")
        ax.plot(*(1.2 * E[i]), "o", color=COL[i], ms=8, zorder=4)
        ax.text(*(1.52 * E[i]), LAB[i] + "$1$", color=COL[i], fontsize=10, ha="center", va="center")
    ax.plot(0, 0, "o", color=INK, ms=4)
    for i in range(3):
        a0, a1 = ang(i), ang((i + 1) % 3)
        if a1 > a0:
            a1 -= 2 * math.pi
        arc_arrow(ax, a0 - 0.12, a1 + 0.12, 0.72, GREY, lw=1.1)
    ax.text(0, 0.2, r"$\times|1$", fontsize=9, ha="center", color=GREY)
    ax.text(0, -1.75, "each step is a third of a turn:\n" r"$|1\times|1=|^2 1$,  $|1\times|^2 1=+1$", ha="center",
            va="top", fontsize=8.5, linespacing=1.4)
    title(ax, "(b) three arms: a sign is a third of a turn")
    # (c) squaring doubles the turn: a clock of turns
    ax = axs[2]
    blank(ax, 1.75, (-2.05, 1.6))
    ax.add_patch(Circle((0, 0), 1.0, fill=False, ec=LIGHT, lw=1.0))
    a0 = ang(0)
    marks = [(0, COL[0], LAB[0] + r"$1$", "0"), (1 / 3, COL[1], LAB[1] + r"$1$", "1/3"),
             (2 / 3, COL[2], LAB[2] + r"$1$", "2/3"), (1 / 2, INK, r"$-1$", "1/2")]
    P = {}
    for t, c, lab, fr in marks:
        th = a0 - 2 * math.pi * t            # turns go clockwise in our drawing
        q = np.array([math.cos(th), math.sin(th)])
        P[fr] = q
        if fr == "1/2":
            ax.plot(*q, "o", ms=8, mfc="white", mec=INK, mew=1.4, zorder=4)
        else:
            ax.plot(*q, "o", ms=8, color=c, zorder=4)
        ax.text(*(1.3 * q), lab, color=c, fontsize=10, ha="center", va="center")
        ax.text(*(0.72 * q), fr, color=GREY, fontsize=8, ha="center", va="center")
    for src, dst, rad in (("2/3", "1/3", -0.5), ("1/2", "0", 0.45)):
        ax.annotate("", P[dst] * 0.93, P[src] * 0.93, arrowprops=dict(arrowstyle="-|>", color=GOLD, lw=1.3,
                    mutation_scale=11, connectionstyle=f"arc3,rad={rad}"), zorder=3)
    ax.text(0, -1.5, "square = double the turn:\n"
            r"$2\times\frac{1}{2}=1$: $(-1)^2=+1$" "\n" r"$2\times\frac{2}{3}=\frac{4}{3}$: $(|^2 1)^2=|1$",
            ha="center", va="top", fontsize=8.5, linespacing=1.5)
    title(ax, "(c) squaring doubles the turn")
    save(fig, "fig_turns")


@figure
def fig_walk():
    fig, axs = plt.subplots(1, 3, figsize=(11.0, 3.9), gridspec_kw=dict(width_ratios=[1.15, 1, 0.9]))
    plt.subplots_adjust(wspace=0.12)
    # (a) adding is walking
    ax = axs[0]
    blank(ax, 3.4, (-3.5, 2.6))
    for v in F.lattice(3.3):
        ax.plot(*pt(v), "o", ms=1.8, color=LIGHT, zorder=1)
    rays(ax, 3.1, lw=1.0, alpha=0.4, z=1, labels=True, lab_r=3.4, fs=10)
    a = np.zeros(2)
    b = a + 2 * E[0]
    c = b + 3 * E[1]
    arrow(ax, a, b, POS)
    arrow(ax, b, c, PLC)
    ax.plot(*c, "o", ms=8, mfc="white", mec=mix((2, 3, 0)), mew=1.8, zorder=5)
    ax.text(*(b + np.array([0.15, 0.15])), r"$+2$", color=POS, fontsize=9.5)
    ax.text(*(c + np.array([0.25, -0.05])), r"$+2+|3=\langle2,3,0\rangle$", fontsize=9, va="center")
    title(ax, "(a) adding is walking along the arms")
    # (b) three steps close up; the honest minus one
    ax = axs[1]
    blank(ax, 1.7, (-1.75, 1.45))
    p0 = np.array([-0.35, 0.25])
    q1 = p0 + 1.2 * E[0]
    q2 = q1 + 1.2 * E[1]
    q3 = q2 + 1.2 * E[2]
    arrow(ax, p0, q1, POS)
    arrow(ax, q1, q2, PLC)
    arrow(ax, q2, q3, NEG)
    ax.plot(*p0, "o", color=INK, ms=4)
    ax.text(*((p0 + q1) / 2 + np.array([-0.05, 0.22])), r"$+1$", color=POS, fontsize=9.5, ha="center")
    ax.text(*((q1 + q2) / 2 + np.array([0.28, 0])), r"$|1$", color=PLC, fontsize=9.5, ha="center")
    ax.text(*((q2 + q3) / 2 + np.array([-0.3, -0.15])), r"$|^2 1$", color=NEG, fontsize=9.5, ha="center")
    ax.text(0, -1.45, "one of each colour walks you home:\n" r"$+1+|1+|^2 1=0$, so $-1=|1+|^2 1$",
            ha="center", va="top", fontsize=8.5, linespacing=1.4)
    title(ax, "(b) three colours cancel")
    # (c) the recipe: a colour vector, and what does not matter
    ax = axs[2]
    ax.set_xlim(-0.2, 4.6)
    ax.set_ylim(-1.6, 4.4)
    ax.axis("off")
    for k, (vec, x0, cap) in enumerate((((2, 3, 0), 0.1, r"$\langle2,3,0\rangle$"),
                                        ((3, 4, 1), 2.4, r"$\langle3,4,1\rangle$"))):
        for i, h in enumerate(vec):
            x = x0 + 0.55 * i
            ax.add_patch(Rectangle((x, 0), 0.42, h * 0.8, color=tint(COL[i], 0.4), lw=0))
            ax.add_patch(Rectangle((x, 0), 0.42, h * 0.8, fill=False, ec=COL[i], lw=0.9))
            ax.text(x + 0.21, -0.12, LAB[i], color=COL[i], ha="center", va="top", fontsize=9)
        ax.text(x0 + 0.76, -0.75, cap, ha="center", va="top", fontsize=9)
    ax.plot([2.3, 4.1], [0.8, 0.8], color=INK, lw=0.8, ls=(0, (2, 2)))
    ax.text(2.15, 2.3, "=", fontsize=16, ha="center", va="center")
    ax.text(2.2, 4.25, "a number is a recipe of colours;\none of each colour is nothing",
            ha="center", va="top", fontsize=8.5, linespacing=1.4)
    title(ax, "(c) the same number, two recipes")
    save(fig, "fig_walk")


@figure
def fig_nogo():
    """why three signs cannot be closed: 1 and -1 must share a sign"""
    fig, axs = plt.subplots(1, 2, figsize=(8.6, 3.4), gridspec_kw=dict(width_ratios=[1, 1.1]))
    plt.subplots_adjust(wspace=0.15)
    ax = axs[0]
    blank(ax, 1.7, (-2.0, 1.5))
    for i in range(3):
        ax.plot([0, 1.2 * E[i, 0]], [0, 1.2 * E[i, 1]], color=COL[i], lw=2.2)
        ax.text(*(1.45 * E[i]), LAB[i], color=COL[i], fontsize=11, ha="center", va="center")
    m1 = -1.2 * E[0]
    ax.plot(*m1, "o", ms=9, mfc="white", mec=INK, mew=1.5, zorder=5)
    ax.text(*(m1 + np.array([0, 0.3])), r"$-1$", fontsize=10, ha="center")
    ax.text(0, -1.68, r"$(-1)^2=+1$, so the sign of $-1$" "\n" "is a turn that undoes itself",
            ha="center", va="top", fontsize=8.5, linespacing=1.4)
    title(ax, "(a) where can $-1$ go?")
    ax = axs[1]
    ax.axis("off")
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 6)
    rows = [("a half turn", "it needs an arm opposite +,", "so the arms come in pairs: 2, 4, 6, ..."),
            ("no turn at all", r"then $1$ and $-1$ share an arm,", r"but they add up to $0$, which is on no arm"),
            ("a third of a turn", "twice a third is not a whole turn:", r"$(|1)^2=|^2 1$, not $+1$")]
    for k, (a, b, c) in enumerate(rows):
        y = 5.0 - 1.85 * k
        ok = k == 0
        ax.add_patch(Rectangle((0.1, y - 0.8), 9.8, 1.5, color=tint(GOLD, 0.8) if ok else tint(INK, 0.93), lw=0))
        ax.text(0.4, y + 0.38, ("possible: " if ok else "impossible: ") + a, fontsize=10, va="center", weight="bold",
                color=INK)
        ax.text(0.4, y - 0.12, b, fontsize=8.5, va="center", color=INK)
        ax.text(0.4, y - 0.5, c, fontsize=8.5, va="center", color=INK)
    title(ax, "(b) the three options for the sign of $-1$")
    save(fig, "fig_nogo")


@figure
def doodle_middle():
    """Model 0 in one picture: subtract the middle colour"""
    fig, ax = F.doodle(2.4, 2.1)
    ax.set_xlim(-0.2, 3.2); ax.set_ylim(-0.9, 3.3); ax.axis("off")
    v = (4, 5, 0)
    for i, h in enumerate(v):
        x = 0.2 + 0.7 * i
        ax.add_patch(Rectangle((x, 0), 0.5, h * 0.5, color=tint(COL[i], 0.45), lw=0))
        ax.text(x + 0.25, -0.1, LAB[i], color=COL[i], ha="center", va="top", fontsize=9)
    ax.plot([0.05, 2.4], [2.0, 2.0], color=INK, lw=0.8, ls=(0, (2, 2)))
    ax.add_patch(Rectangle((0.9, 2.0), 0.5, 0.5, fill=False, ec=PLC, lw=1.4, hatch="////"))
    ax.text(2.45, 2.0, "middle", fontsize=7, va="center")
    ax.text(1.5, 3.2, r"$+4\oplus|5=|1$", ha="center", va="top", fontsize=8.5)
    ax.text(1.5, -0.55, "keep what sticks out\nabove the middle bar", ha="center", va="top", fontsize=7)
    save(fig, "doodle_middle")


@figure
def doodle_bigwins():
    """Model II in one picture: the bigger number wins; equal ones blur"""
    fig, ax = F.doodle(2.4, 2.1)
    blank(ax, 1.6, (-1.2, 1.5))
    for i in range(3):
        ax.plot([0, 1.25 * E[i, 0]], [0, 1.25 * E[i, 1]], color=tint(COL[i], 0.5), lw=1.4)
    big, small = 1.15 * E[0], 0.45 * E[1]
    ax.plot(*big, "o", color=POS, ms=9, zorder=4)
    ax.plot(*small, "o", color=PLC, ms=5, zorder=4)
    ax.text(*(big + np.array([0.0, 0.28])), r"$+5$", color=POS, fontsize=9, ha="center")
    ax.text(*(small + np.array([0.3, 0.0])), r"$|2$", color=PLC, fontsize=9, va="center")
    for i in range(3):
        ax.plot([0, 0.6 * E[i, 0]], [0, 0.6 * E[i, 1]], color=GOLD, lw=6, alpha=0.35, solid_capstyle="round")
    ax.text(0, -1.0, r"$+5\boxplus|2=+5$;  $|2\boxplus|2=$ the gold blur", ha="center", fontsize=7)
    save(fig, "doodle_bigwins")


if __name__ == "__main__":
    want = sys.argv[1:]
    for name, fn in FIGS.items():
        if not want or any(w in name for w in want):
            fn()
