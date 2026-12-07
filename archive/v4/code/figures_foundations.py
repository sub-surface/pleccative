"""figures_foundations.py -- the figure of 'Foundations of Pleccative Arithmetic'.

python figures_foundations.py   -> ../paper/figs/ff_ops.pdf (and .png)

(a) mirror and norm: y = <3,1,0> times its mirror image lands on the red arm at 7.
(b) division with remainder: 10 / y, rounded to the nearest lattice point q = <4,0,1>;
    the rounding cell, and the circle of norm 3/4 that contains it.
(c) the six units, with the honest -1 between the green and blue arms.
"""
import math
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Circle
import figures as F
from figures import POS, PLC, NEG, INK, GREY, LIGHT, GOLD, COL, E, pt, blank, rays, title, save, tint
from figures_basics import arc_arrow, arrow, ang


def dots(ax, R, ms=1.8):
    for v in F.lattice(R):
        ax.plot(*pt(v), "o", ms=ms, color=LIGHT, zorder=1)


def pair(a, b):
    """the pair (a, b) = a + b*omega as a plane point"""
    return a * E[0] + b * E[1]


def main():
    fig, axs = plt.subplots(1, 3, figsize=(9.4, 3.05), gridspec_kw=dict(width_ratios=[1.25, 1.0, 0.85]))
    plt.subplots_adjust(wspace=0.08, top=0.9)
    TT = []

    # (a) mirror and norm
    ax = axs[0]
    blank(ax, 4.0, (-1.7, 4.2))
    ax.set_xlim(-1.3, 7.3)
    for v in F.lattice(9.0):
        p = pt(v)
        if -1.3 < p[0] < 7.3 and -1.7 < p[1] < 4.2:
            ax.plot(*p, "o", ms=1.8, color=LIGHT, zorder=1)
    rays(ax, 1.6, lw=1.0, alpha=0.35, z=1)
    y, yb, n = pt((3, 1, 0)), pt((3, 0, 1)), pt((7, 0, 0))
    red = E[0]
    ax.plot([-0.6 * red[0], 7.4 * red[0]], [-0.6 * red[1], 7.4 * red[1]], color=POS, lw=0.8, ls=(0, (4, 3)), alpha=0.6, zorder=1)
    for p, c, lab, off, ha in ((y, F.mix((3, 1, 0)), r"$y=\langle3,1,0\rangle$", (-0.15, -0.42), "center"),
                               (yb, F.mix((3, 0, 1)), r"$\overline{y}=\langle3,0,1\rangle$", (-0.15, 0.42), "center"),
                               (n, POS, r"$y\,\overline{y}=+7$", (-0.1, -0.5), "center")):
        arrow(ax, (0, 0), p, c, lw=1.7)
        ax.plot(*p, "o", ms=6, color=c, zorder=5)
        ax.text(p[0] + off[0], p[1] + off[1], lab, color=INK, fontsize=9, ha=ha, va="center")
    # the mirror line and the two equal turns
    t0, ty, tb = ang(0), math.atan2(y[1], y[0]), math.atan2(yb[1], yb[0])
    arc_arrow(ax, t0, ty, 1.25, GREY, lw=1.0)
    arc_arrow(ax, t0, tb, 1.25, GREY, lw=1.0)
    ax.annotate("", yb, y, arrowprops=dict(arrowstyle="<->", color=GREY, lw=0.8, ls=(0, (2, 2)),
                                           shrinkA=5, shrinkB=5), zorder=2)
    ax.text(4.2, -0.45, "mirror: swap green and blue.\nThe turns cancel and the sizes\n"
            r"multiply: $\sqrt{7}\times\sqrt{7}=7=N(y)$.", fontsize=8.3, ha="center", va="top", linespacing=1.45,
            color=INK, bbox=dict(fc="white", ec="none", pad=1.5), zorder=6)
    TT.append((ax, "(a) a number times its mirror image"))

    # (b) division with remainder, in the quotient plane
    ax = axs[1]
    blank(ax, 2.35, (-2.55, 2.15))
    q = pair(3, -1)                      # <4,0,1>
    z = pair(20 / 7, -10 / 7)            # 10 / y exactly
    c0 = np.array([0.0, 0.0]) - q        # shift so that q sits at the centre of the panel
    for v in F.lattice(9.0):
        p = pt(v) - q
        if abs(p[0]) < 2.4 and -1.25 < p[1] < 2.2:
            ax.plot(*p, "o", ms=3.0, color="#bdbdbd", zorder=1)
    h0, h1 = 0.5 * E[0], 0.5 * E[1]
    cell = np.array([h0 + h1, h0 - h1, -h0 - h1, -h0 + h1])
    ax.add_patch(Polygon(cell, closed=True, fc=(0.95, 0.89, 0.72), ec=GOLD, lw=1.0, zorder=2))
    ax.add_patch(Circle((0, 0), math.sqrt(3) / 2, fill=False, ec=GOLD, lw=0.9, ls=(0, (3, 2)), zorder=2))
    ax.plot(0, 0, "o", ms=7, color=F.mix((4, 0, 1)), zorder=5)
    ax.text(0.2, -0.2, r"$q=\langle4,0,1\rangle$", fontsize=9, ha="left", va="top")
    zz = z - q
    ax.plot(*zz, "x", ms=7, mew=1.8, color=INK, zorder=6)
    ax.text(zz[0] - 0.14, zz[1] + 0.28, r"$10\div y$", fontsize=9, ha="right")
    ax.text(0, -1.42, "round each coordinate: the error lies\n"
            r"in the shaded cell, inside $N\leq\frac{3}{4}$." "\n"
            r"$10=y\,q+r$ with $r=-|1$, $N(r)=1<7$.",
            fontsize=8.3, ha="center", va="top", linespacing=1.45)
    TT.append((ax, "(b) dividing with remainder"))

    # (c) the six units
    ax = axs[2]
    blank(ax, 1.75, (-2.05, 1.7))
    hexa = np.array([pt(v) for v in ((1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 0, 1), (1, 0, 1))])
    ax.add_patch(Polygon(hexa * 1.2, closed=True, fill=False, ec=LIGHT, lw=1.0, zorder=1))
    names = {(1, 0, 0): r"$+1$", (0, 1, 0): r"$|1$", (0, 0, 1): r"$|^21$",
             (0, 1, 1): r"$-1$", (1, 0, 1): r"$-|1$", (1, 1, 0): r"$-|^21$"}
    for v, lab in names.items():
        p = 1.2 * pt(v)
        on_arm = sum(v) == 1
        c = COL[v.index(1)] if on_arm else F.mix(v)
        ax.plot([0, p[0]], [0, p[1]], color=c, lw=2.0 if on_arm else 1.0, ls="-" if on_arm else (0, (3, 2)),
                solid_capstyle="round", zorder=2)
        ax.plot(*p, "o", ms=7 if on_arm else 6, color=c, mfc=c if on_arm else "white", mew=1.6, zorder=4)
        r = 1.52 * pt(v)
        ax.text(*r, lab, fontsize=9.5, ha="center", va="center", color=INK if not on_arm else c)
    ax.plot(0, 0, "o", color=INK, ms=3.5, zorder=5)
    ax.text(0, -1.78, "six numbers of norm 1;\nthe honest $-1$ is half a turn", fontsize=8.3, ha="center",
            va="top", linespacing=1.45)
    TT.append((ax, "(c) the six units"))

    for ax, t in TT:                     # titles on one baseline, whatever each panel's aspect
        b = ax.get_position()
        fig.text((b.x0 + b.x1) / 2, 0.97, t, ha="center", va="top", fontsize=10.5)
    save(fig, "ff_ops")


# ---------------------------------------------------------------- the order figure
def pmul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def pnorm(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def in_sector(x):
    """the 60-degree sector: pairs (c, d) with d >= 0 and c > d; one of each six associates"""
    return x[1] >= 0 and x[0] > x[1]


def in_primary(x):
    """(1 - w)^k times a number = 1 (mod 3): one of each six associates, closed under x"""
    if x == (0, 0):
        return False
    while True:                          # divide out 1 - w while it divides exactly
        a, b = x                         # x / (1 - w) = x (2 + w) / 3
        u, v = pmul(x, (2, 1))
        if u % 3 or v % 3:
            break
        x = (u // 3, v // 3)
    return x[0] % 3 == 1 and x[1] % 3 == 0


def main_order():
    fig, axs = plt.subplots(1, 3, figsize=(9.4, 3.25))
    plt.subplots_adjust(wspace=0.06, top=0.9)
    TT = []
    R = 2.75
    pts = [(a, b) for a in range(-8, 9) for b in range(-8, 9)]
    inside = [x for x in pts if np.linalg.norm(pair(*x)) <= R + 1e-9]

    # (a) size levels, listed in order
    ax = axs[0]
    blank(ax, R + 0.35, (-R - 0.35, R + 0.35))
    levels = sorted({pnorm(x) for x in inside})
    shade = {0: INK, 1: "#8a6414", 3: "#b8862b", 4: "#d9ab55", 7: "#ebcd8f"}
    for n in (1, 3, 4, 7):
        ax.add_patch(Circle((0, 0), math.sqrt(n), fill=False, ec=tint(shade[n], 0.55), lw=0.8, zorder=1))
    order = sorted(inside, key=lambda x: (pnorm(x), math.atan2(*pair(*x)[::-1]) % (2 * math.pi)))
    for k, x in enumerate(order):
        n = pnorm(x)
        p = pair(*x)
        if n in shade:
            ax.plot(*p, "o", ms=5.5, color=shade[n], zorder=3)
            if n <= 4:
                ax.text(p[0] + 0.13, p[1] + 0.13, str(k), fontsize=6.5, color=INK, zorder=4)
        else:
            ax.plot(*p, "o", ms=2.2, color=LIGHT, zorder=2)
    for n, ang_deg in ((1, 98), (3, 98), (4, 98), (7, 98)):
        t = math.radians(ang_deg)
        r = math.sqrt(n)
    ax.text(0, -R - 0.25, "size levels $N=0,1,3,4,7$ hold $1,6,6,6,12$ numbers:\nlist them level by level",
            fontsize=8.0, ha="center", va="top", linespacing=1.4)
    TT.append((ax, "(a) least norm: a well-order"))

    # (b) a half closed under +
    ax = axs[1]
    blank(ax, R + 0.35, (-R - 0.35, R + 0.35))
    e0, e1 = pair(1, 0), pair(1, 1)
    wedge = np.array([[0, 0], 3.6 * e0, 3.6 * e1])
    ax.add_patch(Polygon(wedge, closed=True, fc=tint(POS, 0.86), ec="none", zorder=0))
    ax.plot([0, 3.2 * e0[0]], [0, 3.2 * e0[1]], color=tint(POS, 0.3), lw=1.0, zorder=1)
    ax.plot([0, 3.2 * e1[0]], [0, 3.2 * e1[1]], color=tint(POS, 0.3), lw=0.8, ls=(0, (3, 2)), zorder=1)
    for x in inside:
        p = pair(*x)
        ax.plot(*p, "o", ms=5 if in_sector(x) else 2.2, color=POS if in_sector(x) else LIGHT, zorder=3)
    z, z2 = (2, 1), pmul((2, 1), (2, 1))
    for v, lab, off in ((z, r"$2+\omega$", (-0.95, -0.5)), (z2, r"$(2+\omega)^2$", (0.15, 0.32))):
        p = pair(*v)
        ax.plot(*p, "o", ms=8, mfc="none", mec=INK, mew=1.2, zorder=5)
        ax.text(p[0] + off[0], p[1] + off[1], lab, fontsize=8.5, zorder=6,
                bbox=dict(fc="white", ec="none", pad=0.5, alpha=0.85))
    ax.annotate("", pair(*z2), pair(*z), arrowprops=dict(arrowstyle="-|>", color=INK, lw=0.9,
                connectionstyle="arc3,rad=0.35", shrinkA=5, shrinkB=5), zorder=4)
    ax.text(0, -R - 0.25, "a 60° sector holds one of each six;\nsums stay inside, products leave",
            fontsize=8.0, ha="center", va="top", linespacing=1.4)
    TT.append((ax, "(b) a half closed under $+$"))

    # (c) a half closed under x
    ax = axs[2]
    blank(ax, R + 0.35, (-R - 0.35, R + 0.35))
    for x in inside:
        p = pair(*x)
        ok = in_primary(x)
        ax.plot(*p, "o", ms=5 if ok else 2.2, color=NEG if ok else LIGHT, zorder=3)
    for v, lab, off, keep in (((1, 0), r"$1$", (0.15, 0.22), True), ((2, 0), r"$1+1$", (0.15, 0.25), False)):
        p = pair(*v)
        ax.plot(*p, "o", ms=8, mfc="none", mec=INK, mew=1.2, zorder=5)
        ax.text(p[0] + off[0], p[1] + off[1], lab, fontsize=8.5, zorder=6,
                bbox=dict(fc="white", ec="none", pad=0.5, alpha=0.85))
    ax.text(0, -R - 0.25, r"$(1-\omega)^k\times$(numbers $\equiv1$ mod 3):" "\none of each six; products stay, sums leave",
            fontsize=8.0, ha="center", va="top", linespacing=1.4)
    TT.append((ax, r"(c) a half closed under $\times$"))

    for ax, t in TT:
        b = ax.get_position()
        fig.text((b.x0 + b.x1) / 2, 0.97, t, ha="center", va="top", fontsize=10.5)
    save(fig, "ff_order")


if __name__ == "__main__":
    main()
    main_order()
