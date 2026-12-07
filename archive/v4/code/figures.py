"""figures.py -- every figure and doodle in 'On Pleccative Numbers' (v2).

python figures.py            -> ../paper/figs/*.pdf and *.png
python figures.py plate      -> only figures whose name contains 'plate'
"""
import math, os, sys, random
from fractions import Fraction as Fr
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, Polygon, FancyBboxPatch, Rectangle
from matplotlib.colors import to_rgb, ListedColormap
import pleccative as P

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "paper", "figs")
os.makedirs(OUT, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 10,
    "axes.linewidth": 0.7, "savefig.bbox": "tight", "savefig.pad_inches": 0.04,
    "axes.spines.top": False, "axes.spines.right": False,
    "xtick.major.width": 0.6, "ytick.major.width": 0.6,
})

# ----------------------------------------------------------------- palette & geometry
from palette import PRINT_RED as POS, PRINT_GREEN as PLC, PRINT_BLUE as NEG, PRINT_INK as INK  # data/palette.toml
GREY, LIGHT, GOLD = "#8a8a8a", "#d9d9d9", "#E8B84A"
COL = [POS, PLC, NEG]                      # index = sign (0:+, 1:|, 2:-)
ANG = [math.radians(30), math.radians(-90), math.radians(150)]
E = np.array([[math.cos(a), math.sin(a)] for a in ANG])     # unit vectors of the arms
LBL = ["+", "|", "|²"]
SIDX = {"+": 0, "|": 1, "-": 2}
LBLm = [r"$+$", r"$|$", r"$|^2$"]
GLY = ["+", "|", "|²"]


def pt(v):
    """colour vector -> plane point"""
    return np.asarray(v, float) @ E


def mix(v, light=0.0):
    v = np.asarray(v, float)
    s = v.sum()
    if s == 0:
        return (0.2, 0.2, 0.2)
    c = sum(w * np.array(to_rgb(COL[i])) for i, w in enumerate(v)) / s
    return tuple(c + (1 - c) * light)


def tint(c, f=0.75):
    c = np.array(to_rgb(c))
    return tuple(c + (1 - c) * f)


def blank(ax, lim, ylim=None):
    ax.set_xlim(-lim, lim)
    ax.set_ylim(*(ylim or (-lim, lim)))
    ax.set_aspect("equal")
    ax.axis("off")


def rays(ax, R, lw=2.2, alpha=1.0, z=2, ticks=0, labels=False, lab_r=None, fs=12):
    for i in range(3):
        ax.plot([0, R * E[i, 0]], [0, R * E[i, 1]], color=COL[i], lw=lw, alpha=alpha,
                solid_capstyle="round", zorder=z)
        for k in range(1, ticks + 1):
            p = k * E[i]
            nrm = np.array([-E[i, 1], E[i, 0]]) * 0.09
            ax.plot([p[0] - nrm[0], p[0] + nrm[0]], [p[1] - nrm[1], p[1] + nrm[1]],
                    color=COL[i], lw=1.0, zorder=z)
        if labels:
            q = (lab_r or R * 1.1) * E[i]
            ax.text(q[0], q[1], LBLm[i], color=COL[i], ha="center", va="center", fontsize=fs)
    ax.plot(0, 0, "o", color=INK, ms=3.5, zorder=z + 1)


def title(ax, s, fs=10.5, pad=4):
    ax.set_title(s, fontsize=fs, pad=pad)


def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".pdf"))
    fig.savefig(os.path.join(OUT, name + ".png"), dpi=150)
    plt.close(fig)
    print("wrote", name)


def lattice(R):
    """reduced colour vectors (a, b, c) with min = 0 inside radius R"""
    out = []
    K = int(math.ceil(R)) + 3
    for x in range(-K, K + 1):
        for y in range(-K, K + 1):
            z = P.Eis(x, y)
            a, b, c = z.colours()
            v = (int(a), int(b), int(c))
            if np.linalg.norm(pt(v)) <= R + 1e-9:
                out.append(v)
    return out


# the eisenstein embedding uses + -> 1, | -> w, - -> w^2 ; our drawing rotates by -120 per step,
# which is the complex conjugate picture: consistent, since only angles matter.

FIGS = {}


def figure(fn):
    FIGS[fn.__name__] = fn
    return fn


# ============================================================================ plate
@figure
def fig_plate():
    fig, axs = plt.subplots(2, 3, figsize=(11.2, 7.6))
    plt.subplots_adjust(wspace=0.08, hspace=0.30)

    # (a) the drawing as Y444
    ax = axs[0, 0]
    blank(ax, 5.6, (-6.2, 5.2))
    for i in range(3):
        ax.plot([0, 4 * E[i, 0]], [0, 4 * E[i, 1]], color=INK, lw=1.1, zorder=1)
        ax.plot([4 * E[i, 0], 5 * E[i, 0]], [4 * E[i, 1], 5 * E[i, 1]], color=INK, lw=0.9, ls=(0, (2, 2)), zorder=1)
        for k in range(1, 6):
            p = k * E[i]
            gold = (i == 0 and k <= 2) or (i == 2 and k <= 1) or (i == 1 and k <= 4)
            if gold and k <= 4:
                ax.add_patch(Circle(p, 0.36, color=GOLD, alpha=0.55, lw=0, zorder=0))
            if k <= 4:
                ax.add_patch(Circle(p, 0.2, color=COL[i], zorder=3))
            else:
                ax.add_patch(Circle(p, 0.2, facecolor="white", edgecolor=COL[i], lw=1.3, zorder=3))
            off = np.array([-E[i, 1], E[i, 0]]) * 0.5 * (1 if i != 1 else -1)
            ax.text(*(p + off), f"{LBL[i]}{k}", fontsize=8, color=COL[i], ha="center", va="center")
    ax.add_patch(Circle((0, 0), 0.36, color=GOLD, alpha=0.55, lw=0, zorder=0))
    ax.add_patch(Circle((0, 0), 0.22, color=INK, zorder=3))
    ax.text(-5.3, -5.15, r"solid: $Y_{444}$, 13 nodes" "\n" r"$+$ spider relation $\Rightarrow (\mathbb{M}\times\mathbb{M}){:}2$"
            "\n" r"gold: $Y_{124}=E_8$" "\n" r"hollow: $Y_{555}$", fontsize=7.5, va="top", linespacing=1.35)
    title(ax, r"(a) the drawing, read as a Coxeter diagram")

    # (b) Model I plane
    ax = axs[0, 1]
    blank(ax, 5.6, (-6.2, 5.2))
    for v in lattice(4.7):
        p = pt(v)
        if sum(v) == 0:
            continue
        ax.plot(*p, "o", ms=3.0, color=mix(v), zorder=3)
    rays(ax, 4.9, lw=1.8, z=2)
    x = pt((0, 1, 1))
    ax.add_patch(Circle(x, 0.32, fill=False, ec=INK, lw=1.0, zorder=4))
    ax.annotate(r"the honest $-1=\langle0,1,1\rangle$", x, xytext=(-5.6, 5.0), fontsize=7.8, ha="left",
                arrowprops=dict(arrowstyle="-", lw=0.6, color=INK))
    ax.text(5.3, -5.15, r"$\mathbb{Z}^3/\mathbb{Z}(1,1,1)\cong\mathbb{Z}[\omega]$" "\n" r"$+1+|1+|^2 1=0$ (colour singlet)",
            fontsize=7.5, ha="right", va="top", linespacing=1.35)
    title(ax, r"(b) the Plane $\mathbb{Z}[\omega]$")

    # (c) Model 0: retraction to the tripod
    ax = axs[0, 2]
    blank(ax, 5.6, (-6.2, 5.2))
    for v in lattice(4.7):
        if sum(v) == 0 or sum(1 for c in v if c) < 2:
            continue
        p = pt(v)
        r = P.retract([Fr(c) for c in v])
        q = pt(P.vec(r))
        ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", lw=0.5, color=tint(mix(v), 0.35),
                                              mutation_scale=5, shrinkA=1.5, shrinkB=1.5), zorder=2)
        ax.plot(*p, "o", ms=2.2, color=tint(mix(v), 0.35), zorder=3)
    rays(ax, 4.9, lw=2.4, z=4)
    ax.text(5.3, -5.15, "each point slides along its\nabsent colour onto the tripod:\n"
            r"$\pi(a,b,c)=(\mathrm{argmax},\ L-M)$", fontsize=7.5, ha="right", va="top", linespacing=1.35)
    title(ax, r"(c) the Arms: snap to the tripod")

    # (d) Model II hyperfield
    ax = axs[1, 0]
    blank(ax, 5.6, (-6.2, 5.2))
    rays(ax, 4.6, lw=1.6, z=2, ticks=4)
    ax.plot([0, 1.5 * E[0, 0]], [0, 1.5 * E[0, 1]], color=GOLD, lw=9, alpha=0.5, solid_capstyle="round", zorder=1)
    for i in (1, 2):
        ax.plot([0, 1.5 * E[i, 0]], [0, 1.5 * E[i, 1]], color=GOLD, lw=9, alpha=0.5, solid_capstyle="round", zorder=1)
    ax.plot(*(1.5 * E[0]), "o", mfc="white", mec=POS, ms=6, zorder=5)
    ax.text(*(1.5 * E[0] + np.array([0.25, -0.55])), r"$(+1.5)\boxplus(+1.5)$" "\n" r"$=\{0\}\cup\{|y|<1.5\}$",
            fontsize=7.5, va="top")
    a, b, c = 3 * E[0], 3 * E[1], 3 * E[2]
    for p, i in ((a, 0), (b, 1), (c, 2)):
        ax.plot(*p, "o", color=COL[i], ms=6, zorder=5)
    ax.annotate("", c, a, arrowprops=dict(arrowstyle="-|>", lw=0.9, color=INK, connectionstyle="arc3,rad=0.25"))
    ax.annotate("", c, b, arrowprops=dict(arrowstyle="-|>", lw=0.9, color=INK, connectionstyle="arc3,rad=-0.35"))
    ax.text(-0.2, 3.2, r"$(+3)\boxplus(|3)=|^2 3$", fontsize=8, ha="center")
    ax.text(-5.3, -5.15, r"$|x|>|y|\Rightarrow x\boxplus y=\{x\}$" "\n" r"$\mathbb{F}_4((t^{\mathbb{R}}))/(1+\mathfrak{m})$",
            fontsize=7.5, va="top", linespacing=1.35)
    title(ax, r"(d) the tripod hyperfield")

    # (e) Model III: six rays
    ax = axs[1, 1]
    blank(ax, 5.6, (-6.2, 5.2))
    for i in range(3):
        ax.plot([0, 3.6 * E[i, 0]], [0, 3.6 * E[i, 1]], color=COL[i], lw=2.4, solid_capstyle="round")
        ax.plot([0, -3.6 * E[i, 0]], [0, -3.6 * E[i, 1]], color=COL[i], lw=1.8, ls=(0, (3, 2)))
        ax.plot(*(3.6 * E[i]), "o", color=COL[i], ms=6)
        ax.plot(*(-3.6 * E[i]), "o", mfc="white", mec=COL[i], ms=6, mew=1.4)
        lab = [r"$a\,t^{3j}$", r"$a\,t^{3j+1}$", r"$a\,t^{3j+2}$"][i]
        ax.text(*(4.45 * E[i]), lab, fontsize=8.5, ha="center", va="center", color=COL[i])
        ax.text(*(-4.55 * E[i]), "$-$" + lab, fontsize=8.5, ha="center", va="center", color=COL[i])
    hexa = np.array([3.6 * np.array([math.cos(math.radians(30 + 60 * k)), math.sin(math.radians(30 + 60 * k))]) for k in range(7)])
    ax.plot(hexa[:, 0], hexa[:, 1], color=LIGHT, lw=0.8, zorder=0)
    ax.add_patch(Circle((0, 0), 0.42, fc="white", ec=INK, lw=0.8, zorder=4))
    ax.text(0, 0, r"$\sigma$", ha="center", va="center", fontsize=10, zorder=5)
    ax.text(-5.3, -5.15, r"$\sigma(a t^k+\cdots)=\mathrm{sgn}(a)\,\omega^k\in\mu_6$" "\n" r"solid: $a>0$; dashed: its negative",
            fontsize=7.5, va="top", linespacing=1.35)
    title(ax, r"(e) six arms on $\mathbb{R}((t))$")

    # (f) the colour vector and its collapses
    ax = axs[1, 2]
    ax.set_xlim(-0.6, 6.4)
    ax.set_ylim(-1.9, 7.4)
    ax.axis("off")
    v = [4.6, 1.6, 3.2]
    xs = [0.6, 1.6, 2.6]
    for x, h, i in zip(xs, v, range(3)):
        ax.add_patch(Rectangle((x - 0.32, 0), 0.64, h, color=tint(COL[i], 0.45), lw=0))
        ax.add_patch(Rectangle((x - 0.32, 0), 0.64, h, fill=False, ec=COL[i], lw=1.0))
        ax.text(x, -0.35, LBLm[i], color=COL[i], ha="center", va="top", fontsize=12)
    S, M = min(v), sorted(v)[1]
    ax.plot([0.1, 3.2], [S, S], color=INK, lw=0.8, ls=(0, (3, 2)))
    ax.plot([0.1, 3.2], [M, M], color=INK, lw=0.8, ls=(0, (1, 1.5)))
    ax.text(3.35, S, r"min $S$", va="center", fontsize=8)
    ax.text(3.35, M, r"middle $M$", va="center", fontsize=8)
    ax.text(3.35, 7.0, "colour vector $(a,b,c)$", fontsize=8.5, va="top")
    ax.text(3.35, 6.3, r"subtract smallest: the Plane" "\n" r"subtract middle: the Arms" "\n" r"keep biggest: hyperfield", fontsize=8, va="top",
            linespacing=1.5)
    ax.text(-0.5, -1.05, r"$(a,b,c)\sim(a,b,c)+k(1,1,1)$:" "\n"
            "equal amounts of all three colours vanish",
            fontsize=7.5, va="top")
    title(ax, r"(f) one recipe, three readings")
    save(fig, "fig_plate")


# ============================================================================ sign tables
def sign_table(ax, op, ttl, labels=(0, 1, 2), with_zero=False):
    rows = ([None] if with_zero else []) + list(labels)
    n = len(rows)
    for r, x in enumerate(rows):
        for c, y in enumerate(rows):
            v = op(x, y)
            fc = "#ececec" if v is None else tint(COL[v], 0.72)
            ax.add_patch(Rectangle((c, n - 1 - r), 0.94, 0.94, color=fc, lw=0))
            ax.text(c + 0.47, n - 1 - r + 0.47, "0" if v is None else GLY[v], ha="center", va="center",
                    fontsize=15, fontweight="bold", fontfamily="DejaVu Sans", color=INK if v is None else COL[v])
    for k, x in enumerate(rows):
        s = "0" if x is None else GLY[x]
        col = INK if x is None else COL[x]
        kw = dict(ha="center", va="center", fontsize=13, color=col, fontweight="bold", fontfamily="DejaVu Sans")
        ax.text(k + 0.47, n + 0.3, s, **kw)
        ax.text(-0.35, n - 1 - k + 0.47, s, **kw)
    ax.set_xlim(-0.6, n)
    ax.set_ylim(-0.1, n + 0.6)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(ttl, fontsize=9.5, pad=2)


@figure
def fig_tables():
    fig, axs = plt.subplots(1, 4, figsize=(11.5, 3.1), gridspec_kw=dict(width_ratios=[3.6, 3.6, 3.6, 4.6]))
    plt.subplots_adjust(wspace=0.25)
    order = (0, 2, 1)       # display order + - |  as in the thread
    sign_table(axs[0], P.table_thread, "(i) the thread: $x\\circ y=2-x-y$\nno unit", order)
    sign_table(axs[1], P.table_common, "(ii) Common Multiplication\nunit, not associative", order)
    sign_table(axs[2], P.table_mu3, "(iii) Ring Multiplication $\\mu_3$\na group", order)

    def f4(x, y):
        if x is None:
            return y
        if y is None:
            return x
        if x == y:
            return None
        return 3 - x - y
    sign_table(axs[3], f4, "(iv) addition in $\\mathbb{F}_4=\\{0\\}\\cup\\mu_3$\nlike cancels like", order, with_zero=True)
    save(fig, "fig_tables")


# ============================================================================ Model 0 detail
def dY(x, y):
    if x[1] == 0 or y[1] == 0 or x[0] == y[0]:
        return abs(float(x[1] - y[1])) if (x[1] == 0 or y[1] == 0 or x[0] == y[0]) and not (x[1] and y[1] and x[0] != y[0]) else 0
    return float(x[1] + y[1])


def tripod_dist(x, y):
    if x[1] == 0:
        return float(y[1])
    if y[1] == 0:
        return float(x[1])
    if x[0] == y[0]:
        return abs(float(x[1] - y[1]))
    return float(x[1] + y[1])


@figure
def fig_model0():
    fig = plt.figure(figsize=(11.4, 3.9))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.25, 1.05], wspace=0.18)

    # (a) the three lines
    ax = fig.add_subplot(gs[0])
    ax.set_xlim(-3.3, 3.3)
    ax.set_ylim(-3.6, 3.0)
    ax.axis("off")
    ax.set_aspect("equal")
    c0 = np.array([0, 1.55])
    for i in range(3):
        ax.plot([c0[0], c0[0] + 1.3 * E[i, 0]], [c0[1], c0[1] + 1.3 * E[i, 1]], color=COL[i], lw=2.4,
                solid_capstyle="round")
    ax.plot(*c0, "o", color=INK, ms=3)
    for k, (s1, s2, ex) in enumerate([(2, 0, r"$+4\oplus-5=-1$"), (0, 1, r"$+4\oplus|5=|1$"), (1, 2, r"$|2\oplus-7=-5$")]):
        y = -0.35 - 1.05 * k
        ax.plot([-2.6, 0], [y, y], color=COL[s1], lw=2.2, solid_capstyle="round")
        ax.plot([0, 2.6], [y, y], color=COL[s2], lw=2.2, solid_capstyle="round")
        ax.plot(0, y, "o", color=INK, ms=3)
        for t in (-2, -1, 1, 2):
            ax.plot([t * 1.0, t * 1.0], [y - 0.07, y + 0.07], color=COL[s1] if t < 0 else COL[s2], lw=0.9)
        ax.text(-2.85, y, GLY[s1], color=COL[s1], ha="center", va="center", fontsize=11, fontweight="bold",
                fontfamily="DejaVu Sans")
        ax.text(2.85, y, GLY[s2], color=COL[s2], ha="center", va="center", fontsize=11, fontweight="bold",
                fontfamily="DejaVu Sans")
        ax.text(0, y + 0.3, ex, ha="center", va="bottom", fontsize=8)
    title(ax, "(a) three real lines, glued in pairs")

    # (b) bracketing trees
    ax = fig.add_subplot(gs[1])
    ax.set_xlim(0, 12)
    ax.set_ylim(-1.2, 6.0)
    ax.set_aspect("equal")
    ax.axis("off")

    def node(x, y, s, c, r=0.42):
        ax.add_patch(Circle((x, y), r, fc="white", ec=c, lw=1.4, zorder=3))
        ax.text(x, y, s, ha="center", va="center", fontsize=8.5, color=c, zorder=4)

    def edge(a, b):
        ax.plot([a[0], b[0]], [a[1], b[1]], color=GREY, lw=0.9, zorder=1)

    def tree(x0, left_first, res_mid, res_top, cmid, ctop, cap):
        L = [(x0, 1.0), (x0 + 1.1, 1.0), (x0 + 2.2, 1.0)]
        labs = [("+1", POS), ("|²1", NEG), ("|1", PLC)]
        for (x, y), (s, c) in zip(L, labs):
            node(x, y, s, c)
        if left_first:
            m = (x0 + 0.55, 2.6)
            edge(L[0], m); edge(L[1], m)
            t = (x0 + 1.4, 4.2)
            edge(m, t); edge(L[2], t)
        else:
            m = (x0 + 1.65, 2.6)
            edge(L[1], m); edge(L[2], m)
            t = (x0 + 0.8, 4.2)
            edge(m, t); edge(L[0], t)
        node(*m, res_mid, cmid)
        node(*t, res_top, ctop, r=0.48)
        ax.text(t[0], 5.15, cap, ha="center", fontsize=8.5)

    tree(0.6, True, "0", "|1", INK, PLC, r"$(+1\oplus|^2 1)\oplus|1$")
    tree(4.6, False, "0", "+1", INK, POS, r"$+1\oplus(|^2 1\oplus|1)$")
    # total
    for k, (s, c) in enumerate([("+1", POS), ("|²1", NEG), ("|1", PLC)]):
        node(8.9 + 1.1 * k, 1.0, s, c)
        edge((8.9 + 1.1 * k, 1.0), (10.0, 4.2))
    node(10.0, 4.2, "0", INK, r=0.48)
    ax.text(10.0, 5.15, r"$\pi(1,1,1)$: total", ha="center", fontsize=8.5)
    ax.text(6.0, -1.0, "three different answers:\nwith three colours, no bracketing ever equals the total",
            ha="center", va="bottom", fontsize=7.6, linespacing=1.3)
    title(ax, "(b) the price: associativity")

    # (c) associator map
    ax = fig.add_subplot(gs[2])
    N = 241
    A = np.linspace(0, 3, N)
    B = np.linspace(0, 3, N)
    Z = np.zeros((N, N))
    z = (2, Fr(1))
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            x = P.norm0((0, Fr(a).limit_denominator(80)))
            y = P.norm0((1, Fr(b).limit_denominator(80)))
            l = P.oplus(P.oplus(x, y), z)
            r = P.oplus(x, P.oplus(y, z))
            Z[j, i] = tripod_dist(l, r)
    im = ax.imshow(Z, origin="lower", extent=[0, 3, 0, 3], cmap="Greys", vmin=0, vmax=3, aspect="equal")
    ax.contour(A, B, Z, levels=[1e-9], colors=[GOLD], linewidths=1.2)
    ax.text(0.25, 2.6, "associative\n" r"($b\geq a+1$)", fontsize=8, color="#6b5520")
    ax.set_xlabel(r"$a$ in $+a$", fontsize=9)
    ax.set_ylabel(r"$b$ in $|b$", fontsize=9)
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label(r"$d_{\mathrm{Y}}$(left, right)", fontsize=8.5)
    cb.ax.tick_params(labelsize=7.5)
    ax.tick_params(labelsize=7.5)
    title(ax, r"(c) associator for $+a,\ |b,\ |^2 1$")
    save(fig, "fig_model0")


# ============================================================================ orderings
@figure
def fig_order():
    fig, axs = plt.subplots(1, 2, figsize=(10.4, 4.3))
    plt.subplots_adjust(wspace=0.08)
    # (a) level lines of p_+
    ax = axs[0]
    blank(ax, 4.4, (-4.2, 3.4))
    for k in np.arange(-4, 4.01, 0.5):
        d = E[0]
        n = np.array([-d[1], d[0]])
        p0 = k * d
        seg = np.array([p0 - 6 * n, p0 + 6 * n])
        ax.plot(seg[:, 0], seg[:, 1], color=tint(POS, 0.8 if k % 1 else 0.55), lw=0.5 if k % 1 else 0.8, zorder=0)
    ax.plot([-4.4 * E[0, 0], 0], [-4.4 * E[0, 1], 0], color=POS, lw=0.8, ls=(0, (4, 3)), alpha=0.7, zorder=2)
    rays(ax, 3.6, lw=2.4, z=3, labels=True)
    for (s, r) in [("-", 2), ("-", 6 / 2), ("|", 1), ("-", 1)]:
        pass
    pts = [("-", 1, r"$|^2 1$"), ("|", 1, r"$|1$"), ("-", 3, r"$|^2 3$")]
    for s, r, lab in pts:
        i = SIDX[s]
        p = r * E[i]
        ax.plot(*p, "o", color=COL[i], ms=6, zorder=5)
        foot = np.dot(p, E[0]) * E[0]
        ax.plot([p[0], foot[0]], [p[1], foot[1]], color=GREY, lw=0.7, ls=(0, (2, 2)), zorder=4)
        ax.text(*(p + np.array([0.15, 0.32])), lab, fontsize=9, color=COL[i])
    ax.text(4.5, 3.7, r"level lines of $p_+(x)=\langle e_+,x\rangle$" "\n"
            r"$|^2 1=_+|1$ (both $-\frac{1}{2}$)" "\n" r"$|^2 1>_+|^2 3$", fontsize=8, va="top", ha="right",
            linespacing=1.4, bbox=dict(fc="white", ec="none", pad=1.5), zorder=6)
    ax.set_xlim(-4.6, 4.6)
    ax.set_ylim(-4.6, 3.8)
    title(ax, r"(a) the $+$-direction order $\leq_+$")

    # (b) the thread's comparisons on all three scores
    ax = axs[1]
    items = [("-", 2), ("-", 6), ("|", 2), ("|", 6), ("+", 2), ("+", 6)]
    xs = np.arange(len(items))
    w = 0.26
    for k in range(3):
        vals = [float(P.score(k, P.T(s, r))) for s, r in items]
        ax.bar(xs + (k - 1) * w, vals, w * 0.92, color=tint(COL[k], 0.25), edgecolor=COL[k], lw=0.6,
               label=[r"$p_+$", r"$p_|$", r"$p_{|^2}$"][k])
    ax.axhline(0, color=INK, lw=0.6)
    ax.set_xticks(xs)
    ax.set_xticklabels([{"+": f"$+{r}$", "|": f"$|{r}$", "-": f"$|^2{r}$"}[s] for s, r in items], fontsize=10)
    for t, (s, _) in zip(ax.get_xticklabels(), items):
        t.set_color(COL[SIDX[s]])
    ax.set_ylabel("score", fontsize=9)
    ax.legend(frameon=False, fontsize=8.5, ncol=3, loc="upper left")
    ax.tick_params(labelsize=8)
    ax.set_ylim(-3.4, 7)
    title(ax, r"(b) the scores $p_+,p_|,p_{|^2}$ (they sum to $0$)")
    save(fig, "fig_order")


# ============================================================================ Model I
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def eis_prime(v):
    z = P.Eis(v[0], 0) + P.W * P.Eis(v[1]) + P.W * P.W * P.Eis(v[2])
    N = int(z.norm())
    if is_prime(N):
        return True
    r = int(round(N ** .5))
    return r * r == N and is_prime(r) and r % 3 == 2 and sum(1 for c in v if c) == 1


@figure
def fig_modelI():
    fig, axs = plt.subplots(1, 2, figsize=(10.6, 6.0))
    plt.subplots_adjust(wspace=0.05)
    R = 6.2
    ax = axs[0]
    blank(ax, R + 0.4, (-R - 2.6, R + 0.4))
    for v in lattice(R):
        if sum(v) == 0:
            continue
        p = pt(v)
        tri = sum(v) % 3 == 0
        if tri:
            ax.plot(*p, "o", ms=4.0, color=mix(v), zorder=3)
        else:
            ax.plot(*p, "o", ms=3.6, mfc="white", mec=mix(v), mew=0.8, zorder=3)
    rays(ax, R, lw=1.6, z=2, labels=True, lab_r=R + 0.45)
    tri = np.array([E[0], E[1], E[2], E[0]])
    ax.plot(tri[:, 0], tri[:, 1], color=INK, lw=0.7, ls=(0, (1, 1.5)))
    ax.text(-R, -R - 0.5, "filled: triality $a+b+c\\equiv0$ (mod 3)\n= multiples of $\\sqrt{-3}$  (colour-neutral)\n"
            "hollow: net colour, confined", fontsize=8, va="top", linespacing=1.4)
    title(ax, "(a) triality: what can be seen alone")

    ax = axs[1]
    blank(ax, R + 0.4, (-R - 2.6, R + 0.4))
    for v in lattice(R):
        if sum(v) == 0:
            continue
        p = pt(v)
        if eis_prime(v):
            on = sum(1 for c in v if c) == 1
            ax.plot(*p, "o", ms=7.5 if on else 4.6, color=mix(v), mec=INK if on else "none", mew=1.1, zorder=4)
        else:
            ax.plot(*p, "o", ms=1.6, color=LIGHT, zorder=2)
    rays(ax, R, lw=1.2, alpha=0.5, z=1, labels=True, lab_r=R + 0.45)
    ax.text(-R, -R - 0.5, "Eisenstein primes, coloured by colour content\n"
            "ringed: primes on the tripod, magnitude $p\\equiv2$ (mod 3)\n"
            r"$+7=\langle3,1,0\rangle\langle3,0,1\rangle$,   $+3=\langle2,1,0\rangle\langle2,0,1\rangle$", fontsize=8, va="top", linespacing=1.4)
    title(ax, "(b) pleccative primes")
    save(fig, "fig_modelI")


# ============================================================================ hyperfields
@figure
def fig_hyper():
    fig, axs = plt.subplots(1, 2, figsize=(11, 3.7), gridspec_kw=dict(width_ratios=[1, 1.35]))
    plt.subplots_adjust(wspace=0.28)
    ax = axs[0]
    lab = [2, 5, 9, 22, 43]
    iso = [2, 5, 7, 16, 16]
    lit = 277
    xs = np.arange(1, 7)
    ax.bar(xs[:5] - 0.2, lab, 0.38, color=tint(NEG, 0.55), label="labelled (ours)")
    ax.bar(xs[:5] + 0.2, iso, 0.38, color=NEG, label="up to isomorphism (ours)")
    ax.bar([6.2], [lit], 0.38, color="white", edgecolor=NEG, hatch="////", lw=0.8, label="literature [MM25]")
    for x, v in zip(xs[:5] - 0.2, lab):
        ax.text(x, v * 1.12, str(v), ha="center", fontsize=7.5)
    for x, v in zip(xs[:5] + 0.2, iso):
        ax.text(x, v * 1.12, str(v), ha="center", fontsize=7.5)
    ax.text(6.2, lit * 1.12, str(lit), ha="center", fontsize=7.5)
    ax.set_yscale("log")
    ax.set_ylim(1, 1500)
    ax.set_xticks(xs)
    ax.set_xticklabels([f"$\\mu_{n}$" for n in xs])
    ax.set_ylabel("hyperfields $H$ with $H^\\times\\cong\\mu_n$", fontsize=9)
    ax.legend(frameon=False, fontsize=7.5, loc="upper left")
    ax.tick_params(labelsize=8)
    title(ax, "(a) exhaustive search, matching Baker–Jin, Liu, Ameri et al.", fs=9.5)

    ax = axs[1]
    qs = [4, 7, 13, 16] + [p for p in range(19, 257) if p % 3 == 1 and is_prime(p)] + [64, 256]
    typ = {4: 0, 7: 1, 13: 4, 16: 4}
    for q in qs:
        t = typ.get(q, 6)
        ax.plot(q, t, "o", color=PLC, ms=5, zorder=3)
    for q, t in typ.items():
        ax.text(q * 1.06, t + 0.25, f"$\\mathbb{{F}}_{{{q}}}$", fontsize=8)
    ax.text(19 * 1.06, 6 - 0.55, "$\\mathbb{F}_{19}$", fontsize=8)
    for t, why in [(2, "no field at all"), (3, "no field at all"), (5, "infinite fields only (e.g. $\\mathbb{Q}_p$)")]:
        ax.axhspan(t - 0.3, t + 0.3, color=tint(GOLD, 0.6), lw=0, zorder=0)
        ax.text(4.6, t, why, fontsize=8, va="center", color="#6b5520")
    ax.set_xscale("log")
    ax.set_yticks(range(7))
    ax.set_yticklabels([f"#{k}" for k in range(7)])
    ax.set_xlabel("$q\\equiv1$ (mod 3)", fontsize=9)
    ax.set_ylabel(r"type of $\mathbb{F}_q/(\mathbb{F}_q^\times)^3$", fontsize=9)
    ax.set_ylim(-0.6, 6.7)
    ax.tick_params(labelsize=8)
    title(ax, "(b) which of the seven come from fields (Baker–Jin)", fs=9.5)
    save(fig, "fig_hyper")


# ============================================================================ spider walk
@figure
def fig_spider():
    rng = np.random.default_rng(11)
    fig = plt.figure(figsize=(11, 4.0))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.25, 1.15], wspace=0.25)
    # one walk
    Tn = 4000
    d, arm = 0, 0
    D, A = [0], [0]
    for t in range(Tn):
        if d == 0:
            arm = rng.integers(0, 3)
            d = 1
        else:
            d += rng.choice([-1, 1])
        D.append(d)
        A.append(arm)
    D, A = np.array(D), np.array(A)
    # find a lopsided seed-free example: keep as is
    ax = fig.add_subplot(gs[0])
    R = D.max() * 1.08
    blank(ax, R, (-R, R * 0.62))
    rays(ax, R, lw=0.8, alpha=0.35, z=1)
    for i in range(3):
        m = A == i
        dd = D[m]
        if len(dd) == 0:
            continue
        lo, hi = dd.min(), dd.max()
        ax.plot([lo * E[i, 0], hi * E[i, 0]], [lo * E[i, 1], hi * E[i, 1]], color=COL[i], lw=5, alpha=0.75,
                solid_capstyle="butt")
        frac = m.mean()
        q = (hi + R * 0.12) * E[i] if hi > 0 else R * 0.4 * E[i]
        ax.text(*(R * 0.75 * E[i] + np.array([0.0, R * 0.1 if i != 1 else 0]) + (np.array([R * 0.12, 0]) if i == 1 else 0)),
                f"{100 * frac:.0f}%", color=COL[i], fontsize=8.5, ha="left")
    title(ax, "(a) where one walker went", fs=9.5)

    ax = fig.add_subplot(gs[1])
    t = np.arange(len(D))
    for i in range(3):
        m = A == i
        ax.scatter(t[m], D[m], s=0.6, color=COL[i], lw=0, rasterized=True)
    ax.set_xlabel("step", fontsize=9)
    ax.set_ylabel("distance from 0 (on the current arm)", fontsize=8.5)
    ax.tick_params(labelsize=8)
    title(ax, "(b) the same walk in time", fs=9.5)

    ax = fig.add_subplot(gs[2])
    n, Tl = 4000, 20000
    frac = []
    for _ in range(n):
        st = rng.choice([-1, 1], size=Tl)
        dd = np.abs(np.cumsum(st))
        zero = np.r_[True, dd[:-1] == 0]
        exc = np.cumsum(zero)
        arms = rng.integers(0, 3, size=exc[-1] + 1)[exc]
        frac.append(np.mean((arms == 1) & (dd > 0)))
    ax.hist(frac, bins=40, density=True, color=tint(PLC, 0.6), lw=0)
    x = np.linspace(0.002, 0.998, 600)
    f = (2 / np.pi) / (np.sqrt(x * (1 - x)) * (1 + 3 * x))
    ax.plot(x, f, color=PLC, lw=1.6, label=r"Lamperti, $\alpha=\frac{1}{2}$, $p=\frac{1}{3}$")
    ax.set_ylim(0, 6)
    ax.set_xlabel("fraction of time on the pleccative arm", fontsize=9)
    ax.set_ylabel("density", fontsize=9)
    ax.legend(frameon=False, fontsize=8)
    ax.tick_params(labelsize=8)
    title(ax, f"(c) {n} walks of {Tl} steps (mean {np.mean(frac):.3f})", fs=9.5)
    save(fig, "fig_spider")


# ============================================================================ Coxeter
@figure
def fig_coxeter():
    fig, ax = plt.subplots(figsize=(7.2, 3.9))
    pts = []
    for p in range(1, 9):
        for q in range(p, 9):
            for r in range(q, 9):
                nodes = 1 + p + q + r
                A = np.zeros((nodes, nodes))
                idx = 1
                for arm in (p, q, r):
                    prev = 0
                    for _ in range(arm):
                        A[prev, idx] = A[idx, prev] = 1
                        prev, idx = idx, idx + 1
                lam = np.linalg.eigvalsh(2 * np.eye(nodes) - A).min()
                s = 1 / (p + 1) + 1 / (q + 1) + 1 / (r + 1)
                pts.append((p, q, r, s, lam))
    for p, q, r, s, lam in pts:
        c = PLC if lam > 1e-9 else (POS if abs(lam) < 1e-9 else NEG)
        ax.plot(s, lam, "o", ms=3.6, color=c, mec="white", mew=0.3)
    ax.axhline(0, color=GREY, lw=0.6)
    ax.axvline(1, color=GREY, lw=0.6)
    look = {(1, 1, 1): r"$D_4$", (1, 2, 2): r"$E_6$", (1, 2, 3): r"$E_7$", (1, 2, 4): r"$E_8$",
            (4, 4, 4): r"$Y_{444}$", (5, 5, 5): r"$Y_{555}$"}
    offs = {(1, 1, 1): (-0.06, -0.025), (1, 2, 2): (0.012, 0.004), (1, 2, 3): (0.012, 0.004), (1, 2, 4): (0.012, -0.012),
            (4, 4, 4): (0.0, -0.03), (5, 5, 5): (-0.01, -0.03)}
    for p, q, r, s, lam in pts:
        if (p, q, r) in look:
            dx, dy = offs[(p, q, r)]
            ax.annotate(look[(p, q, r)], (s, lam), (s + dx, lam + dy), fontsize=8.5,
                        arrowprops=dict(arrowstyle="-", lw=0.5, color=GREY))
    ax.annotate(r"$\tilde E_6=Y_{222}$, $\tilde E_7=Y_{133}$, $\tilde E_8=Y_{125}$", (1, 0), (0.62, 0.07), fontsize=8.5,
                arrowprops=dict(arrowstyle="-", lw=0.5, color=GREY))
    ax.set_xlabel(r"$\frac{1}{p+1}+\frac{1}{q+1}+\frac{1}{r+1}$", fontsize=10)
    ax.set_ylabel(r"least eigenvalue of $2I-A(Y_{pqr})$", fontsize=9)
    ax.plot([], [], "o", color=PLC, label="finite")
    ax.plot([], [], "o", color=POS, label="affine")
    ax.plot([], [], "o", color=NEG, label="hyperbolic / indefinite")
    ax.legend(frameon=False, fontsize=8, loc="lower right")
    ax.tick_params(labelsize=8)
    title(ax, r"Every truncation $Y_{pqr}$ of the pleccative line, $1\leq p\leq q\leq r\leq 8$", fs=10)
    save(fig, "fig_coxeter")


# ============================================================================ doodles
def doodle(w=2.4, h=2.2):
    fig, ax = plt.subplots(figsize=(w, h))
    return fig, ax


def wobble(xy, amp=0.025, seed=0):
    rng = np.random.default_rng(seed)
    xy = np.asarray(xy, float)
    t = np.linspace(0, 1, 40)
    pts = []
    for a, b in zip(xy[:-1], xy[1:]):
        seg = a + np.outer(t, b - a)
        n = np.array([-(b - a)[1], (b - a)[0]])
        n = n / (np.linalg.norm(n) + 1e-12)
        seg += np.outer(np.sin(t * math.pi * rng.uniform(1, 3)) * rng.uniform(-amp, amp), n)
        pts.append(seg)
    return np.vstack(pts)


@figure
def doodle_units():
    fig, ax = doodle(2.4, 2.4)
    blank(ax, 1.55)
    for k in range(6):
        a = math.radians(30 + 60 * k)
        p = np.array([math.cos(a), math.sin(a)])
        if k % 2 == 0:
            i = [0, 2, 1][k // 2]          # 30 deg +, 150 deg -, 270 deg |
            c = COL[i]
            ax.plot([0, p[0]], [0, p[1]], color=c, lw=1.6)
            ax.plot(*p, "o", color=c, ms=7)
        else:
            v = [(0, 1, 1), (1, 1, 0), (1, 0, 1)]
            c = mix([[1, 0, 1], [0, 1, 1], [1, 1, 0]][(k - 1) // 2])   # opposite of |, +, -
            ax.plot([0, p[0]], [0, p[1]], color=c, lw=1.0, ls=(0, (2, 2)))
            ax.plot(*p, "o", mfc="white", mec=c, mew=1.6, ms=7)
    hexa = np.array([[math.cos(math.radians(30 + 60 * k)), math.sin(math.radians(30 + 60 * k))] for k in range(7)])
    ax.plot(*wobble(hexa, 0.02).T, color=GREY, lw=0.6)
    ax.text(0, -1.48, "six units; hollow = two-coloured", ha="center", fontsize=7)
    save(fig, "doodle_units")


@figure
def doodle_balls():
    fig, ax = doodle(2.4, 2.5)
    blank(ax, 3.4, (-3.6, 2.6))
    for n in (1, 2, 3):
        tri = np.array([n * E[0], n * E[1], n * E[2], n * E[0]])
        ax.plot(*wobble(tri, 0.012, n).T, color=GREY, lw=0.8)
    rays(ax, 3.2, lw=1.2, alpha=0.6, z=1)
    ax.plot(*E[0], "o", color=POS, ms=6, zorder=5)
    q = pt((0, 1, 1))
    ax.plot(*q, "o", color=mix((0, 1, 1)), ms=6, zorder=5)
    ax.text(*(E[0] + np.array([0.55, -0.1])), r"$\|{+1}\|=1$", fontsize=7.5, color=POS)
    ax.text(*(q + np.array([-0.3, -0.45])), r"$\|{-(+1)}\|=2$", fontsize=7.5, color=mix((0, 1, 1)), ha="right")
    ax.text(0, -3.55, "balls of the colour norm are triangles", ha="center", fontsize=7)
    save(fig, "doodle_balls")


@figure
def doodle_hadrons():
    fig, axs = plt.subplots(1, 2, figsize=(3.6, 1.9))
    for ax in axs:
        blank(ax, 1.25)
        circ = np.array([[1.05 * math.cos(t), 1.05 * math.sin(t)] for t in np.linspace(0, 2 * math.pi, 60)])
        ax.plot(*wobble(circ, 0.02).T, color=GREY, lw=0.7, ls=(0, (3, 2)))
    ax = axs[0]
    pts3 = [0.48 * E[0], 0.48 * E[1], 0.48 * E[2]]
    for a in range(3):
        b = (a + 1) % 3
        ax.plot([pts3[a][0], pts3[b][0]], [pts3[a][1], pts3[b][1]], color=GREY, lw=1.0)
    for i in range(3):
        ax.plot(*pts3[i], "o", color=COL[i], ms=10)
    ax.text(0, -1.38, r"baryon $+1\,|1\,-1=0$", ha="center", fontsize=7)
    ax = axs[1]
    a, b = np.array([-0.4, 0]), np.array([0.4, 0])
    ax.plot([a[0], b[0]], [a[1], b[1]], color=GREY, lw=1.0)
    ax.plot(*a, "o", color=POS, ms=10)
    ax.plot(*b, "o", color=mix((0, 1, 1)), ms=10)
    ax.text(0, -1.38, r"meson $(+1)+(|1\,-1)$", ha="center", fontsize=7)
    save(fig, "doodle_hadrons")


@figure
def doodle_spider():
    fig, ax = doodle(2.3, 2.3)
    blank(ax, 1.6, (-2.15, 1.2))
    rays(ax, 1.45, lw=1.6, z=1)
    body = np.array([0.0, 0.06])
    ax.add_patch(Circle(body, 0.17, color=INK, zorder=5))
    ax.add_patch(Circle(body + [0, 0.22], 0.09, color=INK, zorder=5))
    for side in (-1, 1):
        for k, a in enumerate((20, 40, 60, 80)):
            ang = math.radians(a)
            knee = body + np.array([side * 0.33 * math.cos(ang - 0.6), 0.18 - 0.1 * k])
            foot = knee + np.array([side * 0.18, -0.22])
            ax.plot([body[0], knee[0], foot[0]], [body[1], knee[1], foot[1]], color=INK, lw=0.9, zorder=4)
    ax.text(0, -2.12, "Walsh's spider and Conway's\nspider share one Y", ha="center", fontsize=7, va="bottom")
    save(fig, "doodle_spider")


@figure
def doodle_inverses():
    fig, ax = doodle(2.5, 2.2)
    blank(ax, 1.9, (-1.8, 1.3))
    rays(ax, 1.6, lw=1.4, alpha=0.5, z=1)
    p, m, l = 1.1 * E[0], 1.1 * E[2], 1.1 * E[1]
    for q, c in ((p, POS), (m, NEG), (l, PLC)):
        ax.plot(*q, "o", color=c, ms=8, zorder=4)
    ax.annotate("", m, p, arrowprops=dict(arrowstyle="<->", lw=0.8, color=GREY, connectionstyle="arc3,rad=0.35"))
    ax.annotate("", l, p, arrowprops=dict(arrowstyle="<->", lw=0.8, color=GREY, connectionstyle="arc3,rad=-0.35"))
    ax.text(0.05, 1.05, r"$+1\oplus|^2 1=0$", fontsize=7.5, ha="center")
    ax.text(1.25, -0.95, r"$+1\oplus|1=0$", fontsize=7.5, ha="center")
    ax.text(0, -1.78, "one number, two antinumbers", ha="center", fontsize=7)
    save(fig, "doodle_inverses")


@figure
def doodle_klein():
    fig, ax = doodle(2.5, 2.2)
    blank(ax, 1.7, (-1.5, 1.35))
    dirs = [(0, POS, r"$+t^{2k}$", "-"), (90, POS, r"$+t^{2k+1}$", (0, (2, 2))),
            (180, NEG, r"$-t^{2k}$", "-"), (270, NEG, r"$-t^{2k+1}$", (0, (2, 2)))]
    for a, c, lab, ls in dirs:
        v = np.array([math.cos(math.radians(a)), math.sin(math.radians(a))])
        ax.plot([0, v[0]], [0, v[1]], color=c, lw=1.6, ls=ls)
        ax.text(*(1.3 * v + (np.array([0, 0.08]) if a in (0, 180) else 0)), lab, fontsize=7.5, ha="center", va="center", color=c)
    ax.plot(0, 0, "o", color=INK, ms=3)
    ax.text(0, -1.48, r"$\mathbb{R}((t))$ with four signs: $\mathbb{Z}/2\times\mathbb{Z}/2$", ha="center", fontsize=7)
    save(fig, "doodle_klein")


if __name__ == "__main__":
    want = sys.argv[1:]
    for name, fn in FIGS.items():
        if not want or any(w in name for w in want):
            fn()
