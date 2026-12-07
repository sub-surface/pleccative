"""anim_geometry.py -- the geometric picture of pleccative arithmetic, as an animated GIF.

Writes ../paper/figs/pleccative-geometry.gif.  Six short scenes:
  1. a number is a walk            4. multiplying = adding turned copies
  2. a step of each colour = 0     5. the arms: tug of war (+5 (o) |7 = |2)
  3. times |1 turns the plane      6. the arms depend on order; the plane snaps once
Same colours and arm angles as the paper (red 30 deg, green -90, blue 150).
"""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "paper", "figs", "pleccative-geometry.gif")
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "dejavuserif"})

RED, GRN, BLU = "#D1453B", "#2E9A4E", "#2B6CD4"
INK, GOLD, GREY, LIGHT = "#222222", "#C08A22", "#8a8a8a", "#d4d4d4"
COL = [RED, GRN, BLU]
ANG = [30.0, -90.0, 150.0]
E = np.array([[math.cos(math.radians(t)), math.sin(math.radians(t))] for t in ANG])
W, H, DPI = 7.2, 6.2, 90
AX = [0.03, 0.13, 0.94, 0.73]   # drawing area, clear of title and caption
STEP_MS = 55

OC = r"$\circledcirc$"


def P(a, b=0, c=0):
    return a * E[0] + b * E[1] + c * E[2]


def ease(t):
    t = min(max(t, 0.0), 1.0)
    return t * t * (3 - 2 * t)


def rot(v, deg):
    t = math.radians(deg)
    c, s = math.cos(t), math.sin(t)
    return np.array([c * v[0] - s * v[1], s * v[0] + c * v[1]])


def blend(c1, c2, t):
    a = np.array(matplotlib.colors.to_rgb(c1))
    b = np.array(matplotlib.colors.to_rgb(c2))
    return tuple((1 - t) * a + t * b)


frames = []


class Canvas:
    def __init__(self, center, width, title, caption=""):
        self.fig = plt.figure(figsize=(W, H), dpi=DPI, facecolor="white")
        ax = self.ax = self.fig.add_axes(AX)
        h = width * (AX[3] * H) / (AX[2] * W)
        ax.set_xlim(center[0] - width / 2, center[0] + width / 2)
        ax.set_ylim(center[1] - h / 2, center[1] + h / 2)
        ax.set_aspect("equal")
        ax.axis("off")
        self.fig.text(0.045, 0.955, title, fontsize=16, color=INK, style="italic", va="top")
        self.fig.lines.append(matplotlib.lines.Line2D([0.045, 0.955], [0.895, 0.895], color=INK, lw=0.8,
                                                      transform=self.fig.transFigure))
        if caption:
            self.fig.text(0.045, 0.03, caption, fontsize=12, color=INK, va="bottom", linespacing=1.5)

    def lattice(self):
        x0, x1 = self.ax.get_xlim()
        y0, y1 = self.ax.get_ylim()
        pts = np.array([P(a, b) for a in range(-20, 21) for b in range(-20, 21)])
        m = (pts[:, 0] > x0 - 1) & (pts[:, 0] < x1 + 1) & (pts[:, 1] > y0 - 1) & (pts[:, 1] < y1 + 1)
        self.ax.scatter(pts[m, 0], pts[m, 1], s=6, color=LIGHT, zorder=1, linewidths=0)

    def arms(self, L, lw=1.0, alpha=0.35, ticks=0):
        for i in range(3):
            self.ax.plot([0, E[i][0] * L], [0, E[i][1] * L], color=COL[i], lw=lw, alpha=alpha,
                         solid_capstyle="butt", zorder=2)
            n = np.array([-E[i][1], E[i][0]]) * 0.13
            for k in range(1, ticks + 1):
                p = E[i] * k
                self.ax.plot([p[0] - n[0], p[0] + n[0]], [p[1] - n[1], p[1] + n[1]], color=COL[i], lw=1, zorder=2)

    def arrow(self, p, q, color, lw=2.4, alpha=1.0, z=5, ls="-"):
        p, q = np.asarray(p, float), np.asarray(q, float)
        if np.linalg.norm(q - p) < 1e-3:
            return
        self.ax.add_patch(FancyArrowPatch(tuple(p), tuple(q), arrowstyle="-|>,head_length=0.55,head_width=0.28",
                                          mutation_scale=16, color=color, lw=lw, alpha=alpha, zorder=z,
                                          linestyle=ls, shrinkA=0, shrinkB=0))

    def arc(self, r, a0, a1, color=GREY, lw=1.2, center=(0, 0)):
        t = np.radians(np.linspace(a0, a1, 60))
        x, y = center[0] + r * np.cos(t), center[1] + r * np.sin(t)
        self.ax.plot(x[:-3], y[:-3], color=color, lw=lw, zorder=3)
        self.arrow((x[-4], y[-4]), (x[-1], y[-1]), color, lw=lw)

    def dot(self, p, color=INK, s=46, hollow=False, z=7, marker="o"):
        if hollow:
            self.ax.scatter([p[0]], [p[1]], s=s, facecolor="white", edgecolor=color, linewidths=1.6, zorder=z, marker=marker)
        else:
            self.ax.scatter([p[0]], [p[1]], s=s, color=color, zorder=z, marker=marker, linewidths=0)

    def text(self, p, s, color=INK, size=13, ha="left", va="center"):
        self.ax.text(p[0], p[1], s, color=color, fontsize=size, ha=ha, va=va, zorder=9)

    def grab(self, dur=STEP_MS):
        self.fig.canvas.draw()
        img = Image.fromarray(np.asarray(self.fig.canvas.buffer_rgba())[:, :, :3].copy())
        plt.close(self.fig)
        frames.append((img, dur))


# ------------------------------------------------------------------ 1-2. walks
def scene_walk():
    T = "A number is a walk along the arms"
    steps = [0, 0, 1, 1, 1]
    pts = [np.zeros(2)]
    for i in steps:
        pts.append(pts[-1] + E[i])
    cap = r"$\langle 2,3,0\rangle$: two steps red, then three steps green"

    def base(c):
        c.lattice(); c.arms(4.6); c.dot((0, 0), s=22)

    for k, i in enumerate(steps):
        for f in range(1, 8):
            c = Canvas((0.6, -0.9), 7.6, T, cap); base(c)
            for j in range(k):
                c.arrow(pts[j], pts[j + 1], COL[steps[j]])
            c.arrow(pts[k], pts[k] + ease(f / 7) * E[i], COL[i])
            c.grab()
    c = Canvas((0.6, -0.9), 7.6, T, cap + "\n" + r"written with a bar, like minus:  $2|3 = 2 + |3 = \langle 2,3,0\rangle$")
    base(c)
    for j in range(5):
        c.arrow(pts[j], pts[j + 1], COL[steps[j]])
    c.dot(pts[-1], hollow=True, s=70); c.text(pts[-1] + np.array([0.28, 0]), r"$\langle 2,3,0\rangle$")
    c.grab(2000)

    # a step of each colour is a loop
    T2 = "One step of each colour is a loop"
    loop = [0, 1, 2]
    q = [np.zeros(2)]
    for i in loop:
        q.append(q[-1] + E[i])
    cap2 = r"red, green, blue brings you home:  $\langle 1,1,1\rangle = 0$"
    for k, i in enumerate(loop):
        for f in range(1, 9):
            c = Canvas((0.3, -0.3), 5.2, T2, cap2); c.lattice(); c.arms(3.2); c.dot((0, 0), s=22)
            for j in range(k):
                c.arrow(q[j], q[j + 1], COL[loop[j]])
            c.arrow(q[k], q[k] + ease(f / 8) * E[i], COL[i])
            c.grab()
    c = Canvas((0.3, -0.3), 5.2, T2, cap2 + "\n" + r"so subtract the smallest amount:  $\langle 5,9,2\rangle = \langle 3,7,0\rangle$")
    c.lattice(); c.arms(3.2); c.dot((0, 0), s=22)
    for j in range(3):
        c.arrow(q[j], q[j + 1], COL[loop[j]])
    c.grab(2200)


# ------------------------------------------------------------------ 3. turning
def scene_turn():
    T = r"Multiplying by $|1$ turns the whole plane a third"
    steps = [0, 0, 0, 1]
    names = [r"$\langle 3,1,0\rangle$", r"$\langle 0,3,1\rangle$", r"$\langle 1,0,3\rangle$", r"$\langle 3,1,0\rangle$"]
    caps = [r"$\times|1$:  $\langle 3,1,0\rangle \to \langle 0,3,1\rangle$   (red steps become green, green become blue)",
            r"again:  $\langle 0,3,1\rangle \to \langle 1,0,3\rangle$",
            r"three thirds make a whole turn:  $(|1)^3 = 1$"]

    def draw(c, angle, k, t, alpha=1.0, z=5):
        p = np.zeros(2)
        for i in steps:
            d = rot(E[i], angle)
            col = blend(COL[(i + k) % 3], COL[(i + k + 1) % 3], t)
            c.arrow(p, p + d, col, alpha=alpha, z=z)
            p = p + d
        return p

    for k in range(3):
        N = 30
        for f in range(N + 1):
            t = ease(f / N)
            c = Canvas((0, -0.25), 8.2, T, caps[k]); c.lattice(); c.arms(4.2); c.dot((0, 0), s=22)
            draw(c, -120 * k, k, 0, alpha=0.18, z=4)
            end = draw(c, -120 * (k + t), k, t)
            a0 = math.degrees(math.atan2(*P(3, 1)[::-1])) - 120 * k
            if f > 2:
                c.arc(1.25, a0, a0 - 120 * t + 6)
            c.dot(end, hollow=True, s=60)
            c.grab(STEP_MS if f < N else 1700)
        c = None


# ------------------------------------------------------------------ 4. turned copies
def scene_copies():
    T = r"Multiplying is adding turned copies"
    x = P(3, 1)
    tx = rot(x, -120)
    cap1 = r"$\langle 2,1,0\rangle \times x$  =  two plain copies of $x$  +  one copy turned by $|1$"
    ctr, wid = (2.2, -0.7), 10.4

    def base(cap):
        c = Canvas(ctr, wid, T, cap); c.lattice(); c.arms(2.0, alpha=0.3); c.dot((0, 0), s=22)
        return c

    for f in range(1, 16):
        c = base(cap1); c.arrow((0, 0), ease(f / 15) * x, RED); c.grab()
    for f in range(1, 16):
        c = base(cap1); c.arrow((0, 0), x, RED); c.arrow(x, x + ease(f / 15) * x, RED); c.grab()
    c = base(cap1); c.arrow((0, 0), x, RED); c.arrow(x, 2 * x, RED)
    c.text(0.5 * x + np.array([-0.1, 0.35]), r"$x$", size=13); c.text(1.5 * x + np.array([-0.1, 0.35]), r"$x$", size=13)
    c.grab(700)
    for f in range(1, 26):
        t = ease(f / 25)
        c = base(cap1); c.arrow((0, 0), x, RED, alpha=0.35); c.arrow(x, 2 * x, RED)
        v = rot(x, -120 * t)
        c.arrow((0, 0), v, blend(RED, GRN, t))
        a0 = math.degrees(math.atan2(x[1], x[0]))
        if f > 2:
            c.arc(1.4, a0, a0 - 120 * t + 5)
        c.grab()
    for f in range(1, 26):
        t = ease(f / 25)
        c = base(cap1); c.arrow((0, 0), x, RED); c.arrow(x, 2 * x, RED)
        c.arrow((0, 0), tx, GRN, alpha=0.2)
        c.arrow(t * 2 * x, t * 2 * x + tx, GRN)
        c.grab()
    res = 2 * x + tx
    c = base(cap1 + "\n" + r"$\langle 2,1,0\rangle \times \langle 3,1,0\rangle = \langle 5,4,0\rangle$     (sizes: $3 \times 7 = 21$)")
    c.arrow((0, 0), x, RED); c.arrow(x, 2 * x, RED); c.arrow(2 * x, res, GRN); c.arrow((0, 0), tx, GRN, alpha=0.2)
    c.text(0.5 * x + np.array([-0.1, 0.35]), r"$x$", size=13); c.text(1.5 * x + np.array([-0.1, 0.35]), r"$x$", size=13)
    c.text(2 * x + 0.5 * tx + np.array([0.22, 0]), r"$|1\,x$", color=GRN, size=13)
    c.dot(res, hollow=True, s=70); c.text(res + np.array([0, -0.45]), r"$\langle 5,4,0\rangle$", ha="center")
    c.grab(2800)


# ------------------------------------------------------------------ tripod helpers
def arm_pt(i, r):
    return E[i] * r


def tri_move(state, v):
    """waypoints and new state for state (o) v on the tripod"""
    (i, r), (j, s) = state, v
    if r == 0:
        return [arm_pt(j, 0), arm_pt(j, s)], (j, s)
    if i == j:
        return [arm_pt(i, r), arm_pt(i, r + s)], (i, r + s)
    if s <= r:
        return [arm_pt(i, r), arm_pt(i, r - s)], (i, r - s)
    return [arm_pt(i, r), np.zeros(2), arm_pt(j, s - r)], (j, s - r)


def along(wp, t):
    wp = [np.asarray(w, float) for w in wp]
    seg = [np.linalg.norm(wp[k + 1] - wp[k]) for k in range(len(wp) - 1)]
    L = sum(seg)
    if L == 0:
        return wp[0]
    d = t * L
    for k, s in enumerate(seg):
        if d <= s or k == len(seg) - 1:
            return wp[k] + (wp[k + 1] - wp[k]) * (min(d, s) / s if s else 0)
        d -= s
    return wp[-1]


LBL = [lambda r: rf"$+{r}$", lambda r: rf"$|{r}$", lambda r: rf"$|^2{r}$"]


# ------------------------------------------------------------------ 5. tug of war
def scene_tug():
    T = "The arms: different arms pull against each other"
    cap = rf"$+5$ {OC} $|7$:  from $+5$ walk 7 steps toward green.  5 reach 0, the other 2 go out:  $|2$"
    wp, _ = tri_move((0, 5), (1, 7))
    N = 50

    def base():
        c = Canvas((0.4, -1.85), 18.0, T, cap); c.arms(7.6, lw=3, alpha=0.9, ticks=7); c.dot((0, 0), s=22)
        c.dot(arm_pt(1, 7), color=GRN, hollow=True, s=60); c.text(arm_pt(1, 7) + np.array([0.35, 0]), r"pull $|7$", color=GRN)
        return c

    c = base(); c.dot(arm_pt(0, 5), s=80); c.text(arm_pt(0, 5) + np.array([0.2, 0.45]), r"$+5$"); c.grab(1200)
    for f in range(1, N + 1):
        t = f / N
        c = base(); p = along(wp, t)
        trail = [along(wp, u) for u in np.linspace(0, t, 40)]
        c.ax.plot([q[0] for q in trail], [q[1] for q in trail], color=GOLD, lw=4, alpha=0.6, zorder=4, solid_capstyle="round")
        c.dot(p, s=80)
        c.text(p + np.array([0.4, 0.15]), f"{round(7 * t)} of 7", color=GOLD, size=12)
        c.grab()
    c = base()
    trail = [along(wp, u) for u in np.linspace(0, 1, 40)]
    c.ax.plot([q[0] for q in trail], [q[1] for q in trail], color=GOLD, lw=4, alpha=0.6, zorder=4)
    c.dot(arm_pt(1, 2), color=GRN, s=90); c.text(arm_pt(1, 2) + np.array([-0.4, 0]), r"$|2$", color=GRN, ha="right", size=15)
    c.grab(2400)


# ------------------------------------------------------------------ 6. order vs snap
def scene_orders():
    T = "Three numbers on the arms: the order changes the answer"
    seqs = [[(0, 5), (1, 7), (2, 3)], [(1, 7), (2, 3), (0, 5)], [(0, 5), (2, 3), (1, 7)]]
    marks = ["o", "s", "^"]
    mk_txt = ["●", "■", "▲"]
    offs = [np.array([0, 0]), np.array([0.32, 0.18]), np.array([-0.32, 0.18])]
    names = [rf"($+5${OC}$|7$){OC}$|^2 3$", rf"$+5${OC}($|7${OC}$|^2 3$)", rf"($+5${OC}$|^2 3$){OC}$|7$"]
    ctr, wid = (0.4, -2.0), 19.4
    cap0 = r"add $+5$, $|7$, $|^2 3$ two at a time, in three different orders"

    def base(cap):
        c = Canvas(ctr, wid, T, cap); c.arms(8.2, lw=3, alpha=0.9, ticks=8); c.dot((0, 0), s=22)
        return c

    states = [s[0] for s in seqs]
    c = base(cap0)
    for k in range(3):
        c.dot(arm_pt(*states[k]) + offs[k], s=70, marker=marks[k])
    c.grab(1300)
    for m in (1, 2):
        moves = []
        for k in range(3):
            wp, ns = tri_move(states[k], seqs[k][m])
            moves.append(wp)
            states[k] = ns
        N = 40
        for f in range(1, N + 1):
            c = base(cap0)
            for k in range(3):
                c.dot(along(moves[k], ease(f / N)) + offs[k], s=70, marker=marks[k])
            c.grab()
    res = [LBL[i](r) for i, r in states]
    cap1 = "   ".join(f"{mk_txt[k]} {names[k]} = {res[k]}" for k in range(3))

    def final_dots(c):
        for k in range(3):
            p = arm_pt(*states[k]) + offs[k]
            c.dot(p, s=70, marker=marks[k])

    c = base(cap1); final_dots(c); c.grab(2600)

    # the plane: one walk, one snap
    T2 = "In the plane there is one answer: walk, then snap once"
    walk = [0] * 5 + [1] * 7 + [2] * 3
    pts = [np.zeros(2)]
    for i in walk:
        pts.append(pts[-1] + E[i])
    cap2 = cap1 + "\n" + r"plane:  $+5 + |7 + |^2 3 = \langle 5,7,3\rangle$"

    def base2(cap):
        c = Canvas(ctr, wid, T2, cap); c.lattice(); c.arms(8.2, lw=3, alpha=0.5, ticks=8); c.dot((0, 0), s=22)
        final_dots(c)
        return c

    for n in range(1, len(walk) + 1):
        for f in (1, 2, 3):
            c = base2(cap2)
            for j in range(n - 1):
                c.arrow(pts[j], pts[j + 1], COL[walk[j]], lw=1.8)
            c.arrow(pts[n - 1], pts[n - 1] + E[walk[n - 1]] * f / 3, COL[walk[n - 1]], lw=1.8)
            c.grab(40)
    P573 = pts[-1]
    target = arm_pt(1, 2)
    cap3 = cap1 + "\n" + r"snap once (subtract the middle amount, 5):  $\langle 5,7,3\rangle \to \langle 0,2,-2\rangle \to |2$"
    for f in range(0, 26):
        t = ease(f / 25)
        c = base2(cap3)
        for j in range(len(walk)):
            c.arrow(pts[j], pts[j + 1], COL[walk[j]], lw=1.8, alpha=0.35)
        line = [target + (P573 - target) * 1.6, target]
        c.ax.plot([line[0][0], line[1][0]], [line[0][1], line[1][1]], color=GOLD, lw=1.2, ls="--", zorder=3)
        c.dot(P573, color=GOLD, hollow=True, s=70)
        c.text(P573 + np.array([0.35, 0]), r"$\langle 5,7,3\rangle$")
        q = P573 + (target - P573) * t
        c.dot(q, color=GOLD, s=95)
        if f == 25:
            c.text(target + np.array([-0.4, 0]), r"$|2$", color=GOLD, ha="right", size=16)
        c.grab(STEP_MS if f < 25 else 3500)


def main():
    scene_walk()
    scene_turn()
    scene_copies()
    scene_tug()
    scene_orders()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    imgs = [im.quantize(colors=96, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE) for im, _ in frames]
    durs = [d for _, d in frames]
    imgs[0].save(OUT, save_all=True, append_images=imgs[1:], duration=durs, loop=0, optimize=True, disposal=1)
    print("wrote", OUT, len(frames), "frames", round(sum(durs) / 1000, 1), "s", round(os.path.getsize(OUT) / 1e6, 2), "MB")


if __name__ == "__main__":
    main()
