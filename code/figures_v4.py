"""New figures for paper v4 (On Pleccative Numbers).  Writes PNGs into paper/figs/v4/.

Drawing convention (as on all the sheets): the + arm points up-right (30 degrees) and | is a
third of a turn CLOCKWISE from it.  A drawing point d corresponds to the complex number
z = conj(d * e^{-i pi/6}), so that 1 sits on the + arm, omega on the | arm, omega^2 on |^2.

Run:  python code/figures_v4.py [newton|colour|race|zoom|all]
"""
import os, sys, glob
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "paper", "figs", "v4")
os.makedirs(OUT, exist_ok=True)

# TeX Gyre Pagella from a TeX installation; set PLEC_FONT_DIR to the folder holding texgyrepagella-*.otf
for f in glob.glob(os.path.join(os.environ.get("PLEC_FONT_DIR", os.path.expanduser("~/AppData/Local/Programs/MiKTeX/fonts/opentype/public/tex-gyre")), "texgyrepagella-*.otf")):
    font_manager.fontManager.addfont(f)
plt.rcParams.update({"font.family": "TeX Gyre Pagella", "mathtext.fontset": "cm", "font.size": 10})

RED = np.array([0xD1, 0x45, 0x3B]) / 255
GRN = np.array([0x2E, 0x9A, 0x4E]) / 255
BLU = np.array([0x2B, 0x6C, 0xD4]) / 255
INK = np.array([0x22, 0x22, 0x22]) / 255
PAPER = np.array([0xFB, 0xF7, 0xEE]) / 255
W = np.exp(2j * np.pi / 3)
ROT = np.exp(-1j * np.pi / 6)


def grid(px, half):
    t = np.linspace(-half, half, px)
    X, Y = np.meshgrid(t, -t)
    d = X + 1j * Y
    return np.conj(d * ROT)


def arm_colour(z):
    """Blend the three arm colours by direction: pure red along +, green along |, blue along |^2."""
    ang = np.angle(z) / (2 * np.pi / 3)          # 0 at +, 1 at |, -1 (=2) at |^2
    ang = np.mod(ang, 3.0)
    k = np.floor(ang).astype(int) % 3
    f = (ang - np.floor(ang))[..., None]
    cols = np.stack([RED, GRN, BLU])
    a, b = cols[k], cols[(k + 1) % 3]
    s = 0.5 - 0.5 * np.cos(np.pi * f)             # smooth step
    c = a * (1 - s) + b * s
    return c


def newton(px=1400, half=1.6, it=60):
    z = grid(px, half)
    shade = np.zeros(z.shape)
    alive = np.ones(z.shape, bool)
    for n in range(it):
        zn = z - (z ** 3 - 1) / (3 * z ** 2 + 1e-300)
        conv = alive & (np.abs(zn - z) < 1e-9)
        shade[conv] = n
        alive &= ~conv
        z = np.where(alive, zn, z)
    shade[alive] = it
    root = np.argmin(np.abs(z[..., None] - np.array([1, W, W * W])[None, None, :]), axis=2)
    cols = np.stack([RED, GRN, BLU])[root]
    t = np.clip(shade / 18.0, 0, 1)[..., None]          # slow points darken towards ink
    img = cols * (1 - 0.75 * t) + INK * (0.75 * t)
    img = 0.12 * PAPER + 0.88 * img
    Image.fromarray((img * 255).astype(np.uint8)).save(os.path.join(OUT, "newton.png"))
    print("newton.png")


def colour(px=900, half=1.7):
    z = grid(px, half)
    panels = [("z", z), ("z2", z ** 2), ("z3", z ** 3)]
    for name, f in panels:
        c = arm_colour(f)
        r = np.abs(f)
        lg = np.log2(r + 1e-12)
        rings = np.where(np.abs(lg) < 3, 0.5 + 0.5 * np.cos(2 * np.pi * lg), 1.0)
        light = 0.86 + 0.14 * rings
        dark = np.clip(r / 0.025, 0, 1)
        img = c * light[..., None]
        img = img * dark[..., None] + INK * (1 - dark[..., None])
        # mask outside a disc, paper background
        d = np.abs(z)
        img[d > half * 0.98] = PAPER
        Image.fromarray((np.clip(img, 0, 1) * 255).astype(np.uint8)).save(os.path.join(OUT, f"colour-{name}.png"))
        print(f"colour-{name}.png")


def race(px=420):
    """Three numbers on three rays: +x, -y, |z.  Slice z = 1/2; colour (x,y) by which ray wins."""
    t = (np.arange(px) + 0.5) / px
    X, Y = np.meshgrid(t, t[::-1])
    Z = 0.5

    def tug(i, r, j, s):
        # returns (ray, size) arrays; rays 0:+ 1:| 2:-
        same = (i == j)
        out_i = np.where(r >= s, i, j)
        out_s = np.where(same, r + s, np.abs(r - s))
        out_i = np.where(same, i, out_i)
        return out_i, out_s

    zero = np.zeros_like(X, int)
    one, two = zero + 1, zero + 2
    # left fold: (+x ◎ -y) ◎ |z
    i1, s1 = tug(zero, X, two, Y)
    iL, sL = tug(i1, s1, one, np.full_like(X, Z))
    # right fold: +x ◎ (-y ◎ |z)
    i2, s2 = tug(two, Y, one, np.full_like(X, Z))
    iR, sR = tug(zero, X, i2, s2)
    # flat sum: subtract the smallest, tug the other two
    T = np.stack([X, np.full_like(X, Z), Y])         # totals on +, |, -
    m = T.min(axis=0)
    T = T - m
    order = np.argsort(-T, axis=0)
    iF = order[0]
    fig, axs = plt.subplots(1, 3, figsize=(6.0, 2.3))
    cols = np.stack([RED, GRN, BLU])
    for ax, (ttl, ii) in zip(axs, [(r"$+x$ with $-y$ first, then $|\frac{1}{2}$", iL),
                                   (r"$-y$ with $|\frac{1}{2}$ first, then $+x$", iR),
                                   ("the flat sum", iF)]):
        img = cols[ii] * 0.85 + PAPER * 0.15
        ax.imshow(img, extent=(0, 1, 0, 1))
        ax.set_title(ttl, fontsize=9)
        ax.set_xlabel("size $x$ on $+$", fontsize=8)
        ax.set_ylabel("size $y$ on $-$", fontsize=8)
        ax.set_xticks([0, 0.5, 1]); ax.set_yticks([0, 0.5, 1])
        ax.tick_params(labelsize=7)
        for sp in ax.spines.values():
            sp.set_color("#999999")
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "arms-race.png"), dpi=300, facecolor="white")
    print("arms-race.png")


def zoom():
    fr = os.environ.get("PLEC_ZOOM_FRAMES", os.path.join(HERE, "..", "build", "zoom-frames"))   # frames from code/mandel_zoom.py
    ks = [0, 105, 210, 300, 419]
    ims = [Image.open(os.path.join(fr, f"f{k:04d}.png")).convert("RGB").resize((360, 360)) for k in ks]
    gap = 10
    M = Image.new("RGB", (len(ims) * 360 + (len(ims) - 1) * gap, 360), (255, 255, 255))
    for n, im in enumerate(ims):
        M.paste(im, (n * (360 + gap), 0))
    M.save(os.path.join(OUT, "zoom-strip.png"))
    print("zoom-strip.png")


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    for name, fn in [("newton", newton), ("colour", colour), ("race", race), ("zoom", zoom)]:
        if what in (name, "all"):
            fn()
