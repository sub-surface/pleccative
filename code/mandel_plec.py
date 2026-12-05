"""Mandelbrot-type sets for pleccatives.

Display convention (as on the sheets): arm + at 30 deg, | at -90 deg, - at 150 deg.
Multiplication is complex multiplication after rotating + onto the real axis
(sizes multiply, turns add: | x | = -, | x - = +, - x - = |).

  classic : z -> z*z + c                 (the Plane; this is the ordinary Mandelbrot set)
  snap    : z -> snap(z*z + c)           (the Arms: on the tripod it is z -> (z x z) (o) c)
  mirror  : z -> mirror(z)^2 + c          (swap the | and - arms before squaring)
  presnap : z -> snap(z)^2 + c            (snap before squaring, add c in the Plane)
  quartic : z -> z^4 + c                 (the power whose set has the arms' 3-fold symmetry)

Usage: python mandel_plec.py [px] [iters]   -> writes ../paper/figs/mandel-*.png and prints the tripod intervals.
"""
import sys, os
import numpy as np
from PIL import Image

PX = int(sys.argv[1]) if len(sys.argv) > 1 else 900
IT = int(sys.argv[2]) if len(sys.argv) > 2 else 200
OUT = os.path.join(os.path.dirname(__file__), "..", "paper", "figs")

ROT = np.exp(1j * np.pi / 6)                       # display = ROT * algebra
U = np.exp(1j * np.deg2rad([30, -90, 150]))        # unit vectors of +, |, - (display)


def snap(z):
    """Retract display points onto the tripod: subtract the middle amount, keep what sticks out."""
    a = (2 / 3) * np.real(z[..., None] * np.conj(U))     # z = sum a_i U_i
    med = np.median(a, axis=-1, keepdims=True)
    v = np.maximum(a - med, 0)
    return (v * U).sum(-1)


def mirror(z):
    """The mirror: fixes the + arm, swaps | and - (complex conjugation in algebra coordinates)."""
    return np.conj(z / ROT) * ROT


def sq(z):   # square in display coordinates
    w = z / ROT
    return (w * w) * ROT


def run(kind, c):
    z = np.zeros_like(c)
    alive = np.ones(c.shape, bool)
    n = np.full(c.shape, IT, np.int32)
    for k in range(IT):
        if kind == "classic":
            z = np.where(alive, sq(z) + c, z)
        elif kind == "snap":
            z = np.where(alive, snap(sq(z) + c), z)
        elif kind == "mirror":
            z = np.where(alive, sq(mirror(z)) + c, z)
        elif kind == "presnap":
            z = np.where(alive, sq(snap(z)) + c, z)
        elif kind == "quartic":
            z = np.where(alive, sq(sq(z)) + c, z)
        esc = alive & (np.abs(z) > 4)
        n[esc] = k
        alive &= ~esc
    return n


def grid(R, cx=0, cy=0):
    xs = np.linspace(cx - R, cx + R, PX)
    ys = np.linspace(cy + R, cy - R, PX)
    X, Y = np.meshgrid(xs, ys)
    return X + 1j * Y


def colour(n, c, kind):
    inside = n >= IT
    t = np.where(inside, 0, np.log1p(n) / np.log1p(IT))
    img = np.ones(c.shape + (3,))
    # outside: pale grey gradient towards the boundary
    g = 1 - 0.55 * t ** 1.6
    img[...] = g[..., None]
    # inside: coloured by which arm the (snapped) point c leans to
    arm = np.argmax((2 / 3) * np.real(c[..., None] * np.conj(U)), axis=-1)
    pal = np.array([[0.80, 0.25, 0.22], [0.20, 0.55, 0.30], [0.22, 0.42, 0.78]])
    img[inside] = 0.35 * pal[arm[inside]] + 0.1
    return img


def arms_overlay(img, R):
    h, w, _ = img.shape
    for k, u in enumerate(U):
        col = [[0.80, 0.25, 0.22], [0.20, 0.55, 0.30], [0.22, 0.42, 0.78]][k]
        for t in np.linspace(0, R * 1.5, 4000):
            p = t * u
            x = int((p.real + R) / (2 * R) * (w - 1)); y = int((R - p.imag) / (2 * R) * (h - 1))
            if 0 <= x < w and 0 <= y < h:
                img[max(0, y - 1):y + 1, max(0, x - 1):x + 1] = col
    return img


def tripod_interval(kind, arm, rmax=3, N=30001):
    r = np.linspace(0, rmax, N)
    c = r * U[arm]
    n = run(kind, c)
    inside = r[n >= IT]
    return inside.min(), inside.max(), (n >= IT).mean() * rmax


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for kind, R in [(k, {"quartic": 1.6}.get(k, 2.2)) for k in (sys.argv[3].split(",") if len(sys.argv) > 3 else ["classic", "snap", "mirror", "presnap", "quartic"])]:
        c = grid(R)
        n = run(kind, c)
        img = arms_overlay(colour(n, c, kind), R)
        Image.fromarray((np.clip(img, 0, 1) * 255).astype(np.uint8)).save(os.path.join(OUT, f"mandel-{kind}.png"))
        print(kind, "area-ish:", round((n >= IT).mean() * (2 * R) ** 2, 4))
        for arm, name in enumerate("+|-"):
            lo, hi, L = tripod_interval(kind, arm)
            print(f"   arm {name}: bounded for sizes up to {hi:.4f}  (measure {L:.4f})")
