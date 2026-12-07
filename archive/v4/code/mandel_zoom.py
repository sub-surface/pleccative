"""Zoom into the z^4 + c set (the Mandelbrot set with the arms' threefold symmetry).

Coordinates are the algebra's complex plane (+1 on the real axis); frames are rotated by 30 deg so the
picture matches the sheets (+ ray at 30 deg).  Colours are the sheets' palette (parchment, gold, red, ink, blue, green).

  python mandel_zoom.py preview CX CY W1,W2,...      -> scratch previews
  python mandel_zoom.py frames  CX CY W0 W1 NFRAMES PX OUTDIR   -> PNG frames (resumable: skips existing)
"""
import sys, os
import numpy as np

ROT = np.exp(1j * np.pi / 6)
PAL = np.array([  # cycle of colours (RGB 0..1), from the sheets
    [0.976, 0.965, 0.937],  # parchment
    [0.788, 0.635, 0.302],  # gold
    [0.780, 0.271, 0.239],  # red
    [0.106, 0.114, 0.149],  # ink
    [0.243, 0.420, 0.749],  # blue
    [0.235, 0.553, 0.333],  # green
])
INSIDE = np.array([0.106, 0.114, 0.149])


try:
    import numba

    @numba.njit(parallel=True, fastmath=False, cache=True)
    def _render_nb(cx, cy, w, px, it, rr, ri):
        out = np.empty((px, px))
        for j in numba.prange(px):
            for i in range(px):
                dx = (i / (px - 1) - 0.5) * w
                dy = (0.5 - j / (px - 1)) * w
                # display -> algebra: divide by ROT = rr + i ri (unit), i.e. multiply by its conjugate
                c = complex(cx + dx * rr + dy * ri, cy + dy * rr - dx * ri)
                z = 0j
                nu = -1.0
                for k in range(it):
                    z2 = z * z
                    z = z2 * z2 + c
                    a = z.real * z.real + z.imag * z.imag
                    if a > 1e6:
                        nu = k + 1 - np.log(0.5 * np.log(a)) / np.log(4.0)
                        break
                out[j, i] = nu
        return out
except ImportError:
    _render_nb = None


def render(cx, cy, w, px, it):
    if _render_nb is not None:
        return _render_nb(cx, cy, w, px, it, ROT.real, ROT.imag)
    xs = np.linspace(-w / 2, w / 2, px)
    X, Y = np.meshgrid(xs, -xs)
    C = complex(cx, cy) + (X + 1j * Y) / ROT  # display -> algebra (rotate back)
    z = np.zeros_like(C)
    nu = np.full(C.shape, -1.0)
    alive = np.ones(C.shape, bool)
    idx = np.arange(C.size).reshape(C.shape)
    zf, cf, ix = z.ravel(), C.ravel(), idx.ravel()
    for k in range(it):
        zf = zf ** 4 + cf
        a = np.abs(zf)
        e = a > 1e3
        if e.any():
            nu.ravel()[ix[e]] = k + 1 - np.log(np.log(a[e])) / np.log(4)
            keep = ~e
            zf, cf, ix = zf[keep], cf[keep], ix[keep]
        if zf.size == 0:
            break
    return nu


def colourise(nu, density=0.6, phase=0.0):
    out = np.empty(nu.shape + (3,))
    inside = nu < 0
    t = (np.log1p(np.maximum(nu, 0)) * density * 3 + phase) % len(PAL)
    i0 = np.floor(t).astype(int) % len(PAL)
    f = (t - np.floor(t))[..., None]
    f = f * f * (3 - 2 * f)  # smoothstep
    out[...] = PAL[i0] * (1 - f) + PAL[(i0 + 1) % len(PAL)] * f
    out[inside] = INSIDE
    return out


def save(img, path):
    from PIL import Image
    Image.fromarray((np.clip(img, 0, 1) * 255).astype(np.uint8)).save(path)


def frame(cx, cy, w, px, ss=2, phase=0.0):
    nu = render(cx, cy, w, px * ss, iters_for(w))
    img = colourise(nu, phase=phase)
    return img.reshape(px, ss, px, ss, 3).mean(axis=(1, 3)), nu


def iters_for(w):
    return int(250 + 140 * max(0.0, np.log10(3.0 / w)) ** 1.35)


if __name__ == "__main__":
    mode = sys.argv[1]
    cx, cy = float(sys.argv[2]), float(sys.argv[3])
    if mode == "preview":
        out = sys.argv[5] if len(sys.argv) > 5 else "."
        for w in map(float, sys.argv[4].split(",")):
            img, nu = frame(cx, cy, w, 360)
            save(img, os.path.join(out, f"prev_{w:.0e}.png"))
            print(w, iters_for(w), "inside frac", round((nu < 0).mean(), 3))
    elif mode == "frames":
        w0, w1, nf, px, outdir = float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
        os.makedirs(outdir, exist_ok=True)
        for k in range(nf):
            p = os.path.join(outdir, f"f{k:04d}.png")
            if os.path.exists(p):
                continue
            s = k / (nf - 1)
            s = s * s * (3 - 2 * s) * 0.15 + s * 0.85  # ease in/out a little
            w = w0 * (w1 / w0) ** s
            img, nu = frame(cx, cy, w, px, phase=0.8 * s)
            save(img, p)
            print(k, f"{w:.2e}", flush=True)
