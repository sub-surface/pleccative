"""showreel.py -- a short animated showreel of the deck: |A turns all the way round (its back shows as it
passes), then a cut to each court and joker, swaying in the light, and back to |A.

    python games/deck/showreel.py        -> games/deck/showreel.gif and showreel.mp4

Needs typst (to rasterise the SVG cards), numpy, Pillow and ffmpeg. Each frame is a true perspective
projection of the card, lit by a soft sheen that slides across as it turns, over a baize table.
"""
import math, os, shutil, subprocess, sys, tempfile
import numpy as np
from PIL import Image, ImageDraw, ImageFilter

HERE = os.path.dirname(os.path.abspath(__file__))
TYPST = shutil.which("typst") or os.path.expandvars(r"%LOCALAPPDATA%\Microsoft\WinGet\Links\typst.exe")
FFMPEG = shutil.which("ffmpeg") or os.path.join(HERE, "..", "..", "..", "ffmpeg.exe")
OW, OH, FPS = 384, 480, 15          # output frame (the GIF; the MP4 is the same frames)
CW, CH = 500, 700                   # card raster (2 px per unit)


def raster(name, tmp):
    """Rasterise cards/<name>.svg to an RGBA image with transparent corners."""
    typ = os.path.join(HERE, "_raster.typ")  # typst reads files under its root only, so this sits by the cards
    with open(typ, "w", encoding="utf8") as f:
        f.write('#set page(width: 2.5in, height: 3.5in, margin: 0pt, fill: none)\n'
                f'#image("cards/{name}.svg", width: 100%)\n')
    png = os.path.join(tmp, name + ".png")
    try:
        subprocess.run([TYPST, "compile", typ, png, "--ppi", str(CW / 2.5)], check=True)
    finally:
        os.remove(typ)
    return Image.open(png).convert("RGBA").resize((CW, CH), Image.LANCZOS)


def table():
    """Green baize: a little noise for the weave and a vignette."""
    rng = np.random.default_rng(3)
    y, x = np.mgrid[0:OH, 0:OW]
    r = np.hypot((x - OW / 2) / (OW * 0.62), (y - OH * 0.46) / (OH * 0.62))
    v = np.clip(1.08 - 0.55 * r ** 2, 0.35, 1.1)[..., None]
    base = np.array([28, 92, 58], float)[None, None, :]
    img = base * v + rng.normal(0, 1.2, (OH, OW, 1))  # a faint weave: GIFs compress noise badly
    return Image.fromarray(np.clip(img, 0, 255).astype(np.uint8), "RGB")


def sheen(card, t):
    """A soft diagonal band of light at position t in [-1, 2] across the card (screen blend)."""
    y, x = np.mgrid[0:CH, 0:CW]
    u = (x / CW * 0.8 + y / CH * 0.55) / 1.35
    band = np.exp(-((u - t) / 0.075) ** 2) * 0.34 + np.exp(-((u - t + 0.15) / 0.035) ** 2) * 0.16
    a = np.asarray(card).astype(float)
    rgb, alpha = a[..., :3] / 255, a[..., 3:]
    out = 1 - (1 - rgb) * (1 - band[..., None])
    return Image.fromarray(np.concatenate([out * 255, alpha], 2).astype(np.uint8), "RGBA")


def coeffs(dst, src):
    """PIL's perspective coefficients mapping output points dst to input points src."""
    A, b = [], []
    for (x, y), (u, v) in zip(dst, src):
        A += [[x, y, 1, 0, 0, 0, -u * x, -u * y], [0, 0, 0, x, y, 1, -v * x, -v * y]]
        b += [u, v]
    return np.linalg.solve(np.array(A, float), np.array(b, float)).tolist()


def project(yaw, pitch=0.16, roll=-0.06, scale=0.66, dist=3.2):
    """Corners of the card (unit height) rotated by yaw about its vertical axis, tilted back by pitch, then a
    perspective projection. Returns screen points and whether the front faces the viewer."""
    w, h = 0.5 * CW / CH, 0.5
    pts = np.array([[-w, -h, 0], [w, -h, 0], [w, h, 0], [-w, h, 0]], float)
    cy, sy, cp, sp, cr, sr = math.cos(yaw), math.sin(yaw), math.cos(pitch), math.sin(pitch), math.cos(roll), math.sin(roll)
    Ry = np.array([[cy, 0, sy], [0, 1, 0], [-sy, 0, cy]])
    Rx = np.array([[1, 0, 0], [0, cp, -sp], [0, sp, cp]])
    Rz = np.array([[cr, -sr, 0], [sr, cr, 0], [0, 0, 1]])
    P = pts @ (Rz @ Rx @ Ry).T
    out = []
    for X, Y, Z in P:
        f = dist / (dist + Z)
        out.append((OW / 2 + X * f * OH * scale * 1.18, OH * 0.47 + Y * f * OH * scale * 1.18))
    return out, math.cos(yaw) > 0


def frame(bg, front, back, yaw, light):
    quad, front_facing = project(yaw)
    face = front if front_facing else back.transpose(Image.FLIP_LEFT_RIGHT)
    face = sheen(face, light)
    src = [(0, 0), (CW, 0), (CW, CH), (0, CH)]
    warped = face.transform((OW, OH), Image.PERSPECTIVE, coeffs(quad, src), Image.BICUBIC)
    img = bg.copy()
    # a soft shadow under the card, offset down and right
    sh = Image.new("L", (OW, OH), 0)
    ImageDraw.Draw(sh).polygon([(x + 10, y + 16) for x, y in quad], fill=120)
    sh = sh.filter(ImageFilter.GaussianBlur(11))
    img.paste((8, 30, 18), (0, 0), sh)
    img.paste(warped, (0, 0), warped)
    return img


def ease(t):
    return 0.5 - 0.5 * math.cos(math.pi * t)


def main():
    n = lambda k: max(2, round(k * FPS / 25))  # frame counts were set at 25 fps
    tmp = tempfile.mkdtemp()
    names = ["01g", "13r", "12b", "11g", "joker-zero", "joker-bracket"]
    cards = {c: raster(c, tmp) for c in names + ["back"]}
    bg = table()
    frames = []
    # |A: a full turn, slow at either end, the sheen sliding with it
    for i in range(n(100)):
        t = ease(i / (n(100) - 1))
        frames.append(frame(bg, cards["01g"], cards["back"], 2 * math.pi * t, -0.6 + 2.2 * t))
    for i in range(n(10)):
        frames.append(frames[-1])
    # a cut to each court and joker: a gentle sway with the light passing over
    for c in names[1:]:
        for i in range(n(34)):
            t = i / (n(34) - 1)
            frames.append(frame(bg, cards[c], cards["back"], math.radians(-24 + 48 * ease(t)), -0.5 + 1.9 * t))
    # back to |A, settling face on
    for i in range(n(30)):
        t = ease(i / (n(30) - 1))
        frames.append(frame(bg, cards["01g"], cards["back"], math.radians(-30 * (1 - t)), 1.6 - 1.0 * t))
    for i in range(n(20)):
        frames.append(frames[-1])
    fdir = os.path.join(tmp, "f")
    os.makedirs(fdir)
    for i, im in enumerate(frames):
        im.save(os.path.join(fdir, f"{i:04d}.png"))
    seq = os.path.join(fdir, "%04d.png")
    gif, mp4 = os.path.join(HERE, "showreel.gif"), os.path.join(HERE, "showreel.mp4")
    pal = os.path.join(tmp, "pal.png")
    subprocess.run([FFMPEG, "-y", "-loglevel", "error", "-framerate", str(FPS), "-i", seq, "-vf", "palettegen=max_colors=160:stats_mode=diff", pal], check=True)
    subprocess.run([FFMPEG, "-y", "-loglevel", "error", "-framerate", str(FPS), "-i", seq, "-i", pal,
                    "-lavfi", "paletteuse=dither=bayer:bayer_scale=4:diff_mode=rectangle", gif], check=True)
    subprocess.run([FFMPEG, "-y", "-loglevel", "error", "-framerate", str(FPS), "-i", seq, "-c:v", "libx264", "-pix_fmt", "yuv420p",
                    "-crf", "18", "-movflags", "+faststart", mp4], check=True)
    shutil.rmtree(tmp, ignore_errors=True)
    print(f"{len(frames)} frames -> {gif} ({os.path.getsize(gif) / 1e6:.1f} MB), {mp4} ({os.path.getsize(mp4) / 1e6:.1f} MB)")


if __name__ == "__main__":
    main()
