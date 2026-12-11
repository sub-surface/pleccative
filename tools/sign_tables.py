"""sign_tables.py -- pictures of Leon's sign tables with many signs, for paper/triaxial.typ (Leon's tables).

    python tools/sign_tables.py      writes paper/figures/tables/*.png and figures/tables/power-tower.gif, and
                                     compiles paper/figures/tables/tiling.typ to tiling.png (if typst is installed)

Colour is the direction of the turn: hue 0 (red) is +, a third (green) is -, two thirds (blue) is |.
The power table: row n, column a, entry the sign of a^n, which is n*a turns out of N.
"""
import colorsys, os, shutil, subprocess
import numpy as np
from PIL import Image, ImageDraw, ImageFont

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
OUT = os.path.join(ROOT, "paper", "figures", "tables")
SIZE = 486                                     # 2 * 3^5: every 3^k up to 243 scales by a whole number


def hue_lut(steps=1024):
    return np.array([[int(255 * c) for c in colorsys.hsv_to_rgb(i / steps, 0.85, 1.0)] for i in range(steps)], np.uint8)


LUT = hue_lut()


def picture(T, N, size=SIZE):
    """A table of turns (whole numbers mod N) as a size x size RGB image, cells drawn as blocks."""
    rgb = LUT[(T * len(LUT)) // N]
    return Image.fromarray(rgb, "RGB").resize((size, size), Image.NEAREST)


def power(N):
    a = np.arange(N)
    return (a[:, None] * a[None, :]) % N            # row n, column a


def font(px):
    for f in ("arial.ttf", "DejaVuSans.ttf"):
        try:
            return ImageFont.truetype(f, px)
        except OSError:
            pass
    return ImageFont.load_default()


def labelled(img, text, sub=""):
    w, h = img.size
    out = Image.new("RGB", (w, h + 58), "white")
    out.paste(img, (0, 58))
    d = ImageDraw.Draw(out)
    d.text((8, 4), text, fill="black", font=font(26))
    d.text((8, 33), sub, fill=(90, 90, 90), font=font(17))
    return out


def tower_ns():
    """Every N from 3 to 81, then every third up to 3^5 = 243 (past that a cell is smaller than a pixel and the
    picture shows the screen's own moire). The powers of 3 are the levels of the eta tower."""
    return list(range(3, 82)) + list(range(84, 244, 3))


def main():
    os.makedirs(OUT, exist_ok=True)
    # 1. the animation
    frames, durations = [], []
    for N in tower_ns():
        k = round(np.log(N) / np.log(3))
        tower = 3 ** k == N
        sub = f"= 3^{k}: a level of the eta tower" if tower else "(not a power of 3: off the tower)"
        frames.append(labelled(picture(power(N), N, 486), f"powers on {N} signs", sub).quantize(colors=128, dither=Image.NONE))
        durations.append(1400 if tower else (90 if N <= 81 else 60))
    frames[0].save(os.path.join(OUT, "power-tower.gif"), save_all=True, append_images=frames[1:],
                   duration=durations, loop=0, optimize=True)
    # 2. the still strip of the tower, for the document
    for N in (3, 9, 27, 81, 243):
        picture(power(N), N, 243).save(os.path.join(OUT, f"power-{N}.png"))
    # 3. adding the power table to itself, at 81 signs: k copies = row n moved to row k*n
    N = 81
    for k in (2, 3, 4):
        picture((k * power(N)) % N, N, 243).save(os.path.join(OUT, f"power-81-times-{k}.png"))
    # 4. roots: the sign of a^(1/n) for the exponents n that 3 doesn't divide (row n is row n^-1 of the power table)
    units = [n for n in range(N) if n % 3]
    R = np.array([(pow(n, -1, N) * np.arange(N)) % N for n in units])
    rgb = LUT[(R * len(LUT)) // N]
    Image.fromarray(rgb, "RGB").resize((243, 162), Image.NEAREST).save(os.path.join(OUT, "roots-81.png"))
    E = power(N)
    Image.fromarray(LUT[(E[units] * len(LUT)) // N], "RGB").resize((243, 162), Image.NEAREST).save(
        os.path.join(OUT, "powers-81-units.png"))
    # 5. the tiling figure, laid out in Typst
    typst = shutil.which("typst")
    if typst:
        subprocess.run([typst, "compile", os.path.join(OUT, "tiling.typ"), os.path.join(OUT, "tiling.png"), "--ppi", "200"], check=True)
    print("wrote", OUT, f"({len(frames)} frames)")


if __name__ == "__main__":
    main()
