"""Raster the deck for games: every card as a WebP at 2x (500 x 700), and one sprite sheet at 1x.

The SVGs carry filters (grain, mottle, wobble) that are slow to draw live; a game wants flat pictures.
Typst draws each card on its own page; Pillow saves them as WebP and packs the sheet.

    python games/deck/raster.py            # writes games/deck/png/ and site/public/cards/
Sheet layout (deck.webp, 250 x 350 cells): rows + | −, columns ranks 1..13; row 4: back, joker-zero, joker-bracket.
"""
import os, subprocess, shutil, json
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "png")
SITE = os.path.join(HERE, "..", "..", "site", "public", "cards")
TYPST = shutil.which("typst") or os.path.expanduser("~/AppData/Local/Microsoft/WinGet/Links/typst.exe")
ORDER = ["r", "g", "b"]
NAMES = [f"{n:02d}{k}" for k in ORDER for n in range(1, 14)] + ["back", "joker-zero", "joker-bracket"]
W, H = 250, 350


def main():
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(SITE, exist_ok=True)
    tmp = os.path.join(HERE, "_pages.typ")
    with open(tmp, "w", encoding="utf8") as f:
        f.write(f"#set page(width: {W}pt, height: {H}pt, margin: 0pt)\n")
        f.write("#(" + ", ".join(f'"{c}"' for c in NAMES) + ",).map(c => image(\"cards/\" + c + \".svg\", width: 100%, height: 100%)).join(pagebreak())\n")
    try:
        # 144 ppi on a 250 pt page gives 500 px
        subprocess.run([TYPST, "compile", "_pages.typ", os.path.join("png", "_p{0p}.png"), "--ppi", "144"], cwd=HERE, check=True)
    finally:
        os.remove(tmp)
    sheet = Image.new("RGBA", (13 * W, 4 * H), (0, 0, 0, 0))
    for i, c in enumerate(NAMES):
        page = os.path.join(OUT, f"_p{i + 1:02d}.png")
        im = Image.open(page).convert("RGBA")
        os.remove(page)
        im.save(os.path.join(OUT, f"{c}.png"), optimize=True)
        im.save(os.path.join(SITE, f"{c}.webp"), quality=82, method=6)
        small = im.resize((W, H), Image.LANCZOS)
        r, col = (i // 13, i % 13) if i < 39 else (3, i - 39)
        sheet.paste(small, (col * W, r * H))
    sheet.save(os.path.join(SITE, "deck.webp"), quality=80, method=6)
    with open(os.path.join(SITE, "deck.json"), "w", encoding="utf8") as f:
        json.dump({"cell": [W, H], "cards": {c: [(i % 13 if i < 39 else i - 39) * W, (i // 13 if i < 39 else 3) * H] for i, c in enumerate(NAMES)}}, f)
    print(f"{len(NAMES)} cards -> {OUT} and {SITE}")


if __name__ == "__main__":
    main()
