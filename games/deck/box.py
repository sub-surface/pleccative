"""The tuck box: a reverse-tuck carton for one deck of poker-size cards (63.5 x 88.9 mm), drawn flat with its
dieline. Solid lines are cuts, dashed lines are folds; the art bleeds 3 mm past every cut.

    python games/deck/box.py      # writes games/deck/box.svg (and box.png through Typst, for a look)

Panels, in mm: glue 12 | back 65 | side 17 | front 65 | side 17, all 91 high. The top lid and its tuck hang from
the back, the bottom lid and its tuck from the front; dust flaps on the sides at both ends.
"""
import math, os, subprocess, shutil
import make_deck as D

HERE = os.path.dirname(os.path.abspath(__file__))
GL, PW, SD, PH = 12, 65, 17, 91          # glue flap, panel width, side depth, panel height
LID, TUCK, DUST, BLEED, M = 17, 14, 13, 3, 8
NAVY, NAVY2 = "#18213f", "#2b3b70"
X = {"glue": M, "back": M + GL, "side1": M + GL + PW, "front": M + GL + PW + SD, "side2": M + GL + 2 * PW + SD}
Y0 = M + TUCK + LID                      # top of the body
WT, HT = M * 2 + GL + 2 * PW + 2 * SD, M * 2 + PH + 2 * (LID + TUCK)
U = PW / 250                             # card units to mm: the front and back panels are drawn as a card is


_clips = []


def panel(x, y, w, h, body, scale=1.0):
    """Place a panel's art at (x, y), clipped to its own w x h mm, so no ground spills onto its neighbours."""
    i = len(_clips)
    _clips.append(f'<clipPath id="p{i}"><rect x="{x}" y="{y}" width="{w}" height="{h}"/></clipPath>')
    return f'<g clip-path="url(#p{i})"><g transform="translate({x} {y}) scale({scale:.5f})">{body}</g></g>'


def navy_ground(w, h, glow=True):
    s = f'<rect x="-40" y="-40" width="{w + 80}" height="{h + 80}" fill="{NAVY}"/>'
    if glow:
        s += D.bayer((0, 0, w, h), lambda x, y: 0.85 * math.exp(-((x - w / 2) ** 2 + ((y - h * 0.56) / 1.3) ** 2) / (0.36 * w) ** 2), NAVY2, cell=2.4)
    return s


def front():
    """Front: the name in blackletter over the tripod medallion, the three suits under it."""
    w, h = 250, 350
    s = navy_ground(w, h)
    for R, amp, lobes, n, op in ((118, 6, 18, 12, 0.35), (88, 5, 15, 12, 0.45), (60, 4, 12, 10, 0.55)):
        s += D.rosette(125, 196, R, amp, lobes, n, D.GOLD, 0.32, op, sy=1.1)
    s += f'<rect x="12" y="12" width="226" height="326" fill="none" stroke="{D.GOLD}" stroke-width="1"/>'
    s += f'<rect x="16" y="16" width="218" height="318" fill="none" stroke="{D.GOLD}" stroke-width="0.4"/>'
    d, adv, top = D.letters("Pleccative", 0, 0, 54, D.TEXTURA)
    s += f'<path d="{d}" transform="translate({125 - adv / 2:.1f} 92)" fill="{D.GOLD}" stroke="#5a3f06" stroke-width="0.6"/>'
    s += D.text(125, 114, "A PACK OF CARDS IN THREE SIGNS", 8.6, "#f3e6c4", spacing=2.2)
    s += f'<circle cx="125" cy="196" r="34" fill="{NAVY}" stroke="{D.GOLD}" stroke-width="1.1"/><circle cx="125" cy="196" r="30" fill="none" stroke="{D.GOLD}" stroke-width="0.4"/>'
    s += D.tripod(125, 196, 22, width=3.6, hub=D.GOLD)
    for i, k in enumerate(D.ORDER):
        x = 125 + (i - 1) * 46
        s += f'<circle cx="{x}" cy="282" r="17" fill="{D.PAPER}" stroke="{D.GOLD}" stroke-width="1.2"/>' + D.pip(x, 282, k, 0.62)
    s += D.text(125, 318, "39 CARDS · 2 JOKERS", 7.4, D.GOLD, spacing=2)
    return s


def back():
    """Back: what the suits mean, in four lines and three cards' worth of arithmetic."""
    w, h = 250, 350
    s = f'<rect x="-40" y="-40" width="{w + 80}" height="{h + 80}" fill="{D.PAPER}"/>'
    s += D.stipple((0, 0, w, h), lambda x, y: 0.22 * math.exp(-((x - 125) ** 2 + (y - 175) ** 2) / 150 ** 2), "#c9b98a", cell=2.2, opacity=0.5)
    s += f'<rect x="12" y="12" width="226" height="326" fill="none" stroke="{NAVY}" stroke-width="1"/>'
    s += f'<rect x="16" y="16" width="218" height="318" fill="none" stroke="{NAVY}" stroke-width="0.4"/>'
    d, adv, _ = D.letters("Three signs", 0, 0, 34, D.TEXTURA)
    s += f'<path d="{d}" transform="translate({125 - adv / 2:.1f} 62)" fill="{NAVY}"/>'
    lines = ["Each suit is a sign, each card a number:", "the green seven is |7, seven on the green ray.",
             "One suit adds up. Different suits pull", "against each other; the larger wins", "by the difference."]
    for i, t in enumerate(lines):
        s += D.text(125, 88 + i * 13, t, 9, D.INK, italic=(i == 0))
    rows = [[("r", "+9"), ("", "⊕"), ("b", "−4"), ("", "="), ("r", "+5")],
            [("g", "|6"), ("", "⊕"), ("g", "|7"), ("", "="), ("g", "|13")],
            [("r", "+5"), ("", "⊕"), ("g", "|5"), ("", "⊕"), ("b", "−5"), ("", "="), ("", "0")]]
    for j, row in enumerate(rows):
        y, step = 186 + j * 30, 26 if len(row) > 5 else 32
        for i, (k, t) in enumerate(row):
            x = 125 + (i - (len(row) - 1) / 2) * step
            s += D.text(x, y, t, 15 if k else 13, D.SUITS[k][1] if k else D.INK, weight="700" if k else "400")
    s += D.text(125, 276, "and three of a rank, one of each suit, make nothing.", 8.6, D.INK, italic=True)
    s += f'<path d="M 60 296 L 190 296" stroke="{NAVY}" stroke-width="0.5"/>'
    s += D.text(125, 312, "PLECCATIVE · MMXXVI", 7, NAVY, spacing=2)
    s += D.text(125, 324, "triaxial numbers, with proofs, at the website", 6.4, "#6b6550", italic=True)
    return s


def side(w, h):
    """A side, drawn sideways: the name running up it between two tripods."""
    s = navy_ground(w, h, glow=False)
    s += f'<rect x="1.4" y="1.4" width="{w - 2.8}" height="{h - 2.8}" fill="none" stroke="{D.GOLD}" stroke-width="0.25"/>'
    d, adv, top = D.letters("Pleccative", 0, 0, 9, D.TEXTURA)
    s += f'<path d="{d}" transform="translate({w / 2 + top / 2 - 0.6:.2f} {h / 2 + adv / 2:.2f}) rotate(-90)" fill="{D.GOLD}"/>'
    for y in (9, h - 9):
        s += D.tripod(w / 2, y, 3.2, width=0.8, hub=D.GOLD)
    return s


def lid(w, h, k=None):
    s = navy_ground(w, h, glow=False)
    s += f'<rect x="1.4" y="1.4" width="{w - 2.8}" height="{h - 2.8}" fill="none" stroke="{D.GOLD}" stroke-width="0.25"/>'
    s += "".join(f'<circle cx="{w / 2 + (i - 1) * 9}" cy="{h / 2}" r="3" fill="{D.SUITS[kk][1]}" stroke="{D.GOLD}" stroke-width="0.35"/>' for i, kk in enumerate(D.ORDER))
    return s


def main():
    art, cut, fold = "", [], []
    xb, xf, x1, x2 = X["back"], X["front"], X["side1"], X["side2"]
    yb = Y0 + PH
    # body panels
    art += f'<rect width="{WT}" height="{HT}" fill="{NAVY}"/>'  # the bleed, under everything
    art += panel(xb, Y0, PW, PH, back(), U)
    art += panel(xf, Y0, PW, PH, front(), U)
    for x in (x1, x2):
        art += panel(x, Y0, SD, PH, side(SD, PH))
    art += f'<rect x="{X["glue"] - BLEED}" y="{Y0}" width="{GL + BLEED}" height="{PH}" fill="{D.PAPER}"/>'
    # the lids and tucks: top on the back, bottom on the front
    art += panel(xb, Y0 - LID, PW, LID, lid(PW, LID))
    art += f'<rect x="{xb}" y="{Y0 - LID - TUCK - BLEED}" width="{PW}" height="{TUCK + BLEED}" fill="{NAVY}"/>'
    art += panel(xf, yb, PW, LID, lid(PW, LID))
    art += f'<rect x="{xf}" y="{yb + LID}" width="{PW}" height="{TUCK + BLEED}" fill="{NAVY}"/>'
    for x in (x1, x2):
        art += f'<rect x="{x}" y="{Y0 - DUST - BLEED}" width="{SD}" height="{DUST + BLEED}" fill="{NAVY}"/>'
        art += f'<rect x="{x}" y="{yb}" width="{SD}" height="{DUST + BLEED}" fill="{NAVY}"/>'

    # the outline: one closed cut round everything, with rounded tucks and a thumb notch on the front's top edge
    r = 5
    def tuck_up(x, y):          # tuck above (x, y) .. (x + PW, y)
        return f"L {x} {y} L {x + 1} {y - TUCK + r} Q {x + 1.5} {y - TUCK} {x + r + 1} {y - TUCK} L {x + PW - r - 1} {y - TUCK} Q {x + PW - 1.5} {y - TUCK} {x + PW - 1} {y - TUCK + r} L {x + PW} {y}"
    def tuck_down(x, y):        # tuck below, drawn right to left
        return f"L {x + PW} {y} L {x + PW - 1} {y + TUCK - r} Q {x + PW - 1.5} {y + TUCK} {x + PW - r - 1} {y + TUCK} L {x + r + 1} {y + TUCK} Q {x + 1.5} {y + TUCK} {x + 1} {y + TUCK - r} L {x} {y}"
    def dust_up(x):
        return f"L {x} {Y0} L {x + 1} {Y0 - DUST + 3} L {x + 4} {Y0 - DUST} L {x + SD - 1} {Y0 - DUST} L {x + SD} {Y0 - 4} L {x + SD} {Y0}"
    def dust_down(x):
        return f"L {x + SD} {yb} L {x + SD - 1} {yb + DUST - 3} L {x + SD - 4} {yb + DUST} L {x + 1} {yb + DUST} L {x} {yb + 4} L {x} {yb}"
    g = X["glue"]
    notch = f"L {xf + PW / 2 - 9} {Y0} A 9 7 0 0 0 {xf + PW / 2 + 9} {Y0}"
    outline = (f"M {g} {Y0 + 5} L {xb} {Y0} L {xb} {Y0 - LID} " + tuck_up(xb, Y0 - LID) + f" L {xb + PW} {Y0} "
               + dust_up(x1) + " " + notch + f" L {xf + PW} {Y0} " + dust_up(x2) + f" L {x2 + SD} {yb} "
               + dust_down(x2) + f" L {xf + PW} {yb} L {xf + PW} {yb + LID} " + tuck_down(xf, yb + LID) + f" L {xf} {yb} "
               + dust_down(x1) + f" L {xb + PW} {yb} L {xb} {yb} L {g} {yb - 5} Z")
    folds = [(xb, Y0, xb, yb), (x1, Y0, x1, yb), (xf, Y0, xf, yb), (x2, Y0, x2, yb),
             (xb, Y0, xb + PW, Y0), (xb, Y0 - LID, xb + PW, Y0 - LID), (x1, Y0, x1 + SD, Y0), (x2, Y0, x2 + SD, Y0),
             (xf, yb, xf + PW, yb), (xf, yb + LID, xf + PW, yb + LID), (x1, yb, x1 + SD, yb), (x2, yb, x2 + SD, yb), (xb, yb, xb + PW, yb)]
    lines = "".join(f'<path d="M {a} {b} L {c} {d}"/>' for a, b, c, d in folds)
    out = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{WT}mm" height="{HT}mm" viewBox="0 0 {WT} {HT}">'
           f'<defs>{"".join(_clips)}{D.FILTERS}</defs>'
                      f'<g id="art">{art}</g>'
           f'<g id="cut" fill="none" stroke="#e0218a" stroke-width="0.3"><path d="{outline}"/></g>'
           f'<g id="fold" fill="none" stroke="#1fa0e0" stroke-width="0.25" stroke-dasharray="1.6 1">{lines}</g>'
           f'<text x="{M}" y="{HT - 2.5}" font-size="2.6" font-family="sans-serif" fill="#888">PLECCATIVE TUCK BOX · cut magenta, fold cyan dashes, 3 mm bleed · {WT} x {HT} mm</text>'
           "</svg>")
    with open(os.path.join(HERE, "box.svg"), "w", encoding="utf8") as f:
        f.write(out)
    typst = shutil.which("typst") or os.path.expanduser("~/AppData/Local/Microsoft/WinGet/Links/typst.exe")
    tmp = os.path.join(HERE, "_box.typ")
    with open(tmp, "w", encoding="utf8") as f:
        f.write('#set page(width: auto, height: auto, margin: 0pt)\n#image("box.svg")\n')
    try:
        subprocess.run([typst, "compile", "_box.typ", "box.png", "--ppi", "160"], cwd=HERE, check=True)
    finally:
        os.remove(tmp)
    print(f"box.svg {WT} x {HT} mm")


if __name__ == "__main__":
    main()
