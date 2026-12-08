"""make_deck.py -- the triaxial deck: three suits (+, |, -), ranks 1-13, two jokers, one back.

    python games/deck/make_deck.py            write games/deck/cards/*.svg
    python games/deck/make_deck.py 13 r       write one card only (rank, suit r|g|b), for checking

A card is a triaxial number: a sign (the suit) and a magnitude (the rank). Cards are 250 x 350 units
(2.5 x 3.5 in, poker size). The look follows printed playing cards: flat colours with black linework, solid
pips with an engraved highlight, court figures reflected through the centre, and guilloche on the aces and back.

The courts carry the mathematics as their attributes: the King's sceptre ends in the tripod, the Queen holds a
flower with one petal per ray, the Jack (the Separator) holds a pair of dividers, and the jester's cap has
three tails, one per ray.
"""
import math, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "cards")
W, H = 250, 350
FONT = "'Palatino Linotype', 'TeX Gyre Pagella', Palatino, Georgia, serif"
INK, PAPER, GOLD, GOLD_D, FLESH, WHITE = "#1b1a1f", "#fffdf6", "#e9b52f", "#a77a12", "#f6dcc0", "#fffefa"
LW = 0.85  # the linework
# key: sign, colour, dark, tint, tripod direction (degrees, y up)
SUITS = {
    "r": ("+", "#d9262d", "#8e1218", "#fbe6e2", 30),
    "g": ("|", "#13914a", "#0a5a2d", "#e1f2e6", -90),
    "b": ("−", "#2257d6", "#13317f", "#e3eafb", 150),
}
ORDER = ["r", "g", "b"]
RANK = {1: "A", 11: "J", 12: "Q", 13: "K"}
COURT = {11: ("Jack", "the Separator"), 12: ("Queen", "of the three petals"), 13: ("King", "of the tripod")}


def tern(n):
    d = []
    while n:
        d.append("012"[n % 3]); n //= 3
    return "".join(reversed(d)) + "₃"


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def text(x, y, s, size, fill=INK, anchor="middle", weight="400", italic=False, spacing=0, extra=""):
    st = ' font-style="italic"' if italic else ""
    sp = f' letter-spacing="{spacing}"' if spacing else ""
    return (f'<text x="{x:.1f}" y="{y:.1f}" font-family="{FONT}" font-size="{size}" font-weight="{weight}"{st}{sp} '
            f'fill="{fill}" text-anchor="{anchor}" {extra}>{esc(s)}</text>')


def P(pts, close=True):
    return "M " + " L ".join(f"{x:.2f} {y:.2f}" for x, y in pts) + (" Z" if close else "")


def rot(p, deg):
    a = math.radians(deg)
    return (p[0] * math.cos(a) - p[1] * math.sin(a), p[0] * math.sin(a) + p[1] * math.cos(a))


def ray_vec(k, r):
    a = math.radians(SUITS[k][4])
    return (r * math.cos(a), -r * math.sin(a))


# ------------------------------------------------------------------------------------------------ pips
T_, F_, L_, E_, C_ = 3.0, 5.7, 16.5, 10.5, 2.3  # bar half-thickness, end half-width, half-length, where the flare starts, end hollow


def _bar(vertical):
    t, f, L, e, c = T_, F_, L_, E_, C_
    pts = f"M {-t} {-e} L {-f} {-L} Q 0 {-L + c} {f} {-L} L {t} {-e} L {t} {e} L {f} {L} Q 0 {L - c} {-f} {L} L {-t} {e} Z"
    if vertical:
        return pts
    return re.sub(r"(-?[\d.]+) (-?[\d.]+)", lambda m: f"{m.group(2)} {m.group(1)}", pts)


def pip_path(k):
    """The suit marks are the signs themselves, cut like type: − is a bar with flared, hollowed ends, | the same
    bar upright, and + the two crossed (so + is | and − together)."""
    sg = SUITS[k][0]
    if sg == "|":
        return _bar(True)
    if sg == "−":
        return _bar(False)
    t, f, L, e, c = T_, F_ * 0.93, L_ * 0.93, E_ * 0.93, C_
    return (f"M {-t} {-e} L {-f} {-L} Q 0 {-L + c} {f} {-L} L {t} {-e} L {t} {-t} L {e} {-t} L {L} {-f} Q {L - c} 0 {L} {f} "
            f"L {e} {t} L {t} {t} L {t} {e} L {f} {L} Q 0 {L - c} {-f} {L} L {-t} {e} L {-t} {t} L {-e} {t} L {-L} {f} "
            f"Q {-L + c} 0 {-L} {-f} L {-e} {-t} L {-t} {-t} Z")


def pip(x, y, k, size=1.0, rot_=0):
    """A solid pip, printed in one ink (mottled), with a fine engraved highlight down the upper or left side."""
    col = SUITS[k][1]
    sg = SUITS[k][0]
    t = T_ - 1.3
    hl = {"|": f"M {-t} {-E_ + 1} L {-t} {E_ - 1}", "−": f"M {-E_ + 1} {-t} L {E_ - 1} {-t}",
          "+": f"M {-t} {-E_ + 1} L {-t} {-T_ - 0.6} M {-E_ + 1} {-t} L {-T_ - 0.6} {-t}"}[sg]
    return (f'<g transform="translate({x:.1f},{y:.1f}) rotate({rot_}) scale({size})" filter="url(#mottle)">'
            f'<path d="{pip_path(k)}" fill="{col}"/>'
            f'<path d="{hl}" fill="none" stroke="#fff" stroke-opacity="0.6" stroke-width="{0.75 / max(size, .6):.2f}" stroke-linecap="round"/></g>')


# ------------------------------------------------------------------------------------------------ guilloche
def rosette(cx, cy, R, amp, lobes, n, col, width=0.35, opacity=1.0, sy=1.0, twist=1):
    """n phase-shifted sine rings: the engraved lattice on banknotes."""
    out = ""
    for j in range(n):
        ph = 2 * math.pi * j / n
        pts = []
        for i in range(0, 721):
            t = 2 * math.pi * i / 720
            r = R + amp * math.sin(lobes * t + ph * twist)
            pts.append((cx + r * math.cos(t), cy + sy * r * math.sin(t)))
        out += f'<path d="{P(pts)}" fill="none" stroke="{col}" stroke-width="{width}" stroke-opacity="{opacity}"/>'
    return out


def tripod(cx, cy, r, width=3, hub=INK, faint=None, only=None):
    s = ""
    for k in ORDER:
        dx, dy = ray_vec(k, r)
        c = SUITS[k][1] if (only is None or only == k) else (faint or "#cfcfd4")
        s += f'<line x1="{cx}" y1="{cy}" x2="{cx + dx:.1f}" y2="{cy + dy:.1f}" stroke="{c}" stroke-width="{width}" stroke-linecap="round"/>'
    if hub:
        s += f'<circle cx="{cx}" cy="{cy}" r="{width * 0.85:.2f}" fill="{hub}"/>'
    return s


# ------------------------------------------------------------------------------------------------ the card
# The print: a hand-cut keyline plate (a little wobble), a colour plate laid down separately (slightly out of
# register, ink a little uneven), on a warm card stock with a faint grain.
FILTERS = """
<filter id="wob" x="-4%" y="-4%" width="108%" height="108%"><feTurbulence type="fractalNoise" baseFrequency="0.075" numOctaves="2" seed="11" result="n"/>
  <feDisplacementMap in="SourceGraphic" in2="n" scale="1.15" xChannelSelector="R" yChannelSelector="G"/></filter>
<filter id="mottle" x="-4%" y="-4%" width="108%" height="108%"><feTurbulence type="fractalNoise" baseFrequency="0.9" numOctaves="2" seed="5" result="n"/>
  <feColorMatrix in="n" type="matrix" values="0 0 0 0 0  0 0 0 0 0  0 0 0 0 0  0.32 0 0 0 0.8" result="a"/>
  <feComposite in="SourceGraphic" in2="a" operator="in"/></filter>
<filter id="grain" x="0" y="0" width="100%" height="100%"><feTurbulence type="fractalNoise" baseFrequency="1.6" numOctaves="2" seed="7"/>
  <feColorMatrix type="matrix" values="0 0 0 0 0.32  0 0 0 0 0.25  0 0 0 0 0.14  0 0 0 -0.42 0.25"/></filter>
"""


def plates(body, dx=0.8, dy=0.5):
    """Split a drawing into its two plates. The colour plate is every fill (no lines), shifted off register and
    mottled; the keyline plate is every line plus the solid black, wobbled. Text stays on the keyline plate."""
    white = r'<text[^>]*fill="#(?:fff|ffffff)"[^>]*>.*?</text>'
    colour = re.sub(r"<text(?![^>]*fill=\"#(?:fff|ffffff)\")[^>]*>.*?</text>", "", body, flags=re.S)
    colour = re.sub(r'stroke="[^"]*"', 'stroke="none"', colour)
    # The black plate is a complete line drawing on white, overprinted: white multiplies to nothing, so the plate
    # hides the lines it should (a beard covers the chin's outline) and leaves the colour beneath untouched.
    key = re.sub(r'<(?!text)(\w+)([^>]*?) fill="(?!none|#1b1a1f)[^"]*"', r'<\1\2 fill="#ffffff"', body)
    key = re.sub(r' fill-opacity="[^"]*"', "", re.sub(white, "", key, flags=re.S))
    return (f'<g transform="translate({dx},{dy})" filter="url(#mottle)">{colour}</g>'
            f'<g style="mix-blend-mode:multiply" filter="url(#wob)">{key}</g>')


def svg(inner, defs=""):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W * 2}" height="{H * 2}">'
            f'<defs>{FILTERS}{defs}<clipPath id="card"><rect x="0.6" y="0.6" width="{W - 1.2}" height="{H - 1.2}" rx="4"/></clipPath></defs>'
            f'<rect x="0.6" y="0.6" width="{W - 1.2}" height="{H - 1.2}" rx="4" fill="{PAPER}"/>'
            f'<g clip-path="url(#card)"><rect width="{W}" height="{H}" filter="url(#grain)"/></g>'
            f'{inner}'
            f'<rect x="0.6" y="0.6" width="{W - 1.2}" height="{H - 1.2}" rx="4" fill="none" stroke="#b5b0a3" stroke-width="1.1"/></svg>')


# ------------------------------------------------------------------------------------------------ dithering
def halftone(clip_d, box, shade, col, uid, pitch=2.5, ang=30, opacity=1.0):
    """An amplitude-modulated screen: a rotated grid of dots whose radius follows shade(x, y) in [0, 1],
    clipped to clip_d. The way printed cards shade a robe or a cheek with a single ink."""
    x0, y0, x1, y1 = box
    a = math.radians(ang)
    ca, sa = math.cos(a), math.sin(a)
    cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
    R = math.hypot(x1 - x0, y1 - y0) / 2 + pitch
    out = []
    n = int(R / pitch) + 1
    for i in range(-n, n + 1):
        for j in range(-n, n + 1):
            u, v = i * pitch, j * pitch
            x, y = cx + u * ca - v * sa, cy + u * sa + v * ca
            if not (x0 - pitch < x < x1 + pitch and y0 - pitch < y < y1 + pitch):
                continue
            val = max(0.0, min(1.0, shade(x, y)))
            r = 0.56 * pitch * math.sqrt(val)
            if r > 0.12:
                out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r:.2f}"/>')
    return (f'<clipPath id="ht{uid}"><path d="{clip_d}"/></clipPath>'
            f'<g clip-path="url(#ht{uid})" fill="{col}" fill-opacity="{opacity}">{"".join(out)}</g>')


def stipple(box, value, col, cell=1.7, opacity=1.0):
    """Floyd–Steinberg error diffusion: a continuous tone value(x, y) in [0, 1] becomes a field of equal dots."""
    x0, y0, x1, y1 = box
    nx, ny = int((x1 - x0) / cell), int((y1 - y0) / cell)
    err = [[0.0] * (nx + 2) for _ in range(ny + 2)]
    out = []
    for j in range(ny):
        for i in range(nx):
            x, y = x0 + (i + 0.5) * cell, y0 + (j + 0.5) * cell
            v = value(x, y) + err[j][i]
            on = v > 0.5
            e = v - (1.0 if on else 0.0)
            err[j][i + 1] += e * 7 / 16
            err[j + 1][i - 1 if i else 0] += e * 3 / 16
            err[j + 1][i] += e * 5 / 16
            err[j + 1][i + 1] += e * 1 / 16
            if on:
                out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{cell * 0.36:.2f}"/>')
    return f'<g fill="{col}" fill-opacity="{opacity}">{"".join(out)}</g>'


BAYER = [[0, 8, 2, 10], [12, 4, 14, 6], [3, 11, 1, 9], [15, 7, 13, 5]]


def bayer(box, value, col, cell=2.2):
    """Ordered (Bayer 4 x 4) dithering: cell (i, j) is inked when value exceeds its threshold. Runs along a row
    are merged into one rectangle."""
    x0, y0, x1, y1 = box
    nx, ny = int((x1 - x0) / cell), int((y1 - y0) / cell)
    out = []
    for j in range(ny):
        run = None
        for i in range(nx + 1):
            on = i < nx and value(x0 + (i + 0.5) * cell, y0 + (j + 0.5) * cell) > (BAYER[j % 4][i % 4] + 0.5) / 16
            if on and run is None:
                run = i
            if not on and run is not None:
                out.append(f'<rect x="{x0 + run * cell:.2f}" y="{y0 + j * cell:.2f}" width="{(i - run) * cell + 0.05:.2f}" height="{cell + 0.05:.2f}"/>')
                run = None
    return f'<g fill="{col}">{"".join(out)}</g>'


# ------------------------------------------------------------------------------------------------ blackletter
# The indices are set in blackletter, converted to outlines so the cards need no installed fonts: Pirata One
# (a condensed textura) for A, J, Q, K, and Grenze Gotisch (bold) for the digits. Both are under the SIL Open
# Font License; the fonts and their licences are in fonts/. (True Fraktur was tried first, but its A and J
# read as U and I to most people.)
_FONTS = {}


def _font(name):
    if name not in _FONTS:
        from fontTools.ttLib import TTFont
        t = TTFont(os.path.join(HERE, "fonts", name))
        if "fvar" in t:
            from fontTools.varLib import instancer
            t = instancer.instantiateVariableFont(t, {"wght": 700})
        _FONTS[name] = t
    return _FONTS[name]


def letters(s_, x, y, size, font):
    """Outlines of the string s_ with its baseline at (x, y); returns (path data, advance width, height above
    the baseline)."""
    from fontTools.pens.svgPathPen import SVGPathPen
    from fontTools.pens.transformPen import TransformPen
    from fontTools.pens.boundsPen import BoundsPen
    f = _font(font)
    gs, cmap, sc = f.getGlyphSet(), f.getBestCmap(), size / f["head"].unitsPerEm
    d, cx, top = "", x, 0.0
    for ch in s_:
        g = gs[cmap[ord(ch)]]
        pen = SVGPathPen(gs)
        g.draw(TransformPen(pen, (sc, 0, 0, -sc, cx, y)))
        bp = BoundsPen(gs)
        g.draw(bp)
        if bp.bounds:
            top = max(top, bp.bounds[3] * sc)
        d += pen.getCommands() + " "
        cx += g.width * sc
    return d, cx - x, top


TEXTURA, GOTHIC = "PirataOne-Regular.ttf", "GrenzeGotisch.ttf"


def index(label, k, n):
    """A signed index, read like a number: the suit's sign (the pip itself, sized to the rank) then the rank in
    blackletter, with the rank in base 3 beneath. Turned half round in the bottom-right."""
    col = SUITS[k][1]
    font, size = (TEXTURA, 30) if label.isalpha() else (GOTHIC, 27)
    base, x0 = 36, 7.5
    sc = 0.4
    vertical = SUITS[k][0] == "|"
    sw = 2 * (F_ if vertical else L_) * sc  # the sign's width
    d, w, cap = letters(label, 0, 0, size, font)
    squeeze = min(1.0, 25.5 / w)  # keep "10" inside the corner
    one = pip(x0 + sw / 2, base - cap / 2, k, sc)
    gap = 3.4 if vertical else 1.8
    one += (f'<g filter="url(#mottle)"><path transform="translate({x0 + sw + gap:.2f},{base}) scale({squeeze:.3f} 1)" '
            f'd="{d}" fill="{col}"/></g>')
    one += text(x0 + 0.5, base + 13, tern(n), 7.6, col, anchor="start", extra='fill-opacity="0.8"')
    return one + f'<g transform="rotate(180 {W / 2} {H / 2})">{one}</g>'


COLS, TOP, BOT = [80, 125, 170], 70, 280
LAYOUT = {
    2: [(1, 0), (1, 1)],
    3: [(1, 0), (1, .5), (1, 1)],
    4: [(0, 0), (2, 0), (0, 1), (2, 1)],
    5: [(0, 0), (2, 0), (1, .5), (0, 1), (2, 1)],
    6: [(0, 0), (2, 0), (0, .5), (2, .5), (0, 1), (2, 1)],
    7: [(0, 0), (2, 0), (1, .25), (0, .5), (2, .5), (0, 1), (2, 1)],
    8: [(0, 0), (2, 0), (1, .25), (0, .5), (2, .5), (1, .75), (0, 1), (2, 1)],
    9: [(0, 0), (2, 0), (0, 1 / 3), (2, 1 / 3), (1, .5), (0, 2 / 3), (2, 2 / 3), (0, 1), (2, 1)],
    10: [(0, 0), (2, 0), (1, 1 / 6), (0, 1 / 3), (2, 1 / 3), (0, 2 / 3), (2, 2 / 3), (1, 5 / 6), (0, 1), (2, 1)],
}


def number_card(n, k):
    body = index(str(n), k, n)
    for c, f in LAYOUT[n]:
        body += pip(COLS[c], TOP + f * (BOT - TOP), k, 1.12, 180 if f > 0.5 else 0)
    return svg(body)


def laurel(cx, cy, R, col, dark, a0=-62, a1=232, step=13):
    """Two laurel branches climbing a circle from a bow at the bottom; leaves alternate either side of the stem."""
    s = ""
    for side in (-1, 1):
        pts = []
        for i in range(0, 61):
            a = math.radians(270 + side * (i / 60) * (270 - a0 - 90 + 28))
            pts.append((cx + R * math.cos(a), cy - R * math.sin(a)))
        s += f'<path d="{P(pts, False)}" fill="none" stroke="{dark}" stroke-width="0.9"/>'
        for j, t in enumerate(range(3, 60, 3)):
            (x0, y0), (x1, y1) = pts[t], pts[t + 1]
            ang = math.degrees(math.atan2(y1 - y0, x1 - x0))
            out = 1 if j % 2 == 0 else -1
            size = 1.45 - 0.5 * t / 60
            s += (f'<g transform="translate({x0:.1f},{y0:.1f}) rotate({ang + out * 38 * side:.1f}) scale({size:.2f})">'
                  f'<path d="M 0 0 Q 4.5 -3.2 10 0 Q 4.5 3.2 0 0 Z" fill="{col}" stroke="{dark}" stroke-width="0.5"/>'
                  f'<path d="M 1 0 L 8.6 0" stroke="#fff" stroke-opacity="0.5" stroke-width="0.4"/></g>')
        bx, by = pts[-1]
        s += f'<circle cx="{bx:.1f}" cy="{by:.1f}" r="1.7" fill="{GOLD}" stroke="{INK}" stroke-width="0.5"/>'
    # the bow
    s += (f'<path d="M {cx} {cy + R} q -9 -5 -11 1 q 2 6 11 -1 q 9 -5 11 1 q -2 6 -11 -1 Z" fill="{GOLD}" stroke="{INK}" stroke-width="0.6"/>'
          f'<path d="M {cx - 1} {cy + R + 1} l -6 9 M {cx + 1} {cy + R + 1} l 6 9" stroke="{GOLD_D}" stroke-width="1.6" stroke-linecap="round"/>')
    return s


def banner(cx, cy, w, label, col, dark, size=9.5, sag=4):
    """A ribbon with folded tails, the face bowed slightly downward."""
    h, x0, x1 = 13, cx - w / 2, cx + w / 2
    s = ""
    for sx in (-1, 1):
        ex = cx + sx * (w / 2 + 14)
        ix = cx + sx * (w / 2 - 4)
        s += (f'<path d="M {ix} {cy - h / 2 + 5} L {ex} {cy - h / 2 + 5} L {ex - sx * 6} {cy + 5} L {ex} {cy + h / 2 + 5} L {ix} {cy + h / 2 + 5} Z" '
              f'fill="{dark}" stroke="{INK}" stroke-width="0.6"/>')
    s += (f'<path d="M {x0} {cy - h / 2} Q {cx} {cy - h / 2 + sag} {x1} {cy - h / 2} L {x1} {cy + h / 2} Q {cx} {cy + h / 2 + sag} {x0} {cy + h / 2} Z" '
          f'fill="{col}" stroke="{INK}" stroke-width="0.7"/>')
    s += (f'<path d="M {x0 + 3} {cy - h / 2 + 2} Q {cx} {cy - h / 2 + sag + 2} {x1 - 3} {cy - h / 2 + 2} M {x0 + 3} {cy + h / 2 - 2} Q {cx} {cy + h / 2 + sag - 2} {x1 - 3} {cy + h / 2 - 2}" '
          f'fill="none" stroke="#fff" stroke-opacity="0.45" stroke-width="0.4"/>')
    s += text(cx, cy + sag / 2 + size * 0.36, label, size, "#fff", weight="700", spacing=2.2)
    return s


def ace(k):
    """The ace: the unit of its suit, in a medallion of guilloche inside a laurel, crowned, under a banner."""
    col, dark, tint = SUITS[k][1], SUITS[k][2], SUITS[k][3]
    unit = {"r": ("+1", "the identity of ⊗"), "g": ("|1", "a third of a turn"), "b": ("−1", "−1 ⊗ −1 = |1")}[k]
    cx, cy = 125, 158
    body = index("A", k, 1)
    # a glow behind the medallion, stippled by error diffusion: a ring of tone that fades both ways
    def glow(x, y):
        r = math.hypot(x - cx, y - cy)
        return 0 if r < 33 else 0.34 * math.exp(-((r - 58) / 27) ** 2)
    body += stipple((cx - 98, cy - 98, cx + 98, cy + 98), glow, col, cell=1.55, opacity=0.55)
    body += plates(laurel(cx, cy, 64, "#4f8f3f" if k != "g" else "#7a9a2a", "#2d5a24"))
    body += rosette(cx, cy, 49, 4.5, 13, 16, col, 0.3, 0.7)
    body += rosette(cx, cy, 38, 2.6, 9, 12, dark, 0.28, 0.6)
    body += f'<circle cx="{cx}" cy="{cy}" r="31" fill="{PAPER}" stroke="{INK}" stroke-width="0.9"/>'
    body += f'<circle cx="{cx}" cy="{cy}" r="28.2" fill="none" stroke="{col}" stroke-width="0.5"/>'
    # twelve beads round the inner ring, every fourth one in the suit's colour on its own ray
    for i in range(12):
        a = math.radians(SUITS[k][4] + 30 * i)
        c = col if i % 4 == 0 else GOLD
        body += f'<circle cx="{cx + 29.6 * math.cos(a):.1f}" cy="{cy - 29.6 * math.sin(a):.1f}" r="{1.5 if i % 4 else 2.1}" fill="{c}" stroke="{INK}" stroke-width="0.35"/>'
    body += pip(cx, cy, k, 1.55)
    # a little crown of three points over the medallion, an orb of each ray
    crown = ""
    pts = [(cx - 13, cy - 79), (cx - 14, cy - 92), (cx - 7, cy - 85), (cx, cy - 97), (cx + 7, cy - 85), (cx + 14, cy - 92), (cx + 13, cy - 79)]
    crown += f'<path d="{P(pts)}" fill="{GOLD}" stroke="{INK}" stroke-width="0.7" stroke-linejoin="round"/>'
    crown += f'<rect x="{cx - 14}" y="{cy - 80}" width="28" height="4.5" fill="{GOLD}" stroke="{INK}" stroke-width="0.7"/>'
    for (x, y), kk in zip([(cx - 14, cy - 94), (cx, cy - 99.5), (cx + 14, cy - 94)], ["b", "g", "r"]):
        crown += f'<circle cx="{x}" cy="{y}" r="2.3" fill="{SUITS[kk][1]}" stroke="{INK}" stroke-width="0.5"/>'
    body += plates(crown + banner(cx, 44, 92, "TRIAXIAL", col, dark))
    body += text(cx, 263, unit[0], 22, col, weight="700")
    body += text(cx, 279, unit[1], 10.5, INK, italic=True)
    # the maker's cartouche, well clear of the motto and the corner index
    body += f'<path d="M 74 298 L 176 298 L 182 305 L 176 312 L 74 312 L 68 305 Z" fill="none" stroke="{dark}" stroke-width="0.6"/>'
    body += text(cx, 307.4, "PLECCATIVE · MMXXVI", 5.8, dark, spacing=1.5)
    return svg(body)


# ------------------------------------------------------------------------------------------------ courts
def patterns(k, uid):
    col, dark, tint = SUITS[k][1], SUITS[k][2], SUITS[k][3]
    acc = SUITS[ORDER[(ORDER.index(k) + 1) % 3]][1]
    acc2 = SUITS[ORDER[(ORDER.index(k) + 2) % 3]][1]
    tri = "".join(f'<line x1="6" y1="6" x2="{6 + ray_vec(kk, 3.2)[0]:.2f}" y2="{6 + ray_vec(kk, 3.2)[1]:.2f}" stroke="{GOLD}" stroke-width="0.9" stroke-linecap="round"/>' for kk in ORDER)
    return f'''
<pattern id="hatch{uid}" width="3.2" height="3.2" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">
  <rect width="3.2" height="3.2" fill="{tint}"/><line x1="0" y1="0" x2="0" y2="3.2" stroke="{col}" stroke-opacity="0.22" stroke-width="0.5"/></pattern>
<pattern id="robeK{uid}" width="12" height="12" patternUnits="userSpaceOnUse">
  <rect width="12" height="12" fill="{col}"/>{tri}</pattern>
<pattern id="robeQ{uid}" width="9" height="9" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">
  <rect width="9" height="9" fill="{col}"/><rect width="9" height="9" fill="none" stroke="{dark}" stroke-width="0.8"/>
  <circle cx="4.5" cy="4.5" r="1.1" fill="{GOLD}"/></pattern>
<pattern id="robeJ{uid}" width="8" height="8" patternUnits="userSpaceOnUse">
  <rect width="8" height="8" fill="{col}"/><rect width="2.6" height="8" fill="{dark}"/><rect x="5.2" width="0.7" height="8" fill="{GOLD}"/></pattern>
<pattern id="panel{uid}" width="7" height="7" patternUnits="userSpaceOnUse">
  <rect width="7" height="7" fill="{GOLD}"/><path d="M 3.5 0.8 L 6.2 3.5 L 3.5 6.2 L 0.8 3.5 Z" fill="none" stroke="{GOLD_D}" stroke-width="0.6"/>
  <circle cx="3.5" cy="3.5" r="0.9" fill="{acc}"/></pattern>
<pattern id="check{uid}" width="6" height="6" patternUnits="userSpaceOnUse">
  <rect width="6" height="6" fill="{GOLD}"/><rect width="3" height="3" fill="{acc}"/><rect x="3" y="3" width="3" height="3" fill="{acc2}"/></pattern>
<pattern id="harl{uid}" width="18" height="24" patternUnits="userSpaceOnUse">
  <rect width="18" height="24" fill="{SUITS['r'][1]}"/>
  <path d="M 9 0 L 18 12 L 9 24 L 0 12 Z" fill="{SUITS['g'][1]}" stroke="{INK}" stroke-width="0.6"/>
  <path d="M 0 0 L 9 0 L 0 12 Z M 18 0 L 9 0 L 18 12 Z M 0 24 L 9 24 L 0 12 Z M 18 24 L 9 24 L 18 12 Z" fill="{SUITS['b'][1]}" stroke="{INK}" stroke-width="0.6"/></pattern>
'''


def stroke(fill, w=LW):
    return f'fill="{fill}" stroke="{INK}" stroke-width="{w}" stroke-linejoin="round"'


def ermine(pts):
    """Ermine tails: a dot over three short strokes, the heraldic fur."""
    s = ""
    for x, y in pts:
        s += (f'<circle cx="{x}" cy="{y}" r="0.9" fill="{INK}"/>'
              f'<path d="M {x} {y + 0.5} L {x} {y + 3.4} M {x - 1.2} {y + 1} L {x - 1.6} {y + 3} M {x + 1.2} {y + 1} L {x + 1.6} {y + 3}" stroke="{INK}" stroke-width="0.55" stroke-linecap="round"/>')
    return s


def face_features(cx, cy, beard=False, lashes=False, moustache=False):
    s = ""
    for sx in (-1, 1):
        ex = cx + sx * 5.6
        s += f'<path d="M {ex - 3:.1f} {cy - 2.6} Q {ex:.1f} {cy - 5.4} {ex + 3:.1f} {cy - 2.6}" fill="none" stroke="{INK}" stroke-width="0.6"/>'  # brow
        s += f'<path d="M {ex - 2.8:.1f} {cy + 0.8} Q {ex:.1f} {cy - 1.4} {ex + 2.8:.1f} {cy + 0.8} Q {ex:.1f} {cy + 2.2} {ex - 2.8:.1f} {cy + 0.8} Z" {stroke(WHITE, 0.55)}/>'
        s += f'<circle cx="{ex + sx * 0.3:.1f}" cy="{cy + 0.5}" r="1.05" fill="{INK}"/>'
        if lashes:
            s += f'<path d="M {ex + sx * 2.8:.1f} {cy + 0.6} l {sx * 1.4:.1f} -1.2" stroke="{INK}" stroke-width="0.5"/>'
        s += f'<circle cx="{cx + sx * 7.5:.1f}" cy="{cy + 7}" r="2.4" fill="#e8907a" fill-opacity="0.35"/>'
    s += f'<path d="M {cx - 0.4} {cy + 0.5} Q {cx - 2.2} {cy + 6.5} {cx - 0.6} {cy + 7.4} Q {cx + 1} {cy + 7.8} {cx + 1.8} {cy + 7}" fill="none" stroke="{INK}" stroke-width="0.6"/>'
    s += f'<path d="M {cx - 3.4} {cy + 11} Q {cx} {cy + 13.2} {cx + 3.4} {cy + 11} Q {cx} {cy + 11.7} {cx - 3.4} {cy + 11} Z" fill="#c2413b" stroke="{INK}" stroke-width="0.45"/>'
    if moustache:
        s += (f'<path d="M {cx} {cy + 9.4} Q {cx - 5} {cy + 7.6} {cx - 8.5} {cy + 11} Q {cx - 4.6} {cy + 9.8} {cx} {cy + 10.6} '
              f'Q {cx + 4.6} {cy + 9.8} {cx + 8.5} {cy + 11} Q {cx + 5} {cy + 7.6} {cx} {cy + 9.4} Z" {stroke(GOLD, 0.55)}/>')
    return s


def hand(x, y, ang=0):
    return (f'<g transform="translate({x},{y}) rotate({ang})">'
            f'<path d="M -5 -4 Q 0 -7 5 -4 Q 7 0 5 4 Q 0 6.5 -5 4 Q -6.8 0 -5 -4 Z" {stroke(FLESH, 0.7)}/>'
            f'<path d="M -2.6 -4.8 L -2.6 3.8 M 0 -5.4 L 0 4.4 M 2.6 -4.8 L 2.6 3.8" stroke="{INK}" stroke-width="0.4" stroke-opacity="0.6"/></g>')


def cuff(x, y, w, col, ang=0):
    return (f'<g transform="translate({x},{y}) rotate({ang})"><rect x="{-w / 2}" y="-3" width="{w}" height="6" {stroke(WHITE, 0.6)}/>'
            + ermine([(-w / 4, -2), (w / 4, -2)]) + "</g>")


FLESH_D, LIP = "#e2b08b", "#c2413b"


def poly(pts, fill, w=LW, extra=""):
    return f'<path d="{P(pts)}" fill="{fill}" stroke="{INK}" stroke-width="{w}" stroke-linejoin="miter" stroke-miterlimit="3" {extra}/>'


def hatchlines(lines, w=0.5, col=INK):
    return "".join(f'<path d="M {a:.1f} {b:.1f} L {c:.1f} {d:.1f}" stroke="{col}" stroke-width="{w}" stroke-linecap="round"/>' for a, b, c, d in lines)


def locks(x, y0, y1, w, side, col=None):
    """A fall of hair as a column of scallops, the way pattern cards draw it: from y0 down to y1 at x, bulging
    outwards (side -1 left, +1 right) by w."""
    col = col or GOLD
    n = max(2, round((y1 - y0) / 6))
    h = (y1 - y0) / n
    d = f"M {x} {y0} "
    for i in range(n):
        ya, yb = y0 + i * h, y0 + (i + 1) * h
        d += f"C {x + side * w * 1.25:.1f} {ya:.1f} {x + side * w * 1.25:.1f} {yb:.1f} {x + side * 0.3:.1f} {yb:.1f} "
    d += f"L {x - side * 2:.1f} {y1} L {x - side * 2:.1f} {y0} Z"
    s = f'<path d="{d}" fill="{col}" stroke="{INK}" stroke-width="0.7" stroke-linejoin="round"/>'
    for i in range(1, n):
        yy = y0 + i * h
        s += f'<path d="M {x + side * 0.6:.1f} {yy:.1f} q {side * w * 0.5:.1f} -1.6 {side * w * 0.8:.1f} -3.6" fill="none" stroke="{GOLD_D}" stroke-width="0.45"/>'
    return s


def card_face(hx, hy, kind):
    """A pattern-card face, three-quarters to the right: one flat flesh tone, a clean jaw, almond eyes glancing
    sideways, the long hooked nose of the old cards, a small mouth."""
    s = (f'<path d="M {hx - 14} {hy - 19} L {hx + 13} {hy - 19} C {hx + 15.5} {hy - 6} {hx + 15} {hy + 7} {hx + 10} {hy + 15} '
         f'L {hx + 3} {hy + 21} C {hx - 1} {hy + 22} {hx - 4} {hy + 21} {hx - 6} {hy + 19} C {hx - 12} {hy + 13} {hx - 15} {hy + 3} {hx - 14} {hy - 19} Z" {stroke(FLESH)}/>')
    for ex, w in ((hx - 6.5, 3.4), (hx + 6.2, 2.9)):
        s += f'<path d="M {ex - w:.1f} {hy - 4} Q {ex:.1f} {hy - 7.4} {ex + w:.1f} {hy - 4} Q {ex:.1f} {hy - 2} {ex - w:.1f} {hy - 4} Z" fill="{WHITE}" stroke="{INK}" stroke-width="0.5"/>'
        s += f'<circle cx="{ex + w * 0.42:.1f}" cy="{hy - 4.4}" r="1.15" fill="{INK}"/>'
        s += f'<path d="M {ex - w - 0.4:.1f} {hy - 4.2} Q {ex:.1f} {hy - 7.8} {ex + w + 0.4:.1f} {hy - 4.4}" fill="none" stroke="{INK}" stroke-width="0.95"/>'
        s += f'<path d="M {ex - w:.1f} {hy - 9.6} Q {ex:.1f} {hy - 11.6} {ex + w + 0.6:.1f} {hy - 9.8}" fill="none" stroke="{INK}" stroke-width="0.7"/>'
    s += f'<path d="M {hx + 0.4} {hy - 8} L {hx + 3.6} {hy + 4.4} Q {hx + 2.6} {hy + 6.6} {hx - 0.6} {hy + 5.6}" fill="none" stroke="{INK}" stroke-width="0.7" stroke-linejoin="round"/>'
    s += (f'<path d="M {hx - 3.2} {hy + 11} Q {hx - 1} {hy + 9.6} {hx + 0.6} {hy + 10.6} Q {hx + 2.2} {hy + 9.6} {hx + 4.2} {hy + 11} '
          f'Q {hx + 0.6} {hy + 13.8} {hx - 3.2} {hy + 11} Z" fill="{LIP}" stroke="{INK}" stroke-width="0.45"/>')
    if kind == "queen":
        s += f'<path d="M {hx - 10} {hy - 4.6} l -1.3 -1.6 M {hx - 8.4} {hy - 5.9} l -0.8 -1.8 M {hx + 9.1} {hy - 4.8} l 1.3 -1.5" stroke="{INK}" stroke-width="0.45"/>'
    if kind in ("king", "jack"):
        w = 8.5 if kind == "king" else 6.5
        s += (f'<path d="M {hx + 0.6} {hy + 8.6} C {hx - 3} {hy + 7} {hx - w + 1} {hy + 8} {hx - w} {hy + 10.8} C {hx - w + 3} {hy + 9.6} {hx - 2} {hy + 9.6} {hx + 0.6} {hy + 9.8} '
              f'C {hx + 3} {hy + 9.6} {hx + w - 2} {hy + 9.6} {hx + w + 1} {hy + 10.8} C {hx + w} {hy + 8} {hx + 4} {hy + 7} {hx + 0.6} {hy + 8.6} Z" {stroke(GOLD, 0.5)}/>')
    return s


def angular_hand(x, y, ang=0):
    return (f'<g transform="translate({x},{y}) rotate({ang})">' + poly([(-6, -5), (4, -6.5), (7.5, -1), (5, 5.5), (-5.5, 5)], FLESH, 0.7)
            + poly([(1, -1), (7.5, -1), (5, 5.5)], FLESH_D, 0.5) + hatchlines([(-3, -5.4, -3, 4.6), (0, -5.8, 0, 4.8)], 0.4) + "</g>")


def court_half(n, k, uid):
    """The top half of a court, in the frame x 36..214, y 24..175, drawn in flat planes the way pattern cards are, the figure set off to one side:
    a sash of ermine runs from the right shoulder down to the left, with the robe on one side and a patterned
    gold front on the other. The bottom half is this turned round."""
    col, dark, tint = SUITS[k][1], SUITS[k][2], SUITS[k][3]
    acc = SUITS[ORDER[(ORDER.index(k) + 1) % 3]][1]
    kind = {13: "king", 12: "queen", 11: "jack"}[n]
    hx, hy = 121, 70
    robe = {13: f"url(#robeK{uid})", 12: f"url(#robeQ{uid})", 11: f"url(#robeJ{uid})"}[n]
    front = f"url(#check{uid})" if n == 11 else f"url(#panel{uid})"
    s = f'<rect x="36" y="24" width="178" height="152" fill="url(#hatch{uid})"/>'

    # behind the head: the Queen's veil and long hair
    if n == 12:
        s += poly([(hx - 4, hy - 34), (hx + 40, hy + 30), (hx - 44, hy + 30)], acc)
        s += hatchlines([(hx - 4 + i * 4, hy - 30 + i * 6, hx - 30 + i * 6, hy + 28) for i in range(6)], 0.4, "#ffffff")
        s += locks(hx - 14, hy - 17, hy + 32, 6, -1) + locks(hx + 13, hy - 17, hy + 30, 6, 1)

    # the body in three planes
    A = [(30, 190), (40, 128), (68, 106), (98, 98), (158, 98), (66, 190)]
    sash = [(158, 98), (178, 103), (84, 190), (62, 190)]
    B = [(178, 103), (222, 120), (236, 190), (96, 190)]
    s += poly(A, robe)
    s += halftone(P(A), (40, 98, 160, 176), lambda x, y: 0.9 * max(0.0, (110 - x) / 70) + 0.4 * max(0.0, 1 - (y - 98) / 14), dark, f"a{uid}", pitch=2.3)
    s += hatchlines([(52 + i * 9, 176, 70 + i * 9, 132) for i in range(3)], 0.6)
    s += poly(B, front)
    s += halftone(P(B), (96, 103, 212, 176), lambda x, y: 0.7 * max(0.0, (x - 170) / 40), GOLD_D, f"b{uid}", pitch=2.0, ang=60)
    s += poly(sash, WHITE)
    s += ermine([(160 - i * 13.5 + (i % 2) * 4, 104 + i * 11.4) for i in range(6)])
    s += hatchlines([(158, 98, 62, 190), (178, 103, 84, 190)], 1.2, GOLD)
    # a lozenge on the front carrying the suit
    s += poly([(176, 132), (188, 146), (176, 160), (164, 146)], PAPER, 0.8) + pip(176, 146, k, 0.42)
    # neck and collar
    s += poly([(hx - 7, hy + 14), (hx + 8, hy + 14), (hx + 9, hy + 31), (hx - 8, hy + 31)], FLESH, 0.7)
    s += poly([(96, 98), (hx - 8, 97), (hx, 108), (hx + 9, 97), (150, 98), (138, 110), (hx, 114), (106, 110)], GOLD)
    s += hatchlines([(102, 101, 110, 107), (140, 101, 132, 107)], 0.5, GOLD_D)

    # hair behind and around the face, in scalloped locks
    if n in (13, 11):
        s += locks(hx - 14, hy - 17, hy + (10 if n == 13 else 14), 5, -1) + locks(hx + 13, hy - 17, hy + (10 if n == 13 else 12), 5, 1)
    s += card_face(hx, hy, kind)
    if n == 13:  # a beard in parallel waves, the moustache over it
        beard = (f'M {hx - 13} {hy + 6} C {hx - 10} {hy + 13} {hx - 5} {hy + 15} {hx + 0.6} {hy + 15} C {hx + 6} {hy + 15} {hx + 11} {hy + 13} {hx + 13.5} {hy + 7} '
                 f'C {hx + 15} {hy + 17} {hx + 11} {hy + 26} {hx + 1} {hy + 31} C {hx - 9} {hy + 26} {hx - 14} {hy + 17} {hx - 13} {hy + 6} Z')
        s += f'<path d="{beard}" {stroke(GOLD)}/>'
        for i in range(4):
            x = hx - 7 + i * 5
            s += f'<path d="M {x} {hy + 16.5} q -1.6 4 0 7.5 q 1.4 3 0.4 5" fill="none" stroke="{GOLD_D}" stroke-width="0.55"/>'
        w = 8.5
        s += (f'<path d="M {hx + 0.6} {hy + 8.6} C {hx - 3} {hy + 7} {hx - w + 1} {hy + 8} {hx - w} {hy + 10.8} C {hx - w + 3} {hy + 9.6} {hx - 2} {hy + 9.6} {hx + 0.6} {hy + 9.8} '
              f'C {hx + 3} {hy + 9.6} {hx + w - 2} {hy + 9.6} {hx + w + 1} {hy + 10.8} C {hx + w} {hy + 8} {hx + 4} {hy + 7} {hx + 0.6} {hy + 8.6} Z" {stroke(GOLD, 0.5)}/>')
        s += (f'<path d="M {hx - 3.2} {hy + 11} Q {hx - 1} {hy + 9.6} {hx + 0.6} {hy + 10.6} Q {hx + 2.2} {hy + 9.6} {hx + 4.2} {hy + 11} '
              f'Q {hx + 0.6} {hy + 13.8} {hx - 3.2} {hy + 11} Z" fill="{LIP}" stroke="{INK}" stroke-width="0.45"/>')

    # headwear, cut from flat facets
    if n == 13:
        s += poly([(hx - 15, hy - 22), (hx - 2, hy - 44), (hx + 14, hy - 23)], col)
        pts = [(hx - 18, hy - 19), (hx - 18, hy - 40), (hx - 10, hy - 28), (hx - 1, hy - 48), (hx + 8, hy - 28), (hx + 17, hy - 41), (hx + 17, hy - 20)]
        s += poly(pts, GOLD)
        s += poly([(hx - 1, hy - 48), (hx + 8, hy - 28), (hx - 1, hy - 26)], GOLD_D, 0.5)
        for (x, y), kk in zip([(hx - 18, hy - 43), (hx - 1, hy - 51), (hx + 17, hy - 44)], ["b", "g", "r"]):
            s += poly([(x, y - 3.4), (x + 3, y), (x, y + 3.4), (x - 3, y)], SUITS[kk][1], 0.55)
        s += poly([(hx - 19, hy - 25), (hx + 18, hy - 26), (hx + 18, hy - 18), (hx - 19, hy - 17)], GOLD)
        for i, kk in enumerate(["b", "g", "r"]):
            x = hx - 10 + i * 10
            s += poly([(x, hy - 24.5), (x + 2.6, hy - 21.5), (x, hy - 18.5), (x - 2.6, hy - 21.5)], SUITS[kk][1], 0.45)
    elif n == 12:
        pts = [(hx - 16, hy - 19)]
        for i in range(5):
            x = hx - 13 + i * 6.4
            pts += [(x, hy - (34 if i % 2 == 0 else 30)), (x + 3.2, hy - 24)]
        pts[-1] = (hx + 16, hy - 19)
        s += poly(pts + [(hx + 16, hy - 17), (hx - 16, hy - 17)], GOLD)
        for i in range(5):
            x = hx - 13 + i * 6.4
            s += f'<circle cx="{x}" cy="{hy - (36 if i % 2 == 0 else 32)}" r="1.8" {stroke(WHITE, 0.5)}/>'
        s += hatchlines([(hx - 15, hy - 19.5, hx + 15, hy - 19.5)], 0.5, GOLD_D)
    else:
        s += poly([(hx - 21, hy - 14), (hx - 17, hy - 36), (hx + 10, hy - 41), (hx + 24, hy - 26), (hx + 21, hy - 14)], col)
        s += poly([(hx + 10, hy - 41), (hx + 24, hy - 26), (hx + 4, hy - 24)], dark, 0.5)
        s += poly([(hx - 23, hy - 18), (hx + 24, hy - 18), (hx + 22, hy - 12), (hx - 22, hy - 12)], GOLD)
        s += poly([(hx + 12, hy - 22), (hx + 46, hy - 54), (hx + 38, hy - 34), (hx + 16, hy - 17)], acc)
        s += hatchlines([(hx + 18 + i * 4.4, hy - 24 - i * 4, hx + 22 + i * 4.4, hy - 20 - i * 4) for i in range(6)], 0.4)

    # the attribute, held in an angular hand
    if n == 13:
        s += f'<line x1="186" y1="176" x2="194" y2="42" stroke="{INK}" stroke-width="4.4" stroke-linecap="square"/>'
        s += f'<line x1="186" y1="176" x2="194" y2="42" stroke="{GOLD}" stroke-width="2.8"/>'
        for i in range(6):
            y = 58 + i * 20
            x = 194 - (y - 42) * 8 / 134
            s += poly([(x - 3, y - 1.4), (x + 3, y - 1.4), (x + 2, y + 1.4), (x - 2, y + 1.4)], GOLD, 0.5)
        s += poly([(194, 36), (199, 42), (194, 48), (189, 42)], GOLD, 0.6) + tripod(194, 42, 11, width=2.4, hub=INK)
        s += angular_hand(188, 128, -6)
    elif n == 12:
        s += f'<path d="M 62 176 L 58 122 L 64 62" fill="none" stroke="{INK}" stroke-width="2.8"/><path d="M 62 176 L 58 122 L 64 62" fill="none" stroke="#3d8a3a" stroke-width="1.5"/>'
        s += poly([(59, 116), (44, 104), (58, 106)], "#3d8a3a", 0.6)
        for kk in ORDER:
            dx, dy = ray_vec(kk, 1)
            a = math.degrees(math.atan2(dy, dx)) + 90
            s += f'<g transform="translate(64,56) rotate({a:.1f})">' + poly([(0, 0), (6, -8), (0, -18), (-6, -8)], SUITS[kk][1], 0.6) + poly([(0, 0), (0, -18), (-6, -8)], "#ffffff", 0.3, 'fill-opacity="0.25"') + "</g>"
        s += poly([(64, 52), (67.5, 56), (64, 60), (60.5, 56)], GOLD, 0.6)
        s += angular_hand(60, 136, 4)
    else:
        for x2 in (168, 206):
            s += f'<path d="M 188 54 L {x2} 172" stroke="{INK}" stroke-width="3.6" stroke-linecap="square"/><path d="M 188 54 L {x2} 172" stroke="#c9ccd3" stroke-width="2"/>'
        s += poly([(188, 48), (193.5, 54), (188, 60), (182.5, 54)], GOLD, 0.7) + f'<circle cx="188" cy="54" r="1.4" fill="{INK}"/>'
        s += f'<path d="M 188 48 L 188 38" stroke="{INK}" stroke-width="2.4"/>' + poly([(188, 32), (191, 36), (188, 40), (185, 36)], GOLD, 0.6)
        s += angular_hand(186, 82, 8)
    return s


TILT_D, LEAN_X, LEAN_A = 0, 12, 0  # the diagonal's drop either side of centre; the figure's shift and tilt


def court(n, k):
    col, dark, tint = SUITS[k][1], SUITS[k][2], SUITS[k][3]
    uid = f"{n}{k}"
    title, epithet = COURT[n]
    # the classic split: the halves meet on a diagonal through the centre, and each figure leans to its left
    # (the tilt and shift turn round with the half, so the pair is a true rotation)
    clip = f'<clipPath id="c{uid}"><path d="M 36 24 L 214 24 L 214 {175 - TILT_D} L 36 {175 + TILT_D} Z"/></clipPath>'
    lean = f'translate({-LEAN_X} 0) rotate({-LEAN_A} 125 175)'
    half = f'<g clip-path="url(#c{uid})"><g transform="{lean}">{plates(court_half(n, k, uid))}</g></g>'
    body = f'<rect x="36" y="24" width="178" height="302" fill="url(#hatch{uid})"/>'
    body += half + f'<g transform="rotate(180 125 175)">{half}</g>'
    # the frame: a double rule
    body += (f'<g filter="url(#wob)"><rect x="36" y="24" width="178" height="302" fill="none" stroke="{INK}" stroke-width="1.1"/>'
             f'<rect x="33" y="21" width="184" height="308" fill="none" stroke="{col}" stroke-width="0.6"/></g>')
    # the ribbon along the diagonal, with the name, the card as a number, and the rank in base 3
    ang = -math.degrees(math.atan2(2 * TILT_D, 178))
    rib = f'<path d="M 22 166 L 228 166 L 222 175 L 228 184 L 22 184 L 28 175 Z" {stroke(PAPER, 0.8)}/>'
    rib += f'<path d="M 30 168.5 L 220 168.5 M 30 181.5 L 220 181.5" stroke="{col}" stroke-width="0.5"/>'
    rib += text(42, 178.5, f"{SUITS[k][0]}{n}", 8.6, col, anchor="start", weight="700")
    rib += text(125, 178.4, f"{title.upper()} · {epithet}", 7.4, INK, spacing=0.6)
    rib += text(208, 178.5, tern(n), 8, col, anchor="end")
    body += f'<g transform="rotate({ang:.2f} 125 175)">{rib}</g>'
    body = f'<g transform="translate(125 175) scale(0.9) translate(-125 -175)">{body}</g>' + index(RANK[n], k, n)
    return svg(body, clip + patterns(k, uid))


# ------------------------------------------------------------------------------------------------ jokers
def sleeve(a, b, w0, w1, fill):
    """An arm from shoulder point a to wrist point b, widths w0 and w1."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    L = math.hypot(dx, dy)
    nx, ny = -dy / L, dx / L
    pts = [(a[0] + nx * w0 / 2, a[1] + ny * w0 / 2), (b[0] + nx * w1 / 2, b[1] + ny * w1 / 2),
           (b[0] - nx * w1 / 2, b[1] - ny * w1 / 2), (a[0] - nx * w0 / 2, a[1] - ny * w0 / 2)]
    return f'<path d="{P(pts)}" fill="{fill}" stroke="{INK}" stroke-width="{LW}" stroke-linejoin="round"/>'


def jester(uid, arms, prop_back="", prop_front=""):
    """A jester's bust in the court coordinates (head at 125, 76): harlequin diamonds in the three colours,
    a ruff in turn red, green, blue, and a cap with three tails, one along each ray of the tripod."""
    hx, hy = 125, 76
    s = prop_back
    # the cap's tails, behind the head, each a bent cone with a fold line and a bell
    tails = [("r", (hx + 3, hy - 30), (hx + 26, hy - 54), (hx + 47, hy - 40)),
             ("b", (hx - 3, hy - 30), (hx - 26, hy - 54), (hx - 47, hy - 40)),
             ("g", (hx + 13, hy - 24), (hx + 50, hy - 22), (hx + 47, hy + 14))]
    for kk, a, c, t in tails:
        col, dark = SUITS[kk][1], SUITS[kk][2]
        s += (f'<path d="M {a[0] - 9} {a[1] + 2} Q {c[0] - 4} {c[1] - 4} {t[0]} {t[1]} Q {c[0] + 6} {c[1] + 8} {a[0] + 9} {a[1] + 8} Z" '
              f'fill="{col}" stroke="{INK}" stroke-width="{LW}" stroke-linejoin="round"/>')
        s += f'<path d="M {a[0]} {a[1] + 5} Q {c[0] + 1} {c[1] + 2} {t[0]} {t[1]}" fill="none" stroke="{dark}" stroke-width="0.7"/>'
        s += (f'<circle cx="{t[0]}" cy="{t[1]}" r="4" fill="{GOLD}" stroke="{INK}" stroke-width="0.7"/>'
              f'<path d="M {t[0] - 2.2} {t[1] + 0.6} L {t[0] + 2.2} {t[1] + 0.6}" stroke="{INK}" stroke-width="0.6"/>'
              f'<circle cx="{t[0]}" cy="{t[1] + 2}" r="0.7" fill="{INK}"/><circle cx="{t[0] - 1.2}" cy="{t[1] - 1.4}" r="0.9" fill="#fff" fill-opacity="0.7"/>')
    # body, sleeves to the hands
    s += f'<path d="M 54 176 L 60 132 Q 66 106 101 100 L 149 100 Q 184 106 190 132 L 196 176 Z" fill="url(#harl{uid})" stroke="{INK}" stroke-width="{LW}"/>'
    for a, b in arms:
        s += sleeve(a, b, 22, 13, f"url(#harl{uid})") + cuff(b[0], b[1], 14, INK, math.degrees(math.atan2(b[1] - a[1], b[0] - a[0])) - 90)
    # the neck, long enough to reach behind the ruff
    s += poly([(hx - 7, hy + 14), (hx + 8, hy + 14), (hx + 9, hy + 40), (hx - 8, hy + 40)], FLESH, 0.7)
    # the ruff
    pts = [(84 + 82 * i / 12, 100 + 16 * math.sin(math.pi * i / 12)) for i in range(13)]
    for i in range(12):
        (x0, y0), (x1, y1) = pts[i], pts[i + 1]
        kk = ORDER[i % 3]
        s += f'<path d="M {x0:.1f} {y0 - 6:.1f} L {x1:.1f} {y1 - 6:.1f} L {(x0 + x1) / 2:.1f} {(y0 + y1) / 2 + 7:.1f} Z" {stroke(SUITS[kk][1], 0.6)}/>'
        s += f'<circle cx="{(x0 + x1) / 2:.1f}" cy="{(y0 + y1) / 2 + 7:.1f}" r="1.3" {stroke(GOLD, 0.4)}/>'
    # the head, cut into planes, with a wide angular grin and a diamond on each cheek
    s += card_face(hx, hy, "jester")
    s += poly([(hx - 7, hy + 10), (hx + 7, hy + 10.5), (hx + 4, hy + 15), (hx - 3.5, hy + 15)], "#ffffff", 0.6)
    s += hatchlines([(hx - 6.5, hy + 12.4, hx + 6, hy + 12.8)], 0.4)
    for sx, kk in ((-1, "b"), (1, "r")):
        x, y = hx + sx * 8.6, hy + 4.5
        s += f'<path d="M {x} {y - 3} L {x + 1.8} {y} L {x} {y + 3} L {x - 1.8} {y} Z" fill="{SUITS[kk][1]}" stroke="{INK}" stroke-width="0.35"/>'
    # the cap's crown and band, faceted, sitting above the brow
    s += poly([(hx - 17, hy - 16), (hx - 13, hy - 33), (hx + 1, hy - 37), (hx + 15, hy - 32), (hx + 18, hy - 16)], GOLD)
    s += poly([(hx + 1, hy - 37), (hx + 15, hy - 32), (hx + 18, hy - 16), (hx + 3, hy - 16)], GOLD_D, 0.5)
    s += poly([(hx - 18, hy - 19), (hx + 19, hy - 19), (hx + 18, hy - 13.5), (hx - 17, hy - 13.5)], INK, 0.5)
    for i in range(5):
        x = hx - 12 + i * 6
        s += poly([(x, hy - 18), (x + 1.4, hy - 16.2), (x, hy - 14.4), (x - 1.4, hy - 16.2)], GOLD, 0.2)
    return s + prop_front


def sunburst(cx, cy, n=24, R=400, opacity=0.16):
    """Wedges in turn red, green, blue: a balanced triple, all the way round."""
    s = ""
    for i in range(n):
        a0, a1 = 2 * math.pi * i / n, 2 * math.pi * (i + 1) / n
        s += (f'<path d="M {cx} {cy} L {cx + R * math.cos(a0):.1f} {cy + R * math.sin(a0):.1f} L {cx + R * math.cos(a1):.1f} {cy + R * math.sin(a1):.1f} Z" '
              f'fill="{SUITS[ORDER[i % 3]][1]}" fill-opacity="{opacity}"/>')
    return s


def joker(kind):
    uid = "J" + kind
    zero = kind == "zero"
    defs = patterns("r", uid) + f'<clipPath id="jc{kind}"><rect x="26" y="26" width="198" height="236"/></clipPath>'
    on_top = ""
    if zero:
        # a halo that is a zero, and a marotte: a jester's stick whose head is the zero ring with the tripod in it
        halo = (f'<circle cx="125" cy="64" r="44" fill="none" stroke="{INK}" stroke-width="7"/>'
                f'<circle cx="125" cy="64" r="44" fill="none" stroke="{GOLD}" stroke-width="5"/>'
                f'<circle cx="125" cy="64" r="44" fill="none" stroke="{GOLD_D}" stroke-width="0.6" stroke-dasharray="1.2 3"/>')
        stick = (f'<line x1="172" y1="178" x2="181" y2="76" stroke="{INK}" stroke-width="4.6" stroke-linecap="round"/>'
                 f'<line x1="172" y1="178" x2="181" y2="76" stroke="#8a5a2b" stroke-width="3" stroke-linecap="round"/>'
                 f'<circle cx="182" cy="62" r="13" fill="{PAPER}" stroke="{INK}" stroke-width="4.4"/>'
                 f'<circle cx="182" cy="62" r="13" fill="none" stroke="{GOLD}" stroke-width="2.8"/>' + tripod(182, 62, 8.5, width=2, hub=INK)
                 + "".join(f'<path d="M {182 + 13 * math.cos(math.radians(a)):.1f} {62 + 13 * math.sin(math.radians(a)):.1f} l {5 * math.cos(math.radians(a)):.1f} {5 * math.sin(math.radians(a)):.1f}" stroke="{SUITS[kk][1]}" stroke-width="2.2" stroke-linecap="round"/>'
                           for a, kk in ((60, "g"), (180, "b"), (300, "r"))))
        front = stick + hand(176, 149, 0)
        arms = [((176, 118), (176, 140))]
        inner = jester(uid, arms, halo, front)
        ground = f'<rect x="26" y="26" width="198" height="236" fill="#fbf4e2"/>'
        # the sunburst, each colour laid down through a Bayer dither that thins out from the centre
        for ci, kk in enumerate(ORDER):
            def ray_tone(x, y, ci=ci):
                a = (math.atan2(y - 128, x - 125) + 2 * math.pi) % (2 * math.pi)
                if int(a / (2 * math.pi / 24)) % 3 != ci:
                    return 0
                return 0.36 * max(0.0, 1 - math.hypot(x - 125, y - 128) / 150) ** 1.3
            ground += bayer((26, 26, 224, 262), ray_tone, SUITS[kk][1], cell=1.9)
        ground += rosette(125, 128, 104, 4, 18, 8, GOLD_D, 0.3, 0.35)
        title, line1, line2 = "ZERO", "[+a, |a, −a] = 0", "the identity: x ⊕ 0 = x"
        c1, c2, frame_col = INK, INK, GOLD_D
    else:
        # juggling the three unit balls; the throw is dotted, and the first two are bracketed together
        arc = [(70 + 110 * i / 40, 40 - 36 * math.sin(math.pi * i / 40)) for i in range(41)]
        throw = f'<path d="{P(arc, False)}" fill="none" stroke="{GOLD}" stroke-width="1.1" stroke-dasharray="2 3"/>'
        balls = ""
        for (i, kk) in ((6, "r"), (16, "b"), (31, "g")):
            x, y = arc[i]
            balls += (f'<circle cx="{x:.1f}" cy="{y:.1f}" r="7" fill="{SUITS[kk][1]}" stroke="{INK}" stroke-width="0.8"/>'
                      f'<circle cx="{x - 2.2:.1f}" cy="{y - 2.4:.1f}" r="1.8" fill="#fff" fill-opacity="0.6"/>'
                      + text(x, y + 2.6, {"r": "+", "b": "−", "g": "|"}[kk], 8, "#fff", weight="700"))
        x0, y0 = arc[6]; x1, y1 = arc[16]
        brackets = text(x0 - 13, y0 + 9, "(", 32, GOLD, weight="700") + text(x1 + 13, y1 + 10, ")", 32, GOLD, weight="700")
        front = hand(70, 64, 10) + hand(180, 64, -10)
        arms = [((86, 116), (72, 76)), ((164, 116), (178, 76))]
        inner = jester(uid, arms, "", front)
        on_top = f'<g filter="url(#wob)">{throw}{balls}{brackets}</g>'
        ground = f'<rect x="26" y="26" width="198" height="236" fill="#16171d"/>'
        ground += bayer((26, 26, 224, 262), lambda x, y: 0.75 * math.exp(-((x - 125) ** 2 + ((y - 120) * 0.8) ** 2) / 70 ** 2), "#34364a", cell=2)
        ground += rosette(125, 128, 100, 4, 15, 10, GOLD, 0.3, 0.45, sy=1.15) + rosette(125, 128, 70, 3, 11, 8, GOLD, 0.3, 0.35, sy=1.15)
        title, line1, line2 = "BRACKET", "(+1 ⊕ −1) ⊕ |1 = |1", "+1 ⊕ (−1 ⊕ |1) = +1"
        c1, c2, frame_col = SUITS["g"][2], SUITS["r"][2], INK
    scale = 1.3
    body = f'<g clip-path="url(#jc{kind})">{ground}<g transform="translate({125 - 125 * scale:.1f},{78 - 24 * scale:.1f}) scale({scale})">{plates(inner)}{on_top}</g></g>'
    body += f'<rect x="26" y="26" width="198" height="298" fill="none" stroke="{INK}" stroke-width="1.1"/>'
    body += f'<rect x="22.5" y="22.5" width="205" height="305" fill="none" stroke="{frame_col}" stroke-width="0.6"/>'
    body += f'<rect x="26" y="262" width="198" height="62" {stroke(PAPER, 1.1)}/>'
    body += f'<path d="M 34 268 L 216 268 M 34 318 L 216 318" stroke="{GOLD_D}" stroke-width="0.5"/>'
    body += text(125, 283, f"JOKER · {title}", 10, INK, weight="700", spacing=2.5)
    body += text(125, 299, line1, 11, c1)
    body += text(125, 313.5, line2, 9.5 if zero else 11, c2, italic=zero)
    # the jester's own index: the word down the corner, and a small tripod
    one = "".join(text(14, 40 + 10.5 * i, ch, 9, INK, weight="700") for i, ch in enumerate("JOKER")) + tripod(14, 102, 5, width=1.4, hub=INK)
    body += one + f'<g transform="rotate(180 125 175)">{one}</g>'
    return svg(body, defs)


def back():
    """Deep blue ground, gold guilloche stretched to the card, a double gold rule, the tripod at the centre."""
    s = f'<rect x="9" y="9" width="{W - 18}" height="{H - 18}" fill="#18213f"/>'
    s += '<clipPath id="bk"><rect x="13" y="13" width="224" height="324"/></clipPath><g clip-path="url(#bk)">'
    # a lighter blue through a Bayer dither: bright at the centre, gone by the border
    s += bayer((13, 13, 237, 337), lambda x, y: 0.9 * math.exp(-((x - 125) ** 2 + ((y - 175) / 1.42) ** 2) / 80 ** 2), "#2b3b70", cell=2.2)
    for R, amp, lobes, n, op in ((150, 7, 24, 10, 0.32), (118, 6, 18, 12, 0.4), (88, 5, 15, 12, 0.5), (60, 4, 12, 10, 0.6)):
        s += rosette(125, 175, R, amp, lobes, n, GOLD, 0.32, op, sy=1.42)
    s += "</g>"
    s += f'<rect x="13" y="13" width="224" height="324" fill="none" stroke="{GOLD}" stroke-width="0.9"/>'
    s += f'<rect x="16.5" y="16.5" width="217" height="317" fill="none" stroke="{GOLD}" stroke-width="0.4"/>'
    s += f'<circle cx="125" cy="175" r="30" fill="#18213f" stroke="{GOLD}" stroke-width="1"/><circle cx="125" cy="175" r="26.5" fill="none" stroke="{GOLD}" stroke-width="0.4"/>'
    s += tripod(125, 175, 19, width=3.2, hub=GOLD)
    for x, y in ((27, 27), (223, 27), (27, 323), (223, 323)):
        s += tripod(x, y, 5, width=1.3, hub=GOLD)
    return svg(s)


# ------------------------------------------------------------------------------------------------ writing
def card(n, k):
    return ace(k) if n == 1 else court(n, k) if n > 10 else number_card(n, k)


def write(fn, text_):
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, fn), "w", encoding="utf8", newline="\n") as f:
        f.write(text_)


if __name__ == "__main__":
    if len(sys.argv) == 3:
        write(f"{int(sys.argv[1]):02d}{sys.argv[2]}.svg", card(int(sys.argv[1]), sys.argv[2]))
        sys.exit()
    for k in ORDER:
        for n in range(1, 14):
            write(f"{n:02d}{k}.svg", card(n, k))
    write("joker-zero.svg", joker("zero"))
    write("joker-bracket.svg", joker("bracket"))
    write("back.svg", back())
    print("wrote 39 cards, 2 jokers and a back to", OUT)
