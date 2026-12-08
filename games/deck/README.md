# The triaxial deck

Three suits, one per sign: **+** (red), **|** (green), **−** (blue). Ranks 1–13, so 39 cards, plus two jokers
and a back. A card *is* a triaxial number: its suit is the sign, its rank the magnitude.

- `python make_deck.py` writes `cards/*.svg`; `python make_deck.py 7 g` writes one card (rank, suit r|g|b).
- `typst compile sheet.typ` shows the whole deck on one page; `typst compile one.typ --input c=13b` one card.
- `python showreel.py` renders `showreel.gif` (for Discord) and `showreel.mp4` (copy it to `site/public/cards/` for the /deck page): |A turns full circle, then the courts
  and jokers sway under a sheen on a baize table (needs typst, numpy, Pillow and ffmpeg).
- `typst compile print.typ` gives a printable A4 PDF at real size (2.5 × 3.5 in), with a page of backs.
- `python raster.py` rasters every card for games: `png/` at 500 × 700 (gitignored), and WebP copies plus one sprite
  sheet (`deck.webp`, 250 × 350 cells, offsets in `deck.json`) in `site/public/cards/`, shown at `/deck`.
- `python box.py` draws the tuck box flat (`box.svg`, 192 × 169 mm, cut lines magenta, folds cyan, 3 mm bleed) and a
  preview `box.png`: a reverse tuck for one poker-size deck, blackletter name over the tripod on the front, the
  rule of the suits with three worked sums on the back.

The look copies how 19th-century cards were printed, from two plates:

- **Black plate.** A hand-cut keyline with a slight wobble, overprinted (multiply), so the black sits on top
  of the colour the way ink does.
- **Colour plate.** Laid down separately, a hair out of register (the thin paper gaps along edges), with
  slightly uneven, mottled ink.
- **Card stock.** Warm, with a faint grain.
- **Shading uses the methods printers used:**
  - halftone dot screens on the robes and gold panels;
  - Floyd–Steinberg error-diffusion stipple for the glow behind each ace;
  - Bayer ordered dithering for the Zero joker's sunburst, the Bracket joker's spotlight and the back's
    vignette.

- **Pips.** The suit marks are the signs themselves, cut like type. − is a bar with flared, hollowed ends,
  | is the same bar upright, and + is the two crossed, so + = | and − together.
- **Indices.** Each index reads as a signed number, sign first: +A, |7, −K. Letters are in Pirata One and
  digits in Grenze Gotisch, both blackletter, converted to outlines and set under the SIL Open Font License
  (see `fonts/`). The rank in base 3 sits beneath. The court panels are inset a little, as on real cards,
  to leave the indices their margin.
- **Aces.** Each is the unit of its suit: a guilloche medallion inside a laurel, under a tiny crown with one orb
  per ray and a TRIAXIAL banner. Beads mark the suit's ray. The mottos are "+1, the identity of ⊗",
  "|1, a third of a turn" and "−1 ⊗ −1 = |1".
- **Courts.** Drawn as the old pattern cards are: flat planes of robe and a gold front divided by an ermine sash,
  the figure set off to one side, a three-quarter face with almond eyes glancing sideways and the long hooked
  nose, hair in scalloped locks. The band across the middle gives the
  card's value and its rank in base 3 (J = 102₃, Q = 110₃, K = 111₃).
  - *King of the tripod*: a crown of three points with an orb of each ray, and a sceptre ending in the tripod.
  - *Queen of the three petals*: a pearl coronet, and a flower with one petal per ray.
  - *Jack, the Separator*: a feathered cap, and a pair of dividers, because a ⊖ b can have two answers.
- **Jokers.** The jester's cap has three tails, one along each ray, and the ruff runs red, green, blue.
  - *Zero* is in full colour: a sunburst of alternating rays (the balanced triple [+a, |a, −a] = 0), a halo
    shaped like a zero, and a marotte whose head is the zero ring.
  - *Bracket* is on a dark ground: the jester juggles the three units, the first two bracketed, because
    (+1 ⊕ −1) ⊕ |1 ≠ +1 ⊕ (−1 ⊕ |1).
- **Back.** Gold guilloche on deep blue, with the tripod at the centre. It looks the same upside down.
