"""Three-player Hackenbush and the third sign (manim CE, light mode).

Render:  python -m manim -qh --fps 30 hackenbush3.py ThreePlayerHackenbush
Every game fact shown here is checked by verify_h3.py.
Palette and arm angles follow archive/v4/code/figures.py (+ at 30 deg, | at -90 deg, |^2 at 150 deg).
"""
import re
import numpy as np
from manim import *

BG = "#FBF9F4"
INK = "#222222"
GREY = "#8a8a8a"
LIGHT = "#d6d3cc"
GOLD = "#E8B84A"
COL = {"R": "#D1453B", "G": "#2E9A4E", "B": "#2B6CD4"}
NAME = {"R": "Red", "G": "Green", "B": "Blue"}
SYM = {"R": "+", "G": "|", "B": "|^{2}"}
ANG = {"R": 30, "G": -90, "B": 150}
ORDER = "RGB"

TREE_C = np.array([-3.9, 0.35, 0])
PLANE_C = np.array([3.75, 0.0, 0])
U = 1.12         # one lattice step on screen
PR = 2.5         # plane radius


def E(c):
    a = np.radians(ANG[c])
    return np.array([np.cos(a), np.sin(a), 0.0])


def N(c):
    a = np.radians(ANG[c] + 90)
    return np.array([np.cos(a), np.sin(a), 0.0])


def tint(hex_, f):
    c = np.array(color_to_rgb(hex_))
    return rgb_to_color(c + (1 - c) * f)


def ppos(rec):
    return PLANE_C + U * sum(rec[i] * E(c) for i, c in enumerate(ORDER))


# main tree: name -> (parent, colour, tip in limb coords (outward, sideways))
MAIN = {
    "rA": (None, "R", (1.0, 0.0)), "rB": ("rA", "R", (1.8, 0.45)), "rC": ("rA", "R", (1.75, -0.55)),
    "rD": ("rB", "R", (2.5, 0.85)), "rE": ("rB", "R", (2.55, 0.12)),
    "gA": (None, "G", (0.95, 0.0)), "gB": ("gA", "G", (1.75, 0.55)), "gF": ("gB", "G", (2.5, 0.78)),
    "gC": ("gA", "G", (1.7, -0.45)), "gD": ("gC", "G", (2.45, -0.12)), "gE": ("gC", "G", (2.35, -0.98)),
    "bA": (None, "B", (1.0, 0.0)), "bB": ("bA", "B", (1.75, 0.5)), "bC": ("bA", "B", (1.8, -0.35)),
    "bD": ("bC", "B", (2.55, -0.45)),
}
SCRIPT = ["rD", "gF", "bB", "rE", "gB", "bD", "rB", "gD", "bC", "rC", "gE", "bA", "rA", "gC"]
LIMB0 = {"A": (None, (1.0, 0.0)), "B": ("A", (1.8, 0.5)), "C": ("A", (1.75, -0.4)), "D": ("C", (2.5, -0.55))}


class Tree:
    """Edges and tip dots for a rooted Hackenbush tree. pos(name) gives the tip point."""

    def __init__(self, spec, root, scale=0.95, width=10, absolute=False):
        self.spec, self.root = spec, root
        self.edges, self.tips, self.alive = {}, {}, set(spec)
        pts = {}
        for name, (par, c, tip) in spec.items():
            if absolute:
                pts[name] = root + scale * np.array([tip[0], tip[1], 0])
            else:
                pts[name] = root + scale * (tip[0] * E(c) + tip[1] * N(c))
        self.pts = pts
        for name, (par, c, _) in spec.items():
            a = root if par is None else pts[par]
            ln = Line(a, pts[name], color=COL[c], stroke_width=width)
            ln.set_cap_style(CapStyleType.ROUND)
            self.edges[name] = ln
            self.tips[name] = Dot(pts[name], radius=0.055 * width / 10, color=INK)
        self.ground = VGroup(
            Circle(radius=0.2 * width / 10, color=INK, stroke_width=3).set_fill("#5b5148", 1).move_to(root),
            Dot(root, radius=0.05 * width / 10, color=BG),
        )

    def children(self, e):
        return [f for f, (p, _, _) in self.spec.items() if p == e]

    def subtree(self, e):
        out, st = [], [e]
        while st:
            x = st.pop()
            out.append(x)
            st += self.children(x)
        return [x for x in out if x in self.alive]

    def depth_order(self):
        def d(e):
            k = 0
            while self.spec[e][0] is not None:
                e, k = self.spec[e][0], k + 1
            return k
        return sorted(self.spec, key=d)

    def group(self, names):
        return VGroup(*[VGroup(self.edges[n], self.tips[n]) for n in names])

    def all(self):
        return VGroup(self.ground, self.group(list(self.spec)))

    def counts(self):
        return [sum(1 for e in self.alive if self.spec[e][1] == c) for c in ORDER]


def readout(counts, font_size=40):
    m = min(counts)
    red = [x - m for x in counts]
    parts = [(r"\langle", INK)]
    for i, c in enumerate(ORDER):
        parts += [(str(counts[i]), COL[c]), ("," if i < 2 else r"\rangle", INK)]
    if m:
        parts += [(r"\;=\;\langle", INK)]
        for i, c in enumerate(ORDER):
            parts += [(str(red[i]), COL[c]), ("," if i < 2 else r"\rangle", INK)]
    parts += [(r"\;=\;", INK)]
    terms = [(SYM[c] + str(red[i]), COL[c]) for i, c in enumerate(ORDER) if red[i]]
    if not terms:
        parts += [("0", INK)]
    for k, t in enumerate(terms):
        if k:
            parts += [("+", INK)]
        parts += [t]
    m = MathTex(*[p for p, _ in parts], font_size=font_size)
    for i, (_, col) in enumerate(parts):
        m[i].set_color(col)
    return m


def words(s):
    return len(re.sub(r"\$[^$]*\$", " x ", s).split())


class ThreePlayerHackenbush(Scene):
    # ------------------------------------------------------------------ helpers
    def cap(self, s):
        t = Tex(s, font_size=31, color=INK,
                tex_to_color_map={NAME[c]: COL[c] for c in ORDER})
        if t.width > 13.2:
            t.scale_to_fit_width(13.2)
        return t.to_edge(DOWN, buff=0.3)

    def say(self, s, hold=None, swap=0.9):
        new = self.cap(s)
        if self.caption is not None:
            self.play(FadeOut(self.caption, shift=0.15 * UP), FadeIn(new, shift=0.15 * UP), run_time=swap)
        else:
            self.play(FadeIn(new, shift=0.15 * UP), run_time=swap)
        self.caption = new
        w = self.read(s) if hold is None else hold
        if w > 0:
            self.wait(w)

    @staticmethod
    def read(s):
        return 1.6 + 0.27 * words(s)

    def ring_to(self, c, run_time=0.6):
        self.mover = c
        self.play(self.ring.animate.move_to(self.tokens[c]), run_time=run_time)

    def set_readout(self, counts, run_time=0.8):
        new = readout(counts).move_to(self.readout_anchor)
        if self.ro is None:
            self.play(FadeIn(new), run_time=run_time)
        else:
            self.play(FadeTransform(self.ro, new), run_time=run_time)
        self.ro = new

    def cut(self, tree, e, run_time=1.3):
        """Snip edge e of tree: a gold tick, then the edge and all it holds up fall."""
        names = tree.subtree(e)
        a, b = tree.edges[e].get_start(), tree.edges[e].get_end()
        mid = (a + b) / 2
        d = (b - a) / np.linalg.norm(b - a)
        perp = np.array([-d[1], d[0], 0])
        tick = Line(mid - 0.22 * perp, mid + 0.22 * perp, color=GOLD, stroke_width=7)
        self.play(Create(tick), Indicate(tree.edges[e], scale_factor=1.06, color=GOLD), run_time=0.6)
        falling = VGroup(tree.group(names), tick)
        tree.alive -= set(names)
        self.play(falling.animate.shift(2.6 * DOWN).rotate(0.35).set_opacity(0),
                  rate_func=rate_functions.ease_in_quad, run_time=run_time)
        self.remove(falling)
        return names

    def step_value(self, old, new, c, run_time=1.0, keep=True):
        arr = Arrow(ppos(old), ppos(new), buff=0.16, color=COL[c], stroke_width=6,
                    max_tip_length_to_length_ratio=0.28, max_stroke_width_to_length_ratio=12)
        self.play(GrowArrow(arr), self.val.animate.move_to(ppos(new)), run_time=run_time)
        if keep:
            self.trail.add(arr)
        return arr

    # ------------------------------------------------------------------ the film
    def construct(self):
        self.camera.background_color = BG
        self.caption, self.ro = None, None
        self.title_card()
        self.setup_board()
        self.rules()
        self.value_intro()
        self.play_game()
        self.zero_game()
        self.kingmaker()
        self.finale()

    def title_card(self):
        t = Tex("Three-player Hackenbush", font_size=72, color=INK)
        s = Tex("and the third sign", font_size=40, color=GREY).next_to(t, DOWN, buff=0.35)
        tri = VGroup(*[Line(ORIGIN, 0.55 * E(c), color=COL[c], stroke_width=8) for c in ORDER])
        for l in tri:
            l.set_cap_style(CapStyleType.ROUND)
        tri.next_to(t, UP, buff=0.5)
        self.play(LaggedStart(*[Create(l) for l in tri], lag_ratio=0.3), run_time=1.4)
        self.play(Write(t), run_time=1.6)
        self.play(FadeIn(s, shift=0.1 * UP))
        self.wait(3)
        self.play(FadeOut(VGroup(t, s, tri)))

    def setup_board(self):
        # turn tokens, top-left
        self.tokens = {}
        row = VGroup()
        for c in ORDER:
            disc = Circle(radius=0.3, color=COL[c], stroke_width=0).set_fill(COL[c], 1)
            sym = MathTex(SYM[c], font_size=34, color=WHITE).move_to(disc)
            nm = Tex(NAME[c], font_size=24, color=COL[c]).next_to(disc, DOWN, buff=0.12)
            tok = VGroup(disc, sym, nm)
            self.tokens[c] = disc
            row.add(tok)
        row.arrange(RIGHT, buff=0.9).move_to(np.array([-3.9, 3.0, 0]))
        arrows = VGroup(*[Arrow(row[i][0].get_right(), row[i + 1][0].get_left(), buff=0.12, color=GREY,
                                stroke_width=3, max_tip_length_to_length_ratio=0.3) for i in range(2)])
        back = CurvedArrow(row[2][0].get_top() + 0.05 * UP, row[0][0].get_top() + 0.05 * UP,
                           angle=0.55, color=GREY, stroke_width=3, tip_length=0.16)
        self.turnrow = VGroup(row, arrows, back)
        self.ring = Circle(radius=0.41, color=GOLD, stroke_width=6).move_to(self.tokens["R"])
        self.readout_anchor = np.array([3.75, 3.05, 0])
        self.mover = "R"

    def build_plane(self):
        g = VGroup()
        for c, lo in (("R", 150), ("G", 30), ("B", -90)):
            g.add(AnnularSector(inner_radius=0, outer_radius=PR, angle=120 * DEGREES, start_angle=lo * DEGREES,
                                fill_color=COL[c], fill_opacity=0.09, stroke_width=0).move_arc_center_to(PLANE_C))
        self.zones = g
        self.zone_labels = VGroup(*[
            Tex(f"{NAME[c]} runs out", font_size=24, color=COL[c]).move_to(PLANE_C - (PR - 0.55) * E(c))
            for c in ORDER])
        dots = VGroup()
        for m in range(-4, 5):
            for n in range(-4, 5):
                p = PLANE_C + U * (m * E("R") + n * E("G"))
                if np.linalg.norm(p - PLANE_C) < PR - 0.05:
                    dots.add(Dot(p, radius=0.03, color=LIGHT))
        arms = VGroup()
        labels = VGroup()
        for c in ORDER:
            ln = Line(PLANE_C, PLANE_C + PR * E(c), color=COL[c], stroke_width=4)
            arms.add(ln)
            lp = PLANE_C + (PR + 0.28) * E(c) if c != "G" else PLANE_C + PR * E(c) + np.array([0.3, 0.2, 0])
            labels.add(MathTex(SYM[c], font_size=36, color=COL[c]).move_to(lp))
        rim = Circle(radius=PR, color=LIGHT, stroke_width=1.5).move_to(PLANE_C)
        self.plane = VGroup(rim, dots, arms, labels)
        self.val = VGroup(Circle(radius=0.17, color=GOLD, stroke_width=4).set_fill(BG, 1),
                          Dot(radius=0.08, color=INK))
        self.trail = VGroup()

    # ------------------------------------------------------------------ act 1: rules
    def rules(self):
        self.tree = Tree(MAIN, TREE_C)
        t = self.tree
        self.play(GrowFromCenter(t.ground), run_time=0.8)
        anims = [AnimationGroup(Create(t.edges[n]), FadeIn(t.tips[n], scale=0.5)) for n in t.depth_order()]
        self.caption = None
        self.say(r"Three players take turns: Red ($+$), Green ($|$) and Blue ($|^2$).", hold=0)
        self.play(LaggedStart(*anims, lag_ratio=0.12), run_time=3.2)
        gl = Tex("ground", font_size=24, color=GREY).next_to(t.ground, LEFT, buff=0.2).shift(0.6 * DOWN)
        self.play(FadeIn(gl))
        self.wait(2.0)
        self.ground_label = gl
        self.say(r"The dot in the middle is the ground. On your turn you cut one edge of your own colour, "
                 r"and anything no longer joined to the ground falls away.")
        self.say(r"Turns go Red $\to$ Green $\to$ Blue: the same way multiplying by $|$ turns the arms, "
                 r"$+\to|\to|^2$.", hold=0)
        self.play(FadeIn(self.turnrow, shift=0.1 * DOWN), run_time=1.0)
        self.play(Create(self.ring), run_time=0.6)
        self.wait(self.read(self.caption.tex_string) + 0.5)
        self.say(r"If it is your turn and you have no edge left to cut, you lose. Exactly one player loses.")

    # ------------------------------------------------------------------ act 2: the value
    def value_intro(self):
        t = self.tree
        self.say(r"In this tree no edge holds up an edge of another colour, so nobody can touch anyone else's "
                 r"edges. All that matters is how many moves each player has left.")
        # count the edges limb by limb
        nums = VGroup()
        for c, k in zip(ORDER, t.counts()):
            names = [n for n in MAIN if MAIN[n][1] == c]
            self.play(*[Indicate(t.edges[n], color=tint(COL[c], 0.0), scale_factor=1.08) for n in names],
                      run_time=0.7)
            lbl = MathTex(str(k), font_size=40, color=COL[c]).move_to(TREE_C + 3.05 * 0.95 * E(c))
            self.play(FadeIn(lbl, scale=0.6), run_time=0.4)
            nums.add(lbl)
        self.say(r"Red has 5 edges, Green 6 and Blue 4. Write that as a colour recipe, "
                 r"$\langle 5,6,4\rangle$.", hold=0)
        first = MathTex(r"\langle", "5", ",", "6", ",", "4", r"\rangle", font_size=40, color=INK)
        for i, c in zip((1, 3, 5), ORDER):
            first[i].set_color(COL[c])
        first.move_to(self.readout_anchor)
        self.play(TransformFromCopy(nums, VGroup(first[1], first[3], first[5])),
                  *[FadeIn(first[i]) for i in (0, 2, 4, 6)], run_time=1.3)
        self.add(first)
        self.ro = first
        self.wait(self.read(self.caption.tex_string))
        self.say(r"A round of play uses up one edge of each colour, so adding one of each colour changes nothing. "
                 r"That is the pleccative rule: $+1+|1+|^2 1=0$.")
        self.set_readout(t.counts(), run_time=1.2)
        self.wait(1.0)
        self.build_plane()
        self.say(r"So the position is a pleccative integer: $\langle 5,6,4\rangle=\langle 1,2,0\rangle=+1+|2$, "
                 r"a point in the plane. (It happens to be $\sqrt{-3}$.)", hold=0)
        self.play(FadeOut(nums), Create(self.plane[0]), LaggedStart(*[FadeIn(d) for d in self.plane[1]],
                                                                       lag_ratio=0.01), run_time=1.5)
        self.play(LaggedStart(*[Create(a) for a in self.plane[2]], lag_ratio=0.25),
                  FadeIn(self.plane[3]), run_time=1.3)
        o = ppos((0, 0, 0))
        legs = VGroup(
            Line(o, ppos((1, 0, 0)), color=COL["R"], stroke_width=5),
            Line(ppos((1, 0, 0)), ppos((1, 2, 0)), color=COL["G"], stroke_width=5),
        )
        self.play(Create(legs[0]), run_time=0.7)
        self.play(Create(legs[1]), run_time=0.9)
        self.val.move_to(ppos((1, 2, 0)))
        self.play(FadeIn(self.val, scale=0.4), run_time=0.6)
        self.wait(self.read(self.caption.tex_string) - 2)
        self.play(FadeOut(legs), run_time=0.6)
        self.say(r"Who runs out first? The player whose arm the value points away from. "
                 r"Each colour's losing zone is the slice opposite its own arm.", hold=0)
        self.play(LaggedStart(*[FadeIn(z) for z in self.zones], lag_ratio=0.3), run_time=1.5)
        self.play(LaggedStart(*[Write(z) for z in self.zone_labels], lag_ratio=0.3), run_time=1.5)
        self.bring_to_front(self.plane[2], self.plane[3], self.val)
        self.wait(self.read(self.caption.tex_string))
        self.say(r"The value $+1+|2$ sits in Blue's zone: Blue has fewer edges than both others, "
                 r"counted the pleccative way. Prediction: Blue loses.", hold=0)
        badge_t = Tex(r"prediction: Blue loses", font_size=28, color=COL["B"])
        badge = VGroup(SurroundingRectangle(badge_t, color=COL["B"], buff=0.13, corner_radius=0.1,
                                            stroke_width=2).set_fill(BG, 1), badge_t)
        badge.move_to(np.array([0.95, -2.25, 0]))
        self.badge = badge
        self.play(Indicate(self.zones[2], color=COL["B"], scale_factor=1.0), run_time=1.0)
        self.play(FadeIn(badge, shift=0.1 * UP))
        self.wait(self.read(self.caption.tex_string))

    # ------------------------------------------------------------------ act 3: the game
    def move(self, k, run_cut=1.3, run_step=1.0):
        t = self.tree
        e = SCRIPT[k]
        c = MAIN[e][1]
        old = t.counts()
        m = min(old)
        self.cut(t, e, run_time=run_cut)
        new = t.counts()
        mo, mn = [x - m for x in old], [x - min(new) for x in new]
        self.set_readout(new, run_time=0.6)
        arr = self.step_value(mo, mn, c, run_time=run_step)
        nxt = ORDER[(k + 1) % 3]
        self.ring_to(nxt, run_time=0.5)
        return arr

    def round_done(self, faint=True):
        """Fade the round's three steps into a faint triangle."""
        tri = Polygon(ppos((1, 2, 0)), ppos((0, 2, 0)), ppos((0, 1, 0)), color=GREY, stroke_width=2)
        tri.set_fill(GOLD, 0.12)
        anims = [FadeOut(self.trail)]
        if not hasattr(self, "tri"):
            self.tri = tri
            anims.append(FadeIn(tri))
        self.play(*anims, run_time=0.8)
        self.bring_to_front(self.val)
        self.trail = VGroup()

    def play_game(self):
        self.say(r"Let's play. Red moves first.", hold=1.5)
        # move 0: red
        self.say(r"Red cuts a leaf. Red now has one move fewer, so the value takes one step away from the "
                 r"red arm: a step of $-1$.", hold=0)
        self.move(0)
        self.wait(self.read(self.caption.tex_string))
        self.say(r"Now the value lies on the $|$ arm, where Red and Blue are tied. A tie goes by turn order: "
                 r"from here Blue moves before Red, so Blue still runs out first.")
        # move 1: green
        self.say(r"Green cuts a leaf: a step of $-|1$, away from the green arm.", hold=0)
        self.move(1)
        self.wait(self.read(self.caption.tex_string))
        # move 2: blue
        self.say(r"Blue cuts a leaf: a step of $-|^2 1$.", hold=0)
        self.move(2)
        self.wait(2.0)
        self.say(r"One full round, and the value is back where it started: "
                 r"$(-1)+(-|1)+(-|^2 1)=0$. The colours cancel in threes.", hold=0)
        self.play(*[Indicate(a, scale_factor=1.15) for a in self.trail], run_time=1.2)
        self.wait(self.read(self.caption.tex_string))
        self.round_done()
        # round 2
        self.say(r"Round two traces the same little triangle.", hold=0)
        self.move(3)
        self.wait(1.5)
        self.ghost_blunder()
        self.say(r"So Green cuts a leaf instead.", hold=0)
        self.move(4)
        self.wait(1.0)
        self.move(5)
        self.wait(1.0)
        self.round_done()
        # rounds 3 and 4
        self.say(r"From here the game just runs. Each round removes one edge of each colour, "
                 r"and the value goes once round its triangle.", hold=0)
        for k in range(6, 12):
            self.move(k, run_cut=1.0, run_step=0.8)
            self.wait(0.6)
            if k % 3 == 2:
                self.round_done()
        # the end
        self.say(r"Red cuts its last edge. Green cuts, leaving one green edge standing.", hold=0)
        self.move(12)
        self.wait(0.8)
        self.move(13)
        self.wait(1.5)
        self.say(r"Blue's turn, and Blue has no edge left. Blue loses, just as the value said before "
                 r"the first move.", hold=0)
        cross = VGroup(Line(UL, DR), Line(UR, DL)).set_stroke(INK, 6).scale(0.22).move_to(self.tokens["B"])
        self.play(Create(cross), self.tokens["B"].animate.set_fill(tint(COL["B"], 0.55)), FadeOut(self.trail),
                  run_time=1.0)
        self.trail = VGroup()
        self.play(Indicate(self.badge, color=COL["B"]), run_time=1.2)
        self.wait(self.read(self.caption.tex_string))
        self.cross = cross

    def ghost_blunder(self):
        t = self.tree
        self.say(r"Could Green do better by cutting lower down? That would drop three green edges at once\dots",
                 hold=0)
        sub = t.subtree("gC")
        ghost = t.group(sub).copy()
        hl = VGroup(*[Line(t.edges[n].get_start(), t.edges[n].get_end(), color=GOLD, stroke_width=18,
                           stroke_opacity=0.45) for n in sub])
        for l in hl:
            l.set_cap_style(CapStyleType.ROUND)
        self.play(FadeIn(hl), run_time=0.8)
        self.wait(self.read(self.caption.tex_string) - 1)
        self.say(r"\dots and the value would jump three steps, to $\langle 3,2,3\rangle=\langle 1,0,1\rangle=-|1$, "
                 r"the middle of Green's own zone. Cutting a leaf is always best.", hold=0)
        self.play(VGroup(hl, ghost).animate.shift(2.2 * DOWN).set_opacity(0.0), t.group(sub).animate.set_opacity(0.25),
                  run_time=1.1)
        cur = (0, 2, 0)
        gpos = (1, 0, 1)
        ghost_val = self.val.copy().set_opacity(0.5)
        darr = DashedVMobject(Arrow(ppos(cur), ppos(gpos), buff=0.17, color=COL["G"], stroke_width=5,
                                    max_tip_length_to_length_ratio=0.12), num_dashes=14)
        steps = VGroup(*[Dot(ppos((0, 2 - k, 0)), radius=0.05, color=COL["G"]) for k in (1,)])
        self.play(Create(darr), ghost_val.animate.move_to(ppos(gpos)), FadeIn(steps), run_time=1.4)
        gl = MathTex(r"-|1", font_size=32, color=COL["G"]).next_to(ghost_val, LEFT, buff=0.12)
        self.play(FadeIn(gl), Indicate(self.zones[1], color=COL["G"], scale_factor=1.0), run_time=1.0)
        self.wait(self.read(self.caption.tex_string))
        self.play(FadeOut(VGroup(darr, ghost_val, gl, steps)), t.group(sub).animate.set_opacity(1.0), run_time=0.9)
        self.remove(hl, ghost)

    # ------------------------------------------------------------------ act 4: zero
    def zero_game(self):
        t = self.tree
        leftovers = VGroup(t.ground, t.group(list(t.alive)), self.ground_label)
        self.play(FadeOut(leftovers), FadeOut(self.badge), FadeOut(self.cross),
                  self.tokens["B"].animate.set_fill(COL["B"]), FadeOut(self.tri), run_time=1.0)
        self.ring_to("R")
        spec = {}
        for c in ORDER:
            for k, (p, tip) in LIMB0.items():
                spec[c + k] = (None if p is None else c + p, c, tip)
        z = Tree(spec, TREE_C)
        self.say(r"A curiosity: a tree that looks the same after a third of a turn.", hold=0)
        self.play(GrowFromCenter(z.ground), run_time=0.6)
        self.play(LaggedStart(*[AnimationGroup(Create(z.edges[n]), FadeIn(z.tips[n])) for n in z.depth_order()],
                              lag_ratio=0.1), run_time=2.5)
        self.set_readout(z.counts())
        self.play(self.val.animate.move_to(ppos((0, 0, 0))), run_time=1.0)
        self.wait(self.read(self.caption.tex_string))
        self.say(r"Turning it by $|$ moves every colour one arm round, and the picture comes back. "
                 r"So its value $z$ has $z=|z$, and the only such number is $0$.", hold=0)
        allz = z.all()
        self.play(Rotate(allz, angle=-120 * DEGREES, about_point=TREE_C), run_time=2.0)
        recol = {"R": "G", "G": "B", "B": "R"}
        self.play(*[z.edges[n].animate.set_color(COL[recol[n[0]]]) for n in spec], run_time=1.0)
        self.wait(self.read(self.caption.tex_string))
        self.say(r"And $0$ means what it meant for Conway: whoever moves first runs out first. "
                 r"Here that is Red.")
        self.play(FadeOut(z.all()), run_time=0.8)

    # ------------------------------------------------------------------ act 5: kingmaker
    def kingmaker(self):
        self.play(FadeOut(VGroup(self.plane, self.zones, self.zone_labels, self.val)), FadeOut(self.ro), run_time=1.0)
        self.ro = None
        K = {"r1": (None, "R", (-0.85, 1.15)), "g1": ("r1", "G", (-1.3, 2.3)),
             "r2": (None, "R", (0.85, 1.15)), "b1": ("r2", "B", (1.3, 2.3))}
        root = np.array([-4.2, -1.3, 0])
        k = Tree(K, root, scale=1.0, absolute=True)
        self.say(r"Now let colours stack. Each red edge holds up an edge of another colour, so Red can knock "
                 r"them down.", hold=0)
        self.play(GrowFromCenter(k.ground), run_time=0.6)
        self.play(LaggedStart(*[AnimationGroup(Create(k.edges[n]), FadeIn(k.tips[n])) for n in ["r1", "r2", "g1", "b1"]],
                              lag_ratio=0.25), run_time=2.0)
        self.wait(self.read(self.caption.tex_string))
        self.set_readout([2, 1, 1])
        self.say(r"Counting edges gives $\langle 2,1,1\rangle=+1$. With separate colours that would settle it: "
                 r"Green and Blue tie, Green moves first, so Green loses.")
        self.say(r"But here Red, moving first, gets to choose.", hold=0)
        heads = [Tex("if Red cuts left", font_size=28, color=INK), Tex("if Red cuts right", font_size=28, color=INK)]
        copies = []
        for i, x in enumerate((0.6, 4.4)):
            c = Tree(K, np.array([x, -1.25, 0]), scale=0.8, width=8, absolute=True)
            heads[i].move_to(np.array([x, 1.35, 0]))
            copies.append(c)
            self.play(TransformFromCopy(k.all(), c.all()), FadeIn(heads[i]), run_time=1.2)
        self.wait(1.5)
        # left: red cuts under green -> green has nothing
        a = copies[0]
        self.cut(a, "r1", run_time=1.1)
        self.ring_to("G")
        la = VGroup(Tex("no green edge left:", font_size=28, color=INK),
                    Tex("Green loses", font_size=30, color=COL["G"])).arrange(DOWN, buff=0.1)
        la.move_to(np.array([0.6, -1.95, 0]))
        self.play(FadeIn(la, shift=0.1 * UP))
        self.wait(2.0)
        # right: red cuts under blue -> green cuts, blue has nothing
        self.ring_to("R")
        b = copies[1]
        self.cut(b, "r2", run_time=1.1)
        self.ring_to("G")
        self.cut(b, "g1", run_time=1.1)
        self.ring_to("B")
        lb = VGroup(Tex("no blue edge left:", font_size=28, color=INK),
                    Tex("Blue loses", font_size=30, color=COL["B"])).arrange(DOWN, buff=0.1)
        lb.move_to(np.array([4.4, -1.95, 0]))
        self.play(FadeIn(lb, shift=0.1 * UP))
        self.wait(2.0)
        self.say(r"Red is safe either way and alone decides who loses: a kingmaker. No value can predict that. "
                 r"The outcome is a set, \{Green, Blue\}, like a hyperfield sum.")
        self.play(FadeOut(VGroup(k.all(), *[c.all() for c in copies], *heads, la, lb, self.ro)), run_time=1.0)
        self.ro = None

    # ------------------------------------------------------------------ finale
    def finale(self):
        self.play(FadeOut(self.caption), FadeOut(self.turnrow), FadeOut(self.ring), run_time=0.8)
        self.caption = None
        lines = VGroup(
            Tex(r"Separate colours: the values are the pleccative integers,", font_size=36, color=INK),
            Tex(r"and one round of play is $+1+|1+|^2 1=0$.", font_size=36, color=INK),
            Tex(r"The tripod's three arms are exactly the ties, where turn order decides.", font_size=36,
                color=INK),
            Tex(r"Stacked colours: kingmakers, and no value at all.", font_size=36, color=INK),
        ).arrange(DOWN, buff=0.35, aligned_edge=LEFT)
        lines[1].shift(0.4 * RIGHT)
        lines[2].shift(0.3 * DOWN)
        lines[3].shift(0.6 * DOWN)
        tri = VGroup(*[Line(ORIGIN, 0.45 * E(c), color=COL[c], stroke_width=7) for c in ORDER])
        tri.next_to(lines, UP, buff=0.6)
        self.play(LaggedStart(*[Create(l) for l in tri], lag_ratio=0.3), run_time=1.2)
        for i, l in enumerate(lines):
            self.play(FadeIn(l, shift=0.1 * UP), run_time=0.9)
            self.wait(3.5 if i != 0 else 0.6)
        self.wait(3)
        self.play(FadeOut(VGroup(lines, tri)), run_time=1.5)
        self.wait(0.5)
