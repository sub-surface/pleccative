"""Minimal replay of a three-player Hackenbush game, with its pleccative value.

Render:  python -m manim -qh replay3.py Replay
The tree and the moves come from verify_h3.py (replay_tree, replay_script), which checks them.
"""
import numpy as np
from manim import *
from verify_h3 import replay_tree, replay_script, make_game

BG = "#FAFAF8"
INK = "#1A1A1A"
MUTE = "#9A9A96"
FAINT = "#E4E3DE"
COL = {"R": "#D1453B", "G": "#2E9A4E", "B": "#2B6CD4"}
NAME = {"R": "RED", "G": "GREEN", "B": "BLUE"}
ANG = {"R": 30, "G": -90, "B": 150}
ORDER = "RGB"
FONT = "Segoe UI"

HUB = np.array([-3.4, 0.55, 0])
STEP, SLOT = 0.7, 0.42                 # radius per tree level, sideways gap between leaves
PC = np.array([3.6, -0.55, 0])         # value plane centre
U, PR = 0.7, 1.95                     # lattice step, plane radius

PAUSE = 0.4                            # time between cuts


def E(c, deg=0):
    a = np.radians(ANG[c] + deg)
    return np.array([np.cos(a), np.sin(a), 0.0])


def ppos(rec):
    m = min(rec)
    return PC + U * sum((rec[i] - m) * E(c) for i, c in enumerate(ORDER))


def value_markup(rec):
    m = min(rec)
    r = [x - m for x in rec]
    sym = {"R": "+", "G": "|", "B": "|²"}
    terms = [f'<span foreground="{COL[c]}">{sym[c]}{r[i]}</span>' for i, c in enumerate(ORDER) if r[i]]
    return f'<span foreground="{MUTE}"> + </span>'.join(terms) if terms else "0"


def label(s, size=22, color=INK, weight=NORMAL):
    return Text(s, font=FONT, font_size=size, color=color, weight=weight)


class Replay(Scene):
    def construct(self):
        self.camera.background_color = BG
        T = replay_tree()
        SUB, _ = make_game(T)
        self.script, _ = replay_script(T, SUB)
        self.T, self.SUB = T, SUB
        self.alive = set(T)
        self.caption = None

        self.build_tree()
        self.build_panel()
        self.intro()
        for k, e in enumerate(self.script):
            if k == 4:
                self.ghost("gC")
            self.move(k, e)
            self.after_move(k)
        self.ending()

    # ---------------------------------------------------------------- layout
    def build_tree(self):
        T = self.T
        kids = {e: sorted(f for f in T if T[f][0] == e) for e in T}
        depth, side = {}, {}
        for c in ORDER:
            roots = [e for e in T if T[e][0] is None and T[e][1] == c]
            leaves = []

            def walk(e, d):
                depth[e] = d
                if not kids[e]:
                    leaves.append(e)
                for f in kids[e]:
                    walk(f, d + 1)

            for r in roots:
                walk(r, 1)
            for i, e in enumerate(leaves):
                side[e] = (i - (len(leaves) - 1) / 2) * SLOT

            def fill(e):
                if e not in side:
                    side[e] = float(np.mean([fill(f) for f in kids[e]]))
                return side[e]

            for r in roots:
                fill(r)
        self.tip = {e: HUB + STEP * depth[e] * E(T[e][1]) + side[e] * E(T[e][1], 90) for e in T}
        self.edge = {}
        for e, (p, c) in T.items():
            a = HUB if p is None else self.tip[p]
            ln = Line(a, self.tip[e], color=COL[c], stroke_width=4.5)
            ln.set_cap_style(CapStyleType.BUTT)
            node = Square(side_length=0.07, stroke_width=0).set_fill(INK, 1).move_to(self.tip[e])
            self.edge[e] = VGroup(ln, node)
        self.hub = Square(side_length=0.16, stroke_width=0).set_fill(INK, 1).move_to(HUB)

    def build_panel(self):
        # turn indicator: three words, the mover in colour
        self.turn = VGroup(*[label(NAME[c], 20, FAINT, BOLD) for c in ORDER]).arrange(RIGHT, buff=0.45)
        self.turn.move_to(np.array([HUB[0], 3.35, 0]))
        self.bars = {c: Line(ORIGIN, RIGHT, stroke_width=3, color=COL[c]) for c in ORDER}
        for c, w in zip(ORDER, self.turn):
            self.bars[c].set_width(w.width).next_to(w, DOWN, buff=0.08).set_opacity(0)
        self.counter = label("", 18, MUTE)
        # value
        self.vhead = label("VALUE", 16, MUTE, BOLD).move_to(np.array([PC[0], 3.35, 0]))
        self.vtext = None
        self.ctext = None
        # plane
        zones = VGroup()
        for c in ORDER:
            mid = ANG[c] + 180
            zones.add(AnnularSector(inner_radius=0, outer_radius=PR, angle=120 * DEGREES,
                                    start_angle=(mid - 60) * DEGREES, fill_color=COL[c], fill_opacity=0.06,
                                    stroke_width=0).move_arc_center_to(PC))
        dots = VGroup()
        for m in range(-4, 5):
            for n in range(-4, 5):
                p = PC + U * (m * E("R") + n * E("G"))
                if np.linalg.norm(p - PC) < PR - 0.05:
                    dots.add(Square(side_length=0.035, stroke_width=0).set_fill(FAINT, 1).move_to(p))
        arms = VGroup(*[Line(PC, PC + PR * E(c), color=COL[c], stroke_width=2) for c in ORDER])
        self.zones = zones
        self.plane = VGroup(zones, dots, arms)
        self.dot = Square(side_length=0.15, stroke_width=0).set_fill(INK, 1).rotate(PI / 4)
        self.trail = VGroup()

    def counts(self):
        return [sum(1 for e in self.alive if self.T[e][1] == c) for c in ORDER]

    def set_value(self, run_time=0.25, animate=True):
        cnt = self.counts()
        v = MarkupText(value_markup(cnt), font=FONT, font_size=54).move_to(np.array([PC[0], 2.45, 0]))
        cs = MarkupText(" ".join(f'<span foreground="{COL[c]}">{cnt[i]}</span>' for i, c in enumerate(ORDER)),
                        font=FONT, font_size=20).next_to(v, DOWN, buff=0.22)
        cl = label("edges", 16, MUTE).next_to(cs, LEFT, buff=0.15)
        cs = VGroup(cl, cs)
        if self.vtext is None or not animate:
            if self.vtext is not None:
                self.remove(self.vtext, self.ctext)
            self.add(v, cs)
        else:
            self.play(FadeTransform(self.vtext, v), FadeTransform(self.ctext, cs), run_time=run_time)
        self.vtext, self.ctext = v, cs

    def set_turn(self, k, animate=True):
        c = ORDER[k % 3]
        anims = []
        for cc, w in zip(ORDER, self.turn):
            anims.append(w.animate.set_color(COL[cc] if cc == c else FAINT))
            anims.append(self.bars[cc].animate.set_opacity(1 if cc == c else 0))
        new = label(f"move {k + 1:02d}", 18, MUTE).next_to(self.turn, DOWN, buff=0.38)
        if animate:
            self.play(*anims, FadeTransform(self.counter, new), run_time=0.15)
        else:
            for cc, w in zip(ORDER, self.turn):
                w.set_color(COL[cc] if cc == c else FAINT)
                self.bars[cc].set_opacity(1 if cc == c else 0)
            self.remove(self.counter)
            self.add(new)
        self.counter = new

    def say(self, s, hold):
        t = MarkupText(s, font=FONT, font_size=24, color=INK, line_spacing=0.9)
        if t.width > 12.5:
            t.scale_to_fit_width(12.5)
        t.to_edge(DOWN, buff=0.4)
        if self.caption is not None:
            self.play(FadeOut(self.caption), FadeIn(t), run_time=0.3)
        else:
            self.play(FadeIn(t, shift=0.08 * UP), run_time=0.3)
        self.caption = t
        self.wait(hold)

    def unsay(self):
        if self.caption is not None:
            self.play(FadeOut(self.caption), run_time=0.3)
            self.caption = None

    def c(self, col, s):
        return f'<span foreground="{COL[col]}">{s}</span>'

    # ---------------------------------------------------------------- beats
    def intro(self):
        T = self.T
        order = sorted(T, key=lambda e: np.linalg.norm(self.tip[e] - HUB))
        self.play(FadeIn(self.hub, scale=0.5), run_time=0.4)
        self.play(LaggedStart(*[Create(self.edge[e][0]) for e in order], lag_ratio=0.06),
                  LaggedStart(*[FadeIn(self.edge[e][1]) for e in order], lag_ratio=0.06), run_time=1.8)
        self.play(FadeIn(self.turn), FadeIn(self.vhead), FadeIn(self.plane), run_time=0.6)
        self.set_value(animate=False)
        self.dot.move_to(ppos(self.counts()))
        self.play(FadeIn(self.vtext), FadeIn(self.ctext), FadeIn(self.dot, scale=0.5), run_time=0.6)
        self.set_turn(0, animate=False)
        self.play(FadeIn(self.counter), run_time=0.3)
        self.say(f"Cut an edge of your colour on your turn. If you can't move, you lose.\n"
                 f"Turns go {self.c('R','red')} → {self.c('G','green')} → {self.c('B','blue')}.", 3.2)
        self.say(f"The value points away from {self.c('B','blue')}’s arm, so {self.c('B','blue')} "
                 f"will run out first.", 3.0)
        self.play(Indicate(self.zones[2], scale_factor=1.0, color=COL["B"]), run_time=0.8)
        self.unsay()

    def move(self, k, e):
        c = self.T[e][1]
        old = self.counts()
        names = [x for x in self.SUB[e] if x in self.alive]
        self.alive -= set(names)
        new = self.counts()
        grp = VGroup(*[self.edge[x] for x in names])
        seg = Line(ppos(old), ppos(new), color=COL[c], stroke_width=2.5)
        self.trail.add(seg)
        self.play(grp.animate.set_opacity(0).shift(0.12 * DOWN), self.dot.animate.move_to(ppos(new)),
                  Create(seg), run_time=0.3)
        self.remove(grp)
        self.set_value()
        if k + 1 < len(self.script) + 1:
            self.set_turn(k + 1)
        self.wait(PAUSE)

    def after_move(self, k):
        if k == 0:
            self.say(f"The value is on the {self.c('G','|')} arm: {self.c('R','red')} and "
                     f"{self.c('B','blue')} are tied.\n{self.c('B','Blue')} moves sooner, so "
                     f"{self.c('B','blue')} still runs out first.", 3.4)
            self.unsay()
        elif k == 2:
            tri = Polygon(*[s.get_start() for s in self.trail], stroke_width=0).set_fill(INK, 0.08)
            self.play(FadeIn(tri), run_time=0.3)
            self.say(f"One round: {self.c('R','−1')} {self.c('G','−|1')} {self.c('B','−|²1')} = 0.\n"
                     f"The value is back where it started.", 3.2)
            self.play(FadeOut(tri), run_time=0.3)
            self.unsay()
        if k % 3 == 2:
            self.play(FadeOut(self.trail), run_time=0.15)
            self.trail = VGroup()

    def ghost(self, e):
        names = [x for x in self.SUB[e] if x in self.alive]
        cnt = self.counts()
        gc = [x - (len(names) if c == "G" else 0) for x, c in zip(cnt, ORDER)]
        hl = VGroup(*[self.edge[x][0].copy().set_stroke(INK, 9, opacity=0.12) for x in names])
        ghost = self.dot.copy().set_fill(COL["G"], 0.6)
        seg = DashedLine(ppos(cnt), ppos(gc), color=COL["G"], stroke_width=2, dash_length=0.06)
        gv = MarkupText(self.c("G", "−|1"), font=FONT, font_size=26).next_to(ppos(gc), LEFT, buff=0.2)
        self.play(FadeIn(hl), run_time=0.3)
        self.play(Create(seg), ghost.animate.move_to(ppos(gc)), FadeIn(gv), run_time=0.5)
        self.say(f"A greedy cut here drops 3 edges.\nThe value would jump to "
                 f"{self.c('G','−|1')}, {self.c('G','green')}’s own losing zone.", 3.6)
        self.play(FadeOut(VGroup(hl, ghost, seg, gv)), run_time=0.3)
        self.unsay()

    def ending(self):
        w = self.turn[2]
        strike = Line(w.get_left(), w.get_right(), color=INK, stroke_width=2.5)
        self.play(Create(strike), FadeOut(self.trail), run_time=0.4)
        self.say(f"{self.c('B','Blue')} has no edge left. {self.c('B','Blue')} loses, "
                 f"as the value said from the start.", 3.5)
        self.unsay()
        self.wait(1.0)
