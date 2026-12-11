"""triaxial_map.py -- draw the map of lean/Triaxial.lean as a picture.

    python tools/triaxial_map.py        reads paper/cert/Triaxial.cert.json, writes paper/cert/Triaxial-map.png

Every declaration sits on a circle, grouped by section in file order (clockwise from the top). A curve joins
each declaration to the earlier ones its statement or proof uses: coloured when it uses a theorem, faint
grey when it uses a definition (the two basic types, ANum and Sign, are used everywhere and left out).
Dot size = how many later declarations use it. Filled dot = cited in paper/triaxial.typ or paper/planar.typ; hollow = helper;
square = definition. Run tools/triaxial_cert.py first: it records what each declaration uses.
"""
import json, math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.path import Path
from matplotlib.patches import PathPatch, Wedge

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
CERT = os.path.join(ROOT, "paper", "cert", "Triaxial.cert.json")
OUT = os.path.join(ROOT, "paper", "cert", "Triaxial-map.png")
SKIP = {"ANum", "Sign"}
PALETTE = ["#E5262D", "#1F5FFF", "#12A150", "#F28E2B", "#8E44AD", "#17A2B8", "#C2185B", "#8C6D46", "#D4A017"]
GAP = 2.5          # empty slots between sections


def main():
    cert = json.load(open(CERT, encoding="utf8"))
    decls = cert["decls"]
    sections = list(dict.fromkeys(d["section"] for d in decls))
    colour = {s: PALETTE[i % len(PALETTE)] for i, s in enumerate(sections)}
    used_by = {d["name"]: 0 for d in decls}
    for d in decls:
        for u in d["uses"]:
            used_by[u] += 1

    # angles: clockwise from the top, with a gap between sections
    slot, pos, prev = 0.0, {}, None
    for d in decls:
        if prev is not None and d["section"] != prev:
            slot += GAP
        pos[d["name"]] = slot
        slot += 1
        prev = d["section"]
    total = slot + GAP
    ang = {n: math.pi / 2 - 2 * math.pi * p / total for n, p in pos.items()}
    xy = lambda n, r=1.0: (r * math.cos(ang[n]), r * math.sin(ang[n]))
    sec_of = {d["name"]: d["section"] for d in decls}
    kind_of = {d["name"]: d["kind"] for d in decls}

    fig, ax = plt.subplots(figsize=(13, 13))
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_xlim(-1.62, 1.62)
    ax.set_ylim(-1.62, 1.6)

    # section bands just inside the circle
    for s in sections:
        names = [d["name"] for d in decls if d["section"] == s]
        a0 = math.degrees(ang[names[-1]]) - 180 / total
        a1 = math.degrees(ang[names[0]]) + 180 / total
        ax.add_patch(Wedge((0, 0), 0.985, a0, a1, width=0.035, color=colour[s], alpha=0.85, lw=0))

    # edges: definitions first (faint), then theorems (coloured) on top
    for pass_defs in (True, False):
        for d in decls:
            for u in d["uses"]:
                if u in SKIP:
                    continue
                is_def = kind_of[u] != "theorem"
                if is_def != pass_defs:
                    continue
                p0, p1 = xy(u, 0.93), xy(d["name"], 0.93)
                dist = math.dist(p0, p1)
                pull = 0.55 - 0.25 * dist          # nearby pairs bow less, far pairs bundle through the middle
                ctrl = ((p0[0] + p1[0]) / 2 * pull, (p0[1] + p1[1]) / 2 * pull)
                path = Path([p0, ctrl, p1], [Path.MOVETO, Path.CURVE3, Path.CURVE3])
                if is_def:
                    ax.add_patch(PathPatch(path, fc="none", ec="#9a9a9a", lw=0.5, alpha=0.22))
                else:
                    ax.add_patch(PathPatch(path, fc="none", ec=colour[sec_of[u]], lw=1.1, alpha=0.55))

    # nodes and labels
    for d in decls:
        n, c = d["name"], colour[d["section"]]
        x, y = xy(n, 1.015)
        size = 14 + 7 * used_by[n]
        if d["kind"] != "theorem":
            ax.scatter([x], [y], s=size, marker="s", color=c, edgecolors="white", linewidths=0.6, zorder=3)
        elif d["role"] == "result":
            ax.scatter([x], [y], s=size, color=c, edgecolors="white", linewidths=0.6, zorder=3)
        else:
            ax.scatter([x], [y], s=size, facecolors="white", edgecolors=c, linewidths=1.2, zorder=3)
        deg = math.degrees(ang[n])
        lx, ly = xy(n, 1.06)
        left = math.cos(ang[n]) < 0
        ax.text(lx, ly, n, fontsize=7.2, family="DejaVu Sans Mono", color="#222222",
                rotation=deg + 180 if left else deg, rotation_mode="anchor",
                ha="right" if left else "left", va="center")

    # centre and title
    ax.text(0, 0.07, "Triaxial.lean", ha="center", va="center", fontsize=19, weight="bold", color="#222222")
    ax.text(0, -0.04, f"{cert['theorems']} theorems · {cert['definitions']} definitions", ha="center", fontsize=11.5, color="#444444")
    ax.text(0, -0.12, f"0 errors · 0 sorry · axioms: {', '.join(cert['axioms_used'])}", ha="center", fontsize=9.5, color="#2E6B3A")
    ax.text(0, 1.56, "What the Lean proves about triaxial arithmetic, and what each proof uses",
            ha="center", fontsize=15, weight="bold", color="#222222")
    ax.text(0, 1.49, "Each curve joins a result to an earlier one its proof uses (grey: uses a definition). "
            "Bigger dot = used more often.", ha="center", fontsize=10, color="#555555")

    # legend
    from matplotlib.lines import Line2D
    handles = [Line2D([], [], marker="o", ls="", color=colour[s], markersize=9, label=s) for s in sections]
    handles += [Line2D([], [], marker="o", ls="", color="#555", markersize=8, label="cited in the documents"),
                Line2D([], [], marker="o", ls="", markerfacecolor="white", markeredgecolor="#555", markersize=8, label="helper (used by a proof)"),
                Line2D([], [], marker="s", ls="", color="#555", markersize=8, label="definition")]
    ax.legend(handles=handles, loc="lower center", bbox_to_anchor=(0.5, -0.045), ncol=4, frameon=False, fontsize=9.5,
              handletextpad=0.3, columnspacing=1.4)
    fig.savefig(OUT, dpi=170, bbox_inches="tight", facecolor="white")
    print(f"wrote {os.path.relpath(OUT, ROOT)}")


if __name__ == "__main__":
    main()
