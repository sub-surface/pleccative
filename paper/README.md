# paper/

The papers on triaxial numbers and everything they read. Compile from the repo root:

```sh
python tools/build.py docs                       # all of them
typst compile paper/triaxial.typ triaxial.pdf    # the main paper; its latest export lives at the top of the repo
```

| Where | What |
|---|---|
| `triaxial.typ` | **Triaxial arithmetic**, the main paper. Statements marked with a dagger are checked in `lean/Triaxial.lean`. |
| `constants.typ` | Supplement: *Constants of the tripod*. |
| `planar.typ` | The planar companion: three arms in a plane. |
| `triaxial.bib` | One bibliography for all of them. |
| `lib/triaxial-lib.typ` | Symbols, colours, sign tables and drawing helpers. |
| `lib/triaxial-paper.typ` | Page style, theorem environments, Lean daggers; a supplement starts with `#import "lib/triaxial-paper.typ": *` and `#show: paper.with(title: "...")`. |
| `figures/` | Pictures, each drawn by a script in `tools/` (named in the figure's folder or the script's docstring); `prufer3/` is drawn by Typst. |
| `cert/` | The Lean certificate (`Triaxial.cert.json`) and the map of the Lean file, written by `tools/triaxial_cert.py` and printed in Appendix A. |

Planned supplements and standalone papers: `notes/split-plan.md`. PDFs of the supplements are written here and are not tracked.
