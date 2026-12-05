# code/

Python (3.11+, numpy; some scripts need matplotlib, sympy, mpmath, numba, Pillow). Run from anywhere: paths are
relative to each script.

## Library

| Script | What it is |
|---|---|
| `pleccative.py` | Reference implementation of every model: the Arms (`oplus`, `osum` = flat sum, `anticombine`, snap), ℤ[ω], hyperfields, sign groups, orders. Exact arithmetic. Arms signs are indexed 0, 1, 2 = +, \|, −. |
| `primes.py` | Eisenstein primes, the cubic residue symbol, Jacobi sums. `python primes.py race 1e8` runs the colour race (writes `data/results_race.npz`). |

## Checks (ledgers)

Run them all with `python tools/check.py` from the repo root.

| Script | Checks |
|---|---|
| `verify.py` | The main claims ledger for the book and canon. `--quick` skips the slow hyperfield search (and writes nothing); a full run writes `data/results.json`. |
| `arms_check.py` | The Arms cheat sheet, by brute force. |
| `v4_check.py` | New claims in the v4 book (V1–V12). |
| `exponents_check.py` | Every number in `paper/exponents.tex` (E1–E22). |
| `foundations_check.py`, `axioms_check.py` | The foundations note; which field laws hold in each system. |
| `identities_check.py` | `community/identities.typ` (I1–I14): inverses, anticombination, negation, laws, maps. |
| `lean_refs.py` | Every `\lean{...}` citation in `paper/book/` names something that exists in `lean/`. |

## Figures and generated inputs

`figures.py` (shared helpers; colours come from `palette.py`, generated from `data/palette.toml`), `figures_basics.py`, `figures_foundations.py`, `figures_primes.py`,
`figures_v4.py`, `anim_geometry.py` (the GIF), `mandel_plec.py`, `mandel_zoom.py` (the zoom video),
`primer_figs.py`, `cheatsheet_primes.py`, `primes_poster.py`, `primes_poster_big.py`, `primes_windows.py`.
They write into `paper/figs/` or generate `.tex` inputs in `paper/`.

## Data

`data/` holds the colour race to 10⁸ (`results_race.npz`, `race_curves.npz` from `race_analysis.py`,
`race_1e8.log`) and the ledger output `results.json`. `export_site.py` turns the race into
`site/public/data/race.json`.
