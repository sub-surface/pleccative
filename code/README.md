# code/

Python (3.11+, numpy). Run from anywhere: paths are relative to each script.

## Library

| Script | What it is |
|---|---|
| `pleccative.py` | Reference implementation, exact arithmetic: axial numbers (`oplus` = combination ⊕, `osum` = flat sum, `anticombine` = separation ⊖, snap), ℤ[ω], hyperfields, sign groups, orders. Here signs are indexed 0, 1, 2 = +, \|, − (the older orientation; `triaxial.typ` uses + = 0, − = 1, \| = 2, the mirror image, which gives the same tables). The site's engines are tested against it (`tools/vectors.py`). |
| `palette.py` | The shared colours (generated from `data/palette.toml`). |

## Checks (ledgers)

`python tools/check.py` runs them all.

| Script | Checks |
|---|---|
| `axial_check.py` | The axial reference sheet and `community/pinned.md`, by brute force. |
| `axioms_check.py` | Which field laws hold in each system. |
| `identities_check.py` | `community/identities.typ` (I1–I16): inverses, separation, negation, laws, maps. |

The book's figure scripts, the colour race and its data, and the ledgers for archived documents (including the book's main ledger, `verify.py`) are frozen in
`archive/v4/code/`. The pictures for `paper/triaxial.typ` are drawn by `tools/sign_tables.py` and `tools/triaxial_map.py`.
