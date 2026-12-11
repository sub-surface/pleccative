# tools/

Repo housekeeping. Python 3.11+ (standard library only, except the ledgers `check.py` runs).

| Script | What it does |
|---|---|
| `check.py` | Every check in one go: generated files fresh, test vectors fresh, no retired terms, every cited Lean name exists, every ledger passes, site tests pass. `--fast` skips the slow ledgers; `--only terms,lean` runs some. CI runs it on every push. |
| `gen.py` | Writes the generated files from `data/*.toml`. `--check` only reports what is stale. |
| `vectors.py` | Writes `site/test/vectors.json`: answers from the Python reference (`code/pleccative.py`) that the site's JavaScript engines are tested against. |
| `build.py` | `gen`, `docs`, `site`, `lean`, `all`, in the right order. |
| `triaxial_cert.py` | Checks that `paper/triaxial.typ` / `paper/planar.typ` and `lean/Triaxial.lean` cite each other, compiles the Lean, and writes the certificate the document prints (`paper/cert/Triaxial.cert.json`, `.md`, and the map picture via `triaxial_map.py`). `--check` skips Lean. |
| `prime_figures.py` | The prime races of the tower (`paper/figures/primes/race.png`), for the section on primes in `paper/triaxial.typ`. Needs numpy and matplotlib. |
| `sign_tables.py` | The pictures of Leon's sign tables with many signs (`paper/figures/tables/`), the GIF, and the Typst tiling figure. |

## One source of truth

When a fact appears in more than one place, it lives in `data/` and the copies are generated:

| Edit this | Generates |
|---|---|
| `data/credits.toml` | the credits list in `community/README.md`, `site/src/data/credits.json` |
| `data/scorecard.toml` | the axial-vs-planar table in `community/posts/planar-vs-axial.md` and on the site |
| `data/palette.toml` | `code/palette.py`, `site/src/data/palette.js` |
| `data/terms.toml` | the glossary in `community/README.md`, the site's tooltips, and the retired-terms lint |

In Markdown files the generated part sits between `<!-- gen:NAME -->` and `<!-- /gen:NAME -->`; edit outside the
markers freely. Generated files are committed so that the site builds without running anything first.

## Renaming a term

1. Add a `[[retired]]` entry to `data/terms.toml` with the old word as a regex and what to use instead.
2. `python tools/check.py --only terms` lists every straggler, file and line.
3. Fix them (or add an `allow` pattern for lines that mention the old word on purpose, such as "earlier: …").

`notes/`, `archive/` and `hackenbush/research/` are history and are never linted or checked.

## Changing how the axial numbers compute

The reference is `code/pleccative.py`. Change it, run `python tools/vectors.py`, then `node --test site/test/`:
the site's engine (`site/src/scripts/triaxial.js`) must agree with it case by case.
