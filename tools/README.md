# tools/

Repo housekeeping. Python 3.11+ (standard library only, except the ledgers `check.py` runs).

| Script | What it does |
|---|---|
| `check.py` | Every check in one go: generated files fresh, test vectors fresh, no retired terms, every cited Lean name exists, every ledger passes, site tests pass. `--fast` skips the slow ledgers; `--only terms,lean` runs some. CI runs it on every push. |
| `gen.py` | Writes the generated files from `data/*.toml`. `--check` only reports what is stale. |
| `vectors.py` | Writes `site/test/vectors.json`: answers from the Python reference (`code/pleccative.py`) that the site's JavaScript engines are tested against. |
| `build.py` | `gen`, `paper`, `site`, `lean`, `all`, in the right order. |

## One source of truth

When a fact appears in more than one place, it lives in `data/` and the copies are generated:

| Edit this | Generates |
|---|---|
| `data/credits.toml` | the book's acknowledgements (`paper/gen/credits.tex`), the credits list in `community/README.md`, `site/src/data/credits.json` |
| `data/scorecard.toml` | the book's Table 5.1 (`paper/gen/scorecard.tex`), the table in `canon/CANON.md`, the `/arms` page |
| `data/palette.toml` | `\definecolor`s for every LaTeX document (`paper/gen/colours.tex`), `code/palette.py`, `site/src/data/palette.js` |
| `data/terms.toml` | the glossary in `canon/CANON.md`, and the retired-terms lint |

In Markdown files the generated part sits between `<!-- gen:NAME -->` and `<!-- /gen:NAME -->`; edit outside the
markers freely. Generated files are committed so that LaTeX and the site build without running anything first.

## Renaming a term

1. Add a `[[retired]]` entry to `data/terms.toml` with the old word as a regex and what to use instead.
2. `python tools/check.py --only terms` lists every straggler, file and line.
3. Fix them (or add an `allow` pattern for lines that mention the old word on purpose, such as "earlier: …").

`notes/`, `paper/archive/` and `hackenbush/research/` are history and are never linted.

## Changing how the Arms compute

The reference is `code/pleccative.py`. Change it, run `python tools/vectors.py`, then `node --test site/test/`:
the site's engines (`site/src/scripts/arms.js`, `playmath.js`) must agree with it case by case.
