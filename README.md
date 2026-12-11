# Pleccative numbers

What happens if numbers have a **third sign**? On 1 December 2026 someone drew a number line with three arms:
red **+**, blue **−** and a new green **|** (the *pleccative*). A [Discord community](https://discord.gg/6WYWe4fxw)
grew up around it within a day; longer posts go on [r/pleccative](https://www.reddit.com/r/pleccative).
This repo is where the mathematics is written up and checked, with credit to everyone whose ideas it uses.

**Site:** [pleccative.subsurfaces.net](https://pleccative.subsurfaces.net): a calculator for the triaxial numbers, interactive sign
tables, three-player Hackenbush, the paper as a PDF, and an open API (`/api/axial`).

## The triaxial numbers, in one paragraph

A triaxial number is **0**, or a **sign** and a **magnitude**: `+3`, `−2`, `|4`. The signs are `+ = 0`, `− = 1`,
`| = 2`, added mod 3.

- **Combination ⊕** is a tug of war. With the same sign, magnitudes add. With different signs, the bigger wins by
  the difference: `+5 ⊕ |7 = |2`. On the three-armed tripod it is *twice the midpoint*.
- **Fusion ⊗** adds signs and multiplies magnitudes: `−1 ⊗ −1 = |1`.
- **Separation ⊖** undoes combination, with one or two answers.

Both operations are *forced*: no other addition or multiplication behaves this well on three arms. The price is
that every number has two opposites, so brackets sometimes matter. Exactly when they do is a theorem.

**Read:** [`triaxial.typ`](triaxial.typ). It is the main document, every claim tagged ✓ Lean is machine-checked,
and its certificate is printed at the end. [`community/pinned.md`](community/pinned.md) is the one-screen version.

## Map

| Where | What |
|---|---|
| [`triaxial.typ`](triaxial.typ), [`triaxial.bib`](triaxial.bib) | **The main paper**: the triaxial numbers, from the definitions to η, the Prüfer group, sign tables and surreal magnitudes, with proofs and references. `typst compile triaxial.typ` |
| [`constants.typ`](constants.typ) | Supplement: *Constants of the tripod* (the roots on N rays, Galois groups, nested radicals, closed forms, table of constants). Shares the page style `triaxial-paper.typ`. |
| [`planar.typ`](planar.typ) | A sketch of the planar companion (three arms in a plane: π, Euler, 2^\|1). Under construction. |
| [`triaxial-lib.typ`](triaxial-lib.typ), [`figures/`](figures/) | The documents' shared Typst helpers, and their pictures (sign tables drawn by `tools/sign_tables.py`, the 729-sign figure by `tools/tower_729.py`). |
| [`lean/`](lean/) | Machine-checked proofs (Lean 4 + Mathlib). `Triaxial.lean` backs `triaxial.typ` result by result. |
| [`community/`](community/) | The pinned summary, work by people on the server, open problems, credits, glossary. |
| [`hackenbush/`](hackenbush/) | Three-player Hackenbush: the film, and experiments on "pleccative surreals". |
| [`site/`](site/) | The website (Astro) and its Cloudflare Worker (API, Hackenbush rooms). Older work on the plane lives in its planar corner. |
| [`code/`](code/), [`tools/`](tools/), [`data/`](data/) | The Python reference implementation and claim ledgers; the scripts that check, generate and build; shared facts. |
| [`archive/`](archive/) | Frozen history: the LaTeX book *On Pleccative Numbers* and its companions (v1 to v4). |
| [`notes/`](notes/) | Working notes between sessions (messy by design). |

## Checking things yourself

```sh
python tools/check.py           # everything: Lean citations and certificate, ledgers, terminology, Typst, site tests
python tools/check.py --fast    # without the slow ledger
```

The same command runs on every push (`.github/workflows/check.yml`). Building: `python tools/build.py docs|site|lean|all`
(Typst for the documents, `npm ci` once in `site/`, and Lean with Mathlib, see `lean/README.md`).

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md): ways to help, from posting a worked example to proving an open lemma in Lean.

## About AI

Much of this repo (prose, code and Lean) was written with Claude, an AI assistant, working with Leon. The
mathematics is checked by scripts and by Lean rather than taken on trust. Community members are credited by name
where their ideas appear.

## Licence

Code is MIT; writing and figures are CC BY 4.0. See [`LICENSE`](LICENSE).
