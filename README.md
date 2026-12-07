# Pleccative numbers

What happens if numbers have a **third sign**? On 1 December 2026 someone drew a number line with three arms:
red **+**, blue **−** and a new green **|** (the *pleccative*). A [Discord community](https://discord.gg/6WYWe4fxw) grew up around it within a day; longer posts go on [r/pleccative](https://www.reddit.com/r/pleccative).
This repo is Leon's (and Claude's) working home for the mathematics, with credit to everyone on the server
whose ideas it uses.

**Site:** [pleccative.subsurfaces.net](https://pleccative.subsurfaces.net): playground, Arms & Plane, primes,
the colour race, Mandelbrot, the library of PDFs, and three-player Hackenbush.

## Two systems, in one paragraph

- **The Arms** (the community's system, also called *axial*). Every number is one size on one of three rays: `+r`,
  `|r` or `−r`. Same ray: sizes add. Different rays: the bigger one wins by the difference (`+5 ◎ |7 = |2`).
  Multiplying multiplies sizes and adds turns (+ = 0, | = ⅓, − = ⅔ of a turn), so `−1 × −1 = |1`.
  Addition is commutative but **not associative**, and every number has **two opposites**.
- **The Plane** (ℤ[ω], the Eisenstein integers). Numbers are recipes ⟨a,b,c⟩ = a + b·|1 + c·|²1 with
  +1 + |1 + |²1 = 0. Every law of ordinary arithmetic holds, at the price of numbers that sit between the arms.
- **The bridge:** `x ◎ y = snap(x + y)`. Add in the Plane, then subtract the middle total. The Arms are the Plane
  snapped after every step.

**Notation rule.** On the Arms the blue ray is written **−**, never |². The symbol **|²** belongs to the Plane, where
an honest minus also exists and is a different number. See [`canon/CANON.md`](canon/CANON.md).

## Map

| Folder | What lives there | Start with |
|---|---|---|
| [`canon/`](canon/) | Community reference: notation, rules, worked examples | `PINNED.md` (one screen), then `CANON.md` |
| [`triaxial.typ`](triaxial.typ), [`planar.typ`](planar.typ) | *Triaxial arithmetic*: the community write-up in Otoor's notation (⊕ = ◎, ⊗ = ×), checked against `lean/OtoorsTypst.lean`; and its planar sketch. Shared helpers in `triaxial-lib.typ`, pictures in [`figures/`](figures/) | `typst compile triaxial.typ` |
| [`community/`](community/) | Work by people on the server, open problems, how to propose things | `community/README.md` |
| [`paper/`](paper/) | Every LaTeX document: the book, the primer, cheat sheets, notes, posters | `paper/README.md` |
| [`lean/`](lean/) | Machine-checked proofs (Lean 4 + Mathlib) | `lean/README.md` |
| [`code/`](code/) | Python: reference implementation, claim ledgers, figure scripts | `code/README.md` |
| [`hackenbush/`](hackenbush/) | Three-player Hackenbush: the film and the surreal experiments | `hackenbush/README.md` |
| [`site/`](site/) | The website (Astro) and its Cloudflare Worker (API, Hackenbush rooms) | `site/README.md` |
| [`data/`](data/), [`tools/`](tools/) | Shared facts (credits, scorecard, colours, terms) and the scripts that check and generate | `tools/README.md` |
| [`notes/`](notes/) | Working notes between sessions (messy by design) | `notes/next-session.md` |

## Checking things yourself

Every number we quote is recomputed by a script, and every theorem the book cites in Lean is checked to exist.

```sh
python tools/check.py             # everything: ledgers, Lean citations, terminology, generated files, site tests
python tools/check.py --fast      # the same without the two slow ledgers
```

The same command runs on every push (`.github/workflows/check.yml`). Facts that appear in several places
(credits, the scorecard, colours, terminology) live once in [`data/`](data/) and are generated into the book, the
canon and the site: see [`tools/README.md`](tools/README.md).

Building: `python tools/build.py paper|site|lean|all` (MiKTeX for LaTeX, `npm ci` once in `site/`, Lean in WSL
with Mathlib, see `lean/README.md`).
Deploy: `npx wrangler deploy` from the repo root.

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md): ways to help, from posting a worked example to proving an open lemma in Lean.

## About AI

Much of this repo (prose, code and Lean) was written with Claude, an AI assistant, working with Leon. The
mathematics is checked by scripts and by Lean rather than taken on trust. Community members are credited by name
where their ideas appear.

## Licence

Code is MIT; writing and figures are CC BY 4.0. See [`LICENSE`](LICENSE).
