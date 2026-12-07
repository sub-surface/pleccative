# Contributing

This field is a few days old and moves fast. Contributions of every size are welcome, from "here is a worked
example that surprised me" to a Lean proof. The Discord server is where ideas start; this repo is where they get
written down, checked and credited.

## Ways to help

| You have… | Do this |
|---|---|
| **A question or idea** | Raise it on the server, or open an issue using the *Question / idea* template. |
| **A claim** ("the flat sum of … is always …") | Open an issue using the *Claim* template. If it survives a check, it gets a ledger entry (a short script that recomputes it) and your name next to it. |
| **A notation or rule proposal** | Use the *Proposal* template. It asks which system it is for (axial or planar), what it keeps, and what it gives up. Every system has to give something up (see `canon/CANON.md`, the no-go theorem). |
| **A write-up** (PDF, notes, a doc) | Add a row and a one-paragraph summary to [`community/README.md`](community/README.md), with a link to where it lives. |
| **A proof** | Pick an item marked *Lean* in [`community/OPEN-PROBLEMS.md`](community/OPEN-PROBLEMS.md). A paper proof is just as welcome: we can formalise it together. |
| **A site bug or idea** | Use the *Site* template. The playground's URL keeps its state, so paste the link. |
| **A Hackenbush puzzle** | Export the position from the editor on the site and attach the game file to an issue. |

## House rules

- **Notation.** axial numbers are written `+r`, `|r`, `−r`, one sign each; combining is `◎` (or `+` when it can't be
  misread), and the order-free sum is written `[x, y, z]`. Plane numbers use recipes `⟨a,b,c⟩` in the order
  (+, |, |²), and `|²` only ever means the Plane's blue direction. When in doubt, say which system you mean.
- **Say what you check.** "Checked for sizes up to 20 by brute force" is perfectly good; "proved" means a proof
  (on paper or in Lean). Mark guesses as conjectures.
- **Credit.** Use your server name or a handle of your choice. We credit ideas where they are used (book, site,
  canon). Tell us if you'd rather not be named.
- **AI use.** AI-assisted work is welcome if it is good, readable and checked. Say that it was AI-assisted,
  as the server's rules ask. This repo itself is written with Claude (see the README).

## Running the checks

```sh
pip install numpy sympy mpmath
python tools/check.py              # every check; --fast skips the slow ledgers
```

Credits, the scorecard, colours and terminology live in `data/*.toml`. To change them, edit the data file and run
`python tools/gen.py`, not the book or the site (see `tools/README.md`). Renaming a term? Add it to
`data/terms.toml` and the check lists every place that still uses the old word.

A pull request that changes a claim should change, or add, the script that checks it.
