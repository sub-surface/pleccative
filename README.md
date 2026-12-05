# Pleccative numbers

Leon & Claude's write-up of the "third sign" (|, pleccative) that went viral on 1 Dec 2026.

```
paper/      pleccative.tex/.pdf   the paper, v3 (20 pp, Tufte layout); figs/ is generated
            foundations.tex/.pdf  companion note: the operations, the ten laws, and ordinary
                                  theorems in pleccative form, order (8 pp)
lean/       Plane.lean            the plane ℤ[ω] from scratch: CommRing, units, norm, division with
                                  remainder, Euclidean domain → Bézout + unique factorisation, both
                                  halves of the splitting of primes, order (least norm, no positive half,
                                  no ordered ring), FLT n=3 (via Mathlib), powers, colours mod p
            Arms.lean             the arms: sign axioms, no-go theorem, three-sign monoid lemma,
                                  ◎ = add360 (commutative, distributive, not associative, two opposites)
            lean-output.txt       compile log and `#print axioms` for both files
code/       pleccative.py         library: every model (add360, Eisenstein, hyperfields, sign groups, orders)
            verify.py             claims ledger for the paper (41 claims; `--quick` skips n=5 hyperfields)
            foundations_check.py  26 numerical checks for foundations.tex
            axioms_check.py       the ten field laws for add360, ℤ[ω], ℚ(ω), checked exhaustively
            primes.py             pleccative primes, residue colours, Jacobi sums; `python primes.py race 1e8`
            race_analysis.py      explicit-formula diagnostics for the colour race
            export_site.py        writes site/public/data/race.json from the race results
            figures*.py           regenerate every figure into paper/figs/ (figures_foundations.py: the note)
site/       pleccative.subsurfaces.net (Astro 7): calculator, turns, primes, colour race, other homes
canon/      CANON.md   community reference (v3 notation), PINNED.md   short pinned version
v1/, v2/    earlier versions of the paper
wrangler.toml   Cloudflare Worker `pleccative` (static assets from site/dist)
```

**Build**
- Paper: `cd paper && latexmk -pdf pleccative.tex` (MiKTeX). Python needs numpy and matplotlib.
- Lean (Mathlib, in WSL): `cd ~/rh/stage/landau && lake env lean "/mnt/c/.../Pleccative numbers/lean/Plane.lean"` (about 3 min; same for Arms.lean).
- Site: `cd site && npm install && npm run build` (copies both PDFs into `public/`), preview with `npx astro preview`.
- Deploy (not done yet): `npx wrangler deploy` from this folder.

**Notation (v3).** The arms are + (red), | (green) and |² (blue): the drawing's "negative" arm squares to |1, so it is written |². The honest −1 = ⟨0,1,1⟩ sits between | and |². Recipes ⟨a,b,c⟩ = a + bω + cω².

**LaTeX gotcha.** tufte-handout defers a full-width float's caption, so `\label` after `\caption` records the section number. Use `\flabel{figure}{...}` / `\flabel{table}{...}` (defined in both preambles) inside `figure`, `figure*`, `table`, `table*`; margin floats take a plain `\label`.

## Status (2026-12-03)
- **Paper v3:** Part I builds the basics slowly (multiplying is turning, adding is walking, dividing is turning back, the wishes, the no-go theorem). Part II covers primes, the cubic residue symbol, three Riemann hypotheses and the colour race to 10⁸. Part III covers the other homes; Part IV has curiosities. Proofs are in the appendices.
- **Foundations note** and **Plane.lean**: the ground floor, built constructively.
- **Lit check:** the hyperfield classification is **Baker–Jin, PAMS 2021**. The colour race and its zero explanation were not found in the literature (Rubinstein–Sarnak, Devin, arXiv:2412.14792 are the nearest).
- **Next:** deploy the site; Lean: Fermat's little theorem in ℤ[ω]/(π), cubic reciprocity, add360 uniqueness and the middle-colour bracket rule, a fast computable gcd.
