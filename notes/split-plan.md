# Plan: main paper, supplements, standalone papers (draft, Dec 11, 2026)

Goal: keep `triaxial.typ` a coherent core paper on T, move tangents to shorter documents that can be read alone,
and use those documents (not the main paper) to bridge to `planar.typ`. All live in `paper/` and share `lib/triaxial-lib.typ`, `lib/triaxial-paper.typ` and
`triaxial.bib`; cross-references between documents by title and section, not by label.

## Core: `triaxial.typ` — "Triaxial numbers"
Part I unchanged (tripod, combination, separation, fusion, powers/roots/logs, no exponential).
Part II trimmed to what the core needs: nine signs and the tower (with roots in the tower), symmetries and
primes (the "thread of Part II"), changing the constant, equations over T (§12, incl. open problems), and a new
**Conjectures about T** section (from notes/conjectures.md). Appendices: Lean certificate, data, contributions.

## Supplements (S) and standalone papers (P)

| doc | content moved / new | bridge to planar? |
|---|---|---|
| S1 `tower.typ` — The tower of signs | Prüfer group, Galois/Frobenius, primes on the hedgehog, Fig. 9 (power maps, deltoid, Kakeya), Kakeya over Z/3^n (Arsovski, Dhar), Weber's problem for 3 | yes: Q(ζ_{3^n}) are the fields of the planar paper |
| S2 `tables.typ` — Sign tables | current §11 (tables, Fibonacci and Pascal, brackets sign by sign) | — |
| S3 `constants.typ` — Natural constants of T | golden/plastic/k-nacci, κ_k, a_*, flat exponential zeros; a table of every constant with its equation and where it arises | Pisot numbers, Lehmer |
| P1 `flat.typ` — Flat sums and flat polynomials | flat sum, flat separation, zeros (2n question), tropical viewpoint | — |
| P2 `games.typ` — Halves, thirds and three-player games | current Part III (surreal magnitudes, games, hackenbush) | — |
| P3 `cubic-signs.typ` — Cubic residue symbols as signs (new) | the cubic residue symbol (a/π)_3 takes values in the three cube roots of unity and is multiplicative, so it assigns each integer a sign that fuses: a rule of signs for every Eisenstein prime; cubic reciprocity as a statement about fusion; Patterson's cubic Gauss sums (OAI 023) | the natural meeting point of triaxial (signs) and planar (Eisenstein integers) |

## Status (Dec 11, 2026)
- Shared page style and environments: `triaxial-paper.typ` (`#show: paper.with(title: ...)`); Lean daggers
  link to the index only in a document that has one.
- S3 started as `constants.typ`, "Constants of the tripod": the arithmetic of the N-ray roots (moved from §9.4),
  nested radicals (new: the golden radical reaches phi from every start; with -1 a fixed point |1/phi and a
  2-cycle from a^3 + 2a - 1 = 0; kappa = cbrt(1 - cbrt(1 - ...))), closed forms (moved from Appendix C),
  table of constants (moved from Appendix B). The core keeps Prop. 9.4, its table and the five-ray 1/rho.
- Not yet moved: k-nacci (§9.6) and the flat-exponential zeros; decide whether they are core.

## Order of work (proposal)
1. Conjectures section in the core (small, self-contained).
2. S3 constants (gathers material already present; little risk).
3. S1 tower (largest move; check every @ref that crosses the cut).
4. P3 cubic signs (new mathematics; check claims carefully).
5. S2, P1, P2 as time allows.
tools/check.py must learn the new documents (Typst compile list, terms check).
