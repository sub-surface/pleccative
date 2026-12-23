# Audit of the papers and the Lean files

December 2026, at commit 44a03f8. Written by Claude (Anthropic). It covers `paper/triaxial.typ`, `paper/planar.typ`,
`paper/constants.typ` and the five Lean files that were in `lean/`. The restructured paper is
`paper/pleccative-algebra.typ`, and its new Lean file is `lean/Beyond.lean`. The existing papers and Lean files were not
changed.

## Verdict

- The core arithmetic is right. I found no false theorem among the proved statements.
- One headline conjecture is false. Conjecture 13.1 (at most `(N − 1) n` zeros) fails for every `N ≥ 3`.
- The Lean is real: five files, no `sorry`, only Lean's three standard axioms. It covers the elementary part of the
  theory. About half of the main paper's theorems are formalised, and little of the two companion papers.
- The main weakness of the paper is organisation. One idea, folding the plane onto the tripod, explains several results
  that are proved separately, and results of very different depth are given equal weight.

## The papers

### Errors and gaps

| Where | Problem | Resolution |
|---|---|---|
| Conjecture 13.1 | False. On three rays `[10, 19x, 19x², 10x³]` has exactly 8 nonzero zeros, and the conjecture allows 6. | Lean: `Beyond.eight_zeros`, `Beyond.not_zeroConjecture`. For all `N ≥ 3`: Theorem 8.2 of the new paper. |
| Section 12, "none with more" | The random search is reported correctly, but it missed larger counts for every degree from 3 to 7: 8, 10, 14, 18, 20 instead of 6, 8, 10, 12, 14. | Exact certificates in `notes/flat/zero_counterexamples.py`. |
| Section 7, "the only map turning combination into fusion is the constant map with value +1" | The constant map 0 is a second one. The Lean theorem `no_exponential` assumes the values are nonzero, and the sentence omits this. | Corollary 4.2; Lean: `Beyond.real_semigroup_hom_const`. |
| Section 5, uniqueness of fusion | A sketch, as the paper says itself. A complete proof has to use distributivity on both sides: `(σ, m) * (τ, n) = (τ, mn)` is associative and distributes on one side only. | Theorem 5.2, Corollary 5.3; Lean: `Beyond.mul_classify`. |
| Abstract, "Most results are formally verified in Lean 4" | Overstated. Of 50 theorems, propositions, lemmas and corollaries, 24 carry a dagger and 2 more (8.2, 8.3) are proved in `Hedgehog.lean`. None of the 17 statements in `planar.typ` and `constants.typ` carries a dagger, although `Plane.lean` proves the ring theory behind the first of them. | Say which results are verified. |
| Theorem 3.6 (Mirabelle) | Correct, but it assumes more than it needs. | Theorem 4.3 drops commutativity and the rule on single rays; Lean: `Beyond.no_continuous_monoid`. |

### Weak points of presentation

- "Conjectures from elsewhere" (Section 13) is not used anywhere. Its entries on OpenAI's announcements match public
  reports from late 2026. The paper says that those proofs have not been reviewed, but the sentence that such proofs "are usually
  confirmed" has no support. I would remove the table.
- The golden, plastic, `N`-ray and `k`-nacci results are spread over four subsections. The first three are corollaries of
  Theorem 9.7.
- The exponential wave (Theorem 10.2) and the vector model (Proposition 5.13) are two views of one fact: a flat sum is
  the fold of an ordinary sum in the plane.
- One bibliography entry (`bravo`) prints as "Cube roots of −1: \eta and mu", because of LaTeX markup in the title.

### What I checked by computation

- `python tools/check.py` passes 8 of 8. It does not compile Lean, and the workflow file says so.
- All 15 scripts in `notes/` that need no download run cleanly and reproduce the numbers in `planar.typ`, including the
  240 roots of E₈ and the Jordan type 3⁸⁰ 2⁴. `notes/eta/any_constant.py` agrees with Theorem 9.7 in all 885 cases, but it
  takes about six and a half minutes.
- I did not run `notes/thompson/jordan3.py`, which downloads ATLAS matrices.
- The bracket gap, the distance formulas, the fold of polynomials and of the exponential series were tested on random
  input without a failure.

I read `constants.typ` and most of `planar.typ` and reran their scripts, but I did not re-derive their proofs line by
line. I skimmed the last part of `planar.typ`, on the nonagon.

## The Lean files

I rebuilt every file from a clean checkout with Lean 4.33.1 and the Mathlib commit named in `lean/lean-output.txt`
(0df444a).

| File | Theorems* | Result | Axioms |
|---|---|---|---|
| `Triaxial.lean` | 192 | 0 errors, 0 warnings, with three linters switched off | standard |
| `Axial.lean` | 90 | 0 errors | standard |
| `Plane.lean` | 85 | 0 errors | standard |
| `Hedgehog.lean` | 58 | 0 errors | standard |
| `Exponent.lean` | 32 | 0 errors, 1 linter warning | standard |

*Counted in the compiled environment, so automatically generated lemmas are included. The certificate counts 144
theorems and 28 definitions in the source of `Triaxial.lean`. "Standard" means `propext`, `Classical.choice` and
`Quot.sound`.

### What they prove

- **Triaxial.lean** proves the elementary theory of combination, separation, fusion, integer powers and logarithms on
  three rays: the criterion for associativity, distributivity, the solution sets of `b ⊕ x = a`, the triviality of maps
  from combination to a group, and the golden and plastic equations. The proofs are mostly case analysis on signs and
  magnitudes. This is appropriate, and the statements match the paper, apart from the sentence in Section 7
  mentioned above.
- **Hedgehog.lean** proves the deepest result of the original: for every `N`, the automorphisms of the `N`-ray system are
  the units of `ℤ/N`.
- **Axial.lean** treats the same system in other coordinates, with combination defined by folding a sum of vectors. Some
  of it goes beyond `Triaxial.lean`: a system of signs on a ring has an even number of signs, so three are impossible;
  no exponential into any group; the three-term flat sum. Its results are not under the certificate.
- **Plane.lean** is about a different system, the Eisenstein integers `ℤ[ω]`, in which addition is associative: units,
  division with remainder, primes and cubic residues. It supports `planar.typ`, whose later results on lattices, codes
  and Lie algebras are not formalised.
- **Exponent.lean** is about powers in the plane, for example that `2^(|1)` has size `1/√2` and is not in `ℤ[ω]`.

### What they do not prove

- *No topology.* `Triaxial.lean` never mentions continuity. The distance `tdist` is defined and used, but the file does
  not show that it is a metric (there is no triangle inequality).
- *The Galois statement is an abstract isomorphism.* `autEquivGal` composes the isomorphism with the units of `ℤ/N` with
  Mathlib's isomorphism for cyclotomic fields. It does not show that the actions on signs and on roots of unity
  correspond, or that the mirror is complex conjugation. Both are true, and the paper argues them in words.
- *The nine signs* in `Triaxial.lean` are statements about `ℤ/9`, settled by finite computation. They are not statements
  about numbers with nine signs.
- *Flat sums, maps preserving combination, equations with an arbitrary constant, `k`-nacci numbers and zeros of flat
  polynomials* are not covered, apart from the three-term sum in `Axial.lean`.

### Conventions a reader should know

Lean functions are total, so undefined values are filled in: `a ⊘ 0 = 0`, `log 0 = (+, 0)`, and `0ⁿ = 0` for every
`n ≠ 0`, including negative `n`. The paper calls division by 0 undefined and does not mention the convention. The
theorems carry the needed hypotheses, so nothing false is derived.

"0 warnings" for `Triaxial.lean` depends on lines 24–26, which switch off three linters. `lean-output.txt` records a
build of `Plane.lean` and `Axial.lean` only.

## What is new

`lean/Beyond.lean` compiles with no `sorry` and the same three axioms. One style linter, for unused section variables, is
switched off. It proves:

| Theorem | Content |
|---|---|
| `semigroup_hom_factors`, `cls_cm` | The largest associative quotient is `Γ/2Γ`: trivial for real magnitudes, parity for whole numbers |
| `no_continuous_monoid` | No continuous associative operation on three or more rays has the branch point as identity |
| `hom_classify`, `relabel_hom` | Maps preserving combination are relabellings with a scale. Proposition 5.9 proves this on paper for maps of one system to itself; this is a formal proof, and it covers maps between different systems |
| `mul_classify` | Every distributive multiplication is a sign table, injective in each argument, with a scale |
| `ring_hom_classify` | Maps preserving both operations are the injective homomorphisms of sign groups |
| `hom_prod` | A map of two variables that preserves combination depends on one of them only |
| `flatClosed_iff`, `prufer_flatClosed` | Flat equations are solvable exactly when the signs are divisible; the Prüfer 3-group qualifies |
| `not_flatClosed_zmod` | No finite cyclic group of signs qualifies |
| `eight_zeros`, `not_zeroConjecture` | The counterexample to Conjecture 13.1 |

These results are proved on paper only, and no mathematician has reviewed them:

- the failure of the conjecture for every `N ≥ 3` (Theorem 8.2), supported by exact certificates for 14 values of `N`;
- the bound `4n − 6` on three rays (Theorem 8.3);
- the distribution of values over the tower (Proposition 7.3);
- the category, K-theory, topology and logic of Part III. The K-theory rests on published theorems and on
  Theorem 12.1. Its content specific to these numbers is that matrices over `T` are monomial.

## How to reproduce

```
python tools/check.py                          # the repository's own checks
python notes/flat/zero_counterexamples.py      # exact certificates, a few seconds
typst compile paper/pleccative-algebra.typ     # the restructured paper
lake env lean lean/Beyond.lean                 # inside a Lean 4.33.1 project with Mathlib 0df444a
```
