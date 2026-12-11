# lean/

Machine-checked proofs (Lean 4 + Mathlib). Every file uses only the standard axioms; see `lean-output.txt` for
the compile log and `#print axioms`.

| File | Contents |
|---|---|
| `Plane.lean` | ℤ[ω] from scratch: ring, units, norm, division with remainder, Euclidean domain, Bézout and unique factorisation, splitting of primes, no ordering, FLT n=3 (via Mathlib), powers, colours mod p. Namespace `Plec`. |
| `Axial.lean` | The axial system: sign axioms and the no-go theorem (`no_three_signs`), the forced sign table, ◎ (`oplus`; Lean name `add360`) and its scorecard, the tug of war, the impossibility results (`no_assoc_combination`, `no_additive_cover`, `no_exponential`), multiplication, roots, `at_most_two`, the fair (flat) sum. Namespace `Axial`. |
| `Exponent.lean` | Exponents: Plane powers only for signs, √−3, i from the Plane, ℂ = ℝ + ℝ\|1, \|2^\|1\|² = ½. Namespace `PlecExp`. |
| `Triaxial.lean` | The community document on triaxial arithmetic (`paper/triaxial.typ`, from Otoor's "An analysis of triaxial arithmetic", with Ellie's tripod geometry; the plane is `planar.typ`), result by result: distance on the tripod and combination as twice the midpoint (`half_cm_midpoint`), exactly when brackets matter (`assoc_three_rays`), combination `cm`, separation `se` (every case, including the missing `a = 0`), fusion `fu` and diffusion `fi` with all the distributive laws, whole-number powers `zpow`, why a triaxial `ln` loses the sign (`log_forgets_sign`), the logarithm `lg`, exponent pairs `epow`, the nine signs of η and μ, the category-theory facts (`cm_hom_trivial`, `no_exponential`), and the constants: φ as the one root of `x² = x ⊕ 1` (`gold_unique`), Binet on the axes (`binet_axes`), and the plastic number with one root of `x³ = x ⊕ 1` per ray (`cube_golden_iff`). Every declaration is cited by the document or used by a proof; **the map of what it proves is [`Triaxial.md`](Triaxial.md)**, regenerated with `python tools/triaxial_cert.py`. Self-contained. Namespace `Triaxial`. |
| `Hedgehog.lean` | The symmetries of the hedgehog with `N` rays (combination and fusion, signs in `ZMod N`) are exactly the multiplications of signs by units of `ZMod N` (`isAut_iff`), so the symmetry group is `(ZMod N)ˣ` (`autEquivUnits`) and is isomorphic to the Galois group of the `N`-th cyclotomic field over ℚ (`autEquivGal`). Three rays: 2 symmetries, the identity and the mirror (`card_three`); level `n` of the tower: `2 · 3ⁿ⁻¹` (`card_tower`). Self-contained. Namespace `Hedgehog`. |

In the Lean files the arms are indexed `Fin 3` as 0 = +, 1 = |, 2 = the blue ray (the community's −).
A tripod point is a colour vector with at most one nonzero entry.

## Building

There is no Lake project yet (an open problem in `community/OPEN-PROBLEMS.md`). For now, from any Lake project with
Mathlib (on Windows, inside WSL):

```sh
lake env lean "/path/to/pleccative/lean/Plane.lean"   # about 3 minutes
```

Do the same for `Axial.lean`, `Exponent.lean`, `Triaxial.lean` and `Hedgehog.lean` (or run `python tools/build.py lean` for all five). Check that every Lean name cited anywhere exists with
`python tools/check.py --only lean`, or compile everything with `python tools/build.py lean`
(set `PLEC_LEAN_PROJECT` to your Lake project inside WSL).
