# lean/

Machine-checked proofs (Lean 4 + Mathlib). Every file uses only the standard axioms; see `lean-output.txt` for
the compile log and `#print axioms`.

| File | Contents |
|---|---|
| `Plane.lean` | ℤ[ω] from scratch: ring, units, norm, division with remainder, Euclidean domain, Bézout and unique factorisation, splitting of primes, no ordering, FLT n=3 (via Mathlib), powers, colours mod p. Namespace `Plec`. |
| `Arms.lean` | The Arms: sign axioms and the no-go theorem (`no_three_signs`), the forced sign table, ◎ (`oplus`; Lean name `add360`) and its scorecard, the tug of war, the impossibility results (`no_assoc_combination`, `no_additive_cover`, `no_exponential`), multiplication, roots, `at_most_two`, the fair (flat) sum. Namespace `Arms`. |
| `Exponent.lean` | Exponents: Plane powers only for signs, √−3, i from the Plane, ℂ = ℝ + ℝ\|1, \|2^\|1\|² = ½. Namespace `PlecExp`. |
| `OtoorsTypst.lean` | The Discord's Typst notes, line by line: numbers as 0 or (sign, magnitude > 0), combination `cm`, separation `se` as a set (with every case: `se_diff`, `se_same_gt`, `se_self`, `se_same_lt`, `se_zero_left`), always one or two answers (`se_nonempty`, `se_ncard_le_two`), identities unique (`identity_unique`, `cm_eq_self`), fusion `tr` and its unique inverse, fission `fi`; exponentiation `zpow` (`a ^ n = (n·σ, mⁿ)`: `zpow_add`, `zpow_mul`, `tr_zpow`, `zpow_neg`, the sign table `zpow_sign_three_mul`, `zpow_two_sign`), exactly one square root (`sqrt_unique`), no cube root off `+` (`no_cube_root`), and no real exponent for a base off `+` (`no_real_exponential`). Fusion distributes over combination and separation (`tr_cm`, `cm_tr`, `tr_se`), and fission on the right (`fi_cm`). The logarithm `lg` turns fusion into adding (`lg_tr`, `lg_zpow`, `lg_inj`), and a "pleconator" (a second multiplicative inverse) exists only for `+1` (`pleconator`). Self-contained. Namespace `OtoorsTypst`. |

In the Lean files the arms are indexed `Fin 3` as 0 = +, 1 = |, 2 = the blue ray (the community's −).
A tripod point is a colour vector with at most one nonzero entry.

## Building

There is no Lake project yet (an open problem in `community/OPEN-PROBLEMS.md`). For now, from any Lake project with
Mathlib (on Windows, inside WSL):

```sh
lake env lean "/path/to/pleccative/lean/Plane.lean"   # about 3 minutes
```

Do the same for `Arms.lean`, `Exponent.lean` and `OtoorsTypst.lean` (or run `python tools/build.py lean` for all four). The book cites Lean names with `\lean{...}`; check them (and the names cited everywhere else) with
`python tools/check.py --only lean`, or compile everything with `python tools/build.py lean`
(set `PLEC_LEAN_PROJECT` to your Lake project inside WSL).
