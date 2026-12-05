# lean/

Machine-checked proofs (Lean 4 + Mathlib). Every file uses only the standard axioms; see `lean-output.txt` for
the compile log and `#print axioms`.

| File | Contents |
|---|---|
| `Plane.lean` | ℤ[ω] from scratch: ring, units, norm, division with remainder, Euclidean domain, Bézout and unique factorisation, splitting of primes, no ordering, FLT n=3 (via Mathlib), powers, colours mod p. Namespace `Plec`. |
| `Arms.lean` | The Arms: sign axioms and the no-go theorem (`no_three_signs`), the forced sign table, ◎ (`oplus`; Lean name `add360`) and its scorecard, the tug of war, the impossibility results (`no_assoc_combination`, `no_additive_cover`, `no_exponential`), multiplication, roots, `at_most_two`, the fair (flat) sum. Namespace `Arms`. |
| `Exponent.lean` | Exponents: Plane powers only for signs, √−3, i from the Plane, ℂ = ℝ + ℝ\|1, \|2^\|1\|² = ½. Namespace `PlecExp`. |

In the Lean files the arms are indexed `Fin 3` as 0 = +, 1 = |, 2 = the blue ray (the community's −).
A tripod point is a colour vector with at most one nonzero entry.

## Building

There is no Lake project yet (open problem 8 in `community/OPEN-PROBLEMS.md`). For now, from any Lake project with
Mathlib (in WSL):

```sh
lake env lean "/mnt/c/Users/Leon/Desktop/Psychograph/pleccative/lean/Plane.lean"   # about 3 minutes
```

Do the same for `Arms.lean` and `Exponent.lean`. The book cites Lean names with `\lean{...}`; check them with
`python code/lean_refs.py`.
