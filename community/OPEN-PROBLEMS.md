# Open problems

Things nobody here has done yet. Tags: **Lean** (formalise a known result), **proof** (find one), **open** (we
don't know the answer), **lit** (find out whether it's already known), **build** (code or site).
Claim one on the server or in an issue so two people don't duplicate work.

## The axial system

1. **Bracket gap** (Lean). For three nonzero terms on three different rays, every bracketing lands at path distance
   *exactly* the smallest size from the flat sum (Olivia Maxwell's bound, sharpened; proved on paper in the book,
   Thm "The bracket gap", ch. 4, and checked in `code/axial_check.py` §7).
2. **Flat exponential = snapped Plane exponential** (Lean). E(z) := [1, z, z²/2!, …] equals snap(e^{ι(z)}), which
   gives the zeros of E(|r). Proved on paper in ch. 6 ("An exponential after all"), checked in `axial_check.py` §8.
3. **Uniqueness of the flat sum** (open). ◎ (`oplus`) is the only *binary* operation that is ordinary addition on all
   three lines (M0.1). Which natural conditions (symmetric, continuous, scale- and turn-equivariant, ordinary on
   each pair of arms, …) force the n-ary flat sum?
4. **Ray-pool solution sets** (proof). Olivia's Thm 5.1: a flat linear equation has at most two isolated solutions,
   or an interval. Classify exactly when each happens, and extend `at_most_two` to flat sums.
5. **Flat polynomials** (open). Roots occur where two ray totals tie (Olivia, Thm 6.1). How many roots can a degree
   n flat polynomial have per ray, sharply?
6. **Middle-colour bracket rule** (Lean). Formalise how bracketing changes a three-term sum.
7. ~~**Negation never undoes itself** (Lean).~~ Done: `Axial.no_involutive_negation` (`community/identities.typ` §5).
8. **Maps that respect ◎** (Lean, then open). They are 0, x ↦ c × x and x ↦ c × mirror(x) (proved for rational sizes,
   and for real sizes with continuity; `identities.typ` §7). Without continuity, are there wild ones? Which maps
   respect the flat sum?
9. **Anticombination on sets** (open). With A ◎ B = {a ◎ b}, what laws does ⊖ satisfy? Compare hyperfields.
10. **The one-dimensional results** (Lean). The ± line plus a pleccative ray: the earlier, different model.

## The Plane

11. **Lake project** (build). Add `lakefile.lean` and `lean-toolchain` so `lean/` builds with one command.
12. **Fermat's little theorem in ℤ[ω]/(π)** and **cubic reciprocity** (Lean).
13. **Division with remainder, ⅓ bound** (Lean). Lean proves N(r) ≤ ¾N(y). Nearest-point rounding gives ⅓.
14. **A fast computable gcd** (Lean/build).
15. **The colour race** (lit). Primes lean to the red arm up to 10⁸, explained by zeros of Hecke L-functions.
    We haven't found this in the literature; the nearest are Rubinstein–Sarnak, Devin and arXiv:2412.14792.
16. **3-adic 4^|1** (open). See `archive/v4/exponents.tex`.

## Bridges and geometry

17. **Products of tripods** (proof). T × T is intrinsically 2D but needs 4D for a tame embedding (Olivia,
    Thm 3.1(3), via K₃,₃). Write the argument out carefully.
18. **Pleccative surreals** (open). Does three-player Hackenbush give a three-player analogue of Conway's
    surreals? First experiments in `hackenbush/research/SURREALS.md`.
19. **Stacked colours in Hackenbush** (open). With stacked colours the loser becomes a set, like a hyperfield sum.
    Is there a value theory?

## Done recently (for reference)

At most two answers to subtraction (`at_most_two`); unique square roots (`sqrt_unique`); cube roots (`cube_roots`);
no associative combination (`no_assoc_combination`); no exponential (`no_exponential`); the sign table is forced
(`sign_table_forced`). All in `lean/Axial.lean`.
