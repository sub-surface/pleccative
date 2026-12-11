# Next session

Written 2026-12-08 at the end of a long session. The earlier version of this file (2026-12-04, plane vs arms) is in
git history; it is superseded by the triaxial-first plan.

## State
- `paper/triaxial.typ` (moved there Dec 11) was rewritten as a serious paper. Daggers † mark Lean-checked statements and link to the index in
  Appendix A. Fusion and diffusion are now treated like separation (§5.1). Theorem numbers the site cites are in
  `site/src/pages/paper.astro`; recheck them after any edit to the paper.
- Names: Elisia (her approach is called the **Onze-Hong method** everywhere except the author line), Bravodius,
  Lepanem, maya. The archive is untouched, and so is `lean/` (old names there sit only in comments; changing
  them would change the certificate hash).
- Site: the plain and modern looks switch with the `s` key; there are `/deck` and the nine-sign table on
  `/tables`. Deployed with `npx wrangler deploy`. Stop any `astro preview` first: a running preview locks
  `node_modules` and `npm ci` fails with EPERM. Check for a leftover `astro.mjs preview` node process too.

## To do
1. **Poker first (Ms. Kali's suggestion).** Leon wants a guest-friendly multiplayer lobby in the style of pokernow:
   send a link, join with a name and no account, the host manages the game, leave whenever you like.
   - Plan: a Durable Object per table on the existing Worker (Hackenbush already uses DOs, e.g. `HB_RATINGS`),
     a WebSocket per seat, and the server deals and keeps hands hidden. Holdem rules with a 39-card deck.
   - Hand ranks need recomputing. There are no quads (only three suits); flushes are commoner (13 cards a suit
     out of 39). Compute the frequencies by enumeration and order the hands by rarity.
   - Possible triaxial extras: a "zero" hand (+n, |n, −n).
2. **Card games on `/deck` (suggestions, after poker).** Leon's picks are Nought (Scopa-style capture to zero), Brackets (choose the
   bracketing to land on your suit; it matters in about 1 deal in 5), Thirty-one on a ray (blackjack, exactly 31
   on your suit) and Turns (UNO-like: play to match the sign or the rank). Write the rules first, then make them
   playable with `site/src/scripts/triaxial.js` and the sprite sheet `site/public/cards/deck.webp` (`deck.json`).
3. **Paper questions from the server** (answered in chat 2026-12-08):
   - Rojas et al. index signs from 1 (+ = 1, − = 2, | = 3). For us that is a relabelling of ℤ₃, so we keep
     + = 0, which makes fusion plain addition of signs. The translation could go in Related work.
   - maya's presentations (an R-algebra with i² = −1, j² = |1) use |1 inside their own relations. Any associative
     R-algebra has distributive addition, so it describes the planar system. Fusion alone embeds in R[ℤ₃] = R[x]/(x³ − 1). Leon decided: not for the paper.
   - The n-ary combination being discussed with Zelestian is not done yet.
4. **Paper additions from Otoor and Lepanem's "An analysis of triaxial arithmetic"** (shared 2026-12-08; all
   four points agreed by Leon):
   - State the one-sided identities: separation has the right identity 0 only (a ⊖ 0 = {a}, but 0 ⊖ a is the
     opposites of a); diffusion has +1 on the right only.
   - Notation table: add "analogous to" (addition, subtraction, …), identity and inverse columns.
   - Mention their ¬σ_b ("either sign other than σ_b") for two-valued answers, alongside "the two opposites of b".
   - A remark with their direct proof of distributivity over separation: adding σ_a is a bijection of ℤ₃, so it
     maps the two signs other than σ_c onto the two signs other than σ_a + σ_c.
   - Take pointers from their introductory pages: the big up-front tables that set uniaxial and triaxial
     operations side by side, and the symbols glossary. Consider something similar before §2.
   - Once they fix the zero cases and the exponent section, link their document from the site's paper page as a
     gentler introduction. Review notes sent to Leon in chat: zero cases missing from every definition; the
     identity proof lacks existence; distributivity case labels should compare m_b with m_c; exp(a ⊗ ln b) is
     reversed and the series is ill-defined (Theorem 7.1).
5. **Explore the Prüfer 3-group more.** `prufer3.png` (source `prufer3.typ`, at the top of the repo) draws
   ℤ(3^∞) = ⟨g_n : g_(n+1)³ = g_n, g₁³ = e⟩ on the tripod, after Wikipedia's picture of the Prüfer 2-group:
   - e = +1, g₁ = −1, g₁² = |1, g₂ = η, g₂² = μ;
   - g_n^k is k/3ⁿ of a turn;
   - seven levels drawn, five labelled.

   Ideas:
   - put it in paper §8 and on /tables;
   - state the 3-adic picture properly (endomorphisms = ℤ₃-adic integers, Pontryagin dual = the 3-adic integers);
   - ask what combination on 3ⁿ rays does as n → ∞;
   - an interactive version on the site that zooms into a level;
   - Prüfer rank 1. Each level ℤ/3ⁿ = ⟨g_n⟩ has its cubes (the previous level) as Frattini subgroup, so
     level/cubes ≅ ℤ₃: every level collapses back to the three original sign classes. The dual ℤ₃ (3-adic
     integers, a pro-3 group) also has Prüfer rank 1. A clean way to say why the construction keeps producing
     "three signs" at every scale. Discussed with Leon 2026-12-08.
   - Pontryagin duality (nLab, "Prüfer group"): ℤ[3⁻¹]/ℤ ↪ ℚ/ℤ ↪ ℝ/ℤ dualises to ℤ₃ ← ℤ̂ ← ℤ. So the dual of the
     tower is the 3-adic integers, which is why exponent pairs become (3-adic, real) at the top of the tower. The
     trade-off: the whole circle allows only integer exponents (z ↦ zⁿ), and the tower allows 3-adic ones
     (1/2 yes, 1/3 no). A good framing for an expanded §8.
6. **The symmetries of the tower are a Galois group** (found 2026-12-08, after reading the statements Alpöge
   released for his abc claim; nothing here depends on that claim). Proved in `lean/Hedgehog.lean`, standard
   axioms only, compiled against Mathlib in WSL:
   - Combination on any hedgehog only asks whether two signs are *equal*, never how far apart their rays are. So
     multiplying every sign by a unit u of ℤ/N preserves both combination and fusion (`act_isAut`), and the
     paper's proof of Proposition "the mirror is the only symmetry" generalises to show there is nothing else
     (`isAut_iff`): Aut(N rays) ≅ (ℤ/N)ˣ ≅ Gal(ℚ(ζ_N)/ℚ) (`autEquivUnits`, `autEquivGal`).
   - Three rays: {identity, mirror} = {1, −1}, the mirror being complex conjugation (`card_three`). Level n of
     the tower: 2·3ⁿ⁻¹ symmetries (`card_tower`), a cyclic group generated by u = 2 (checked for 27 and 81 rays).
   - Whole tower: Aut = ℤ₃ˣ ≅ {1, mirror} × (1 + 3ℤ₃). The second factor (u ≡ 1 mod 3) is the symmetries that
     are *invisible on the original three rays*. As Galois groups it is Gal(ℚ(μ_{3^∞})/ℚ(ω)), the symmetries over
     the Eisenstein field of the planar picture, and it is a copy of the 3-adic integers ℤ₃, the same ℤ₃ as the
     Pontryagin dual in item 5. Concretely u = 1 + 3k is x ↦ x ⊗ sg(x)^{3k}: fuse each number with the cube
     of its own sign. On nine rays u = 4 fixes +, −, | and cycles η → −η → |η.
     (Infinite level not formalised; it is the inverse limit of the finite levels.)
   - Why the tripod and the plane look alike and then diverge: the plane's continuous symmetries are only
     {identity, conjugation} at every level, while the hedgehog keeps the whole Galois group. They agree at
     N = 3 (both have exactly the mirror) and differ from nine rays on. This is the algebraic face of the paper's
     remark that η cancels +1 "although their rays are only 40° apart": combination cannot see angles.
   - Negative results worth a line in the paper: (a) "triaxial abc" is classical abc, since signs are roots of
     unity (Weil height 0, no contribution to the radical). (b) The vanishing-sums theorem for roots of unity
     (Lam–Leung: 3ⁿ-th roots can only cancel in multiples of 3, as rotated triangles) does not carry over to
     combination, which cancels pairs (+1 ⊕ −1 = 0); it describes only the planar picture and the 3-ray flat sum.
   - **Drafted in the paper as §8.4 "Symmetries of the tower"** (Theorem 8.1, Corollary 8.2 "η is a
     convention"), with a forward reference from the mirror section, the Washington reference, and a
     "Companion file" paragraph in Appendix A. `Hedgehog.lean` is not in the dagger certificate (that covers only
     `Triaxial.lean`), so §8.4 cites its names in plain text. Leon to review the draft.
   - Also proved: `epow_cm_iff` (the power maps respecting combination are exactly (u, 1) with u a unit, so
     cubing respects fusion but not combination), `eta_conjugate` (u = 4 on nine rays), `orbits_nine` (classes
     {+}, {−, |}, six new signs).
   - Still open: the orbit statement at every level in Lean (stated in the paper with a reference), and the
     infinite tower ℤ₃ˣ in Lean.
7. **Checked against the wider literature (2026-12-08).** The paper said the other-ray roots for N = 4, 5, 9 were
   not in the OEIS. Wrong for two of them: 0.724492 is A356032 and 0.754878 is A075778, which is 1/ρ, since
   x⁵ + x − 1 = (x² − x + 1)(x³ + x² − 1). Fixed in §9 "Any number of rays", with two new remarks: degrees
   (Selmer: degree N, or N − 2 when N ≡ 5 mod 6) and Pisot numbers (only N = 2, 3, by Siegel). Only the N = 9
   root 0.8243005632 is genuinely new. Other things looked at and found not useful yet: the claimed formal
   CFSG (our groups are abelian), ETH, the Jacobian counterexample, Alpöge's Fueter–Pólya file (statements
   only, `sorry`), and the OpenAI atlas in `../math/openai-math-atlas` (nothing on sign arithmetic). Idea,
   unproved: Hilbert's tenth problem over ℚ (OpenAI, family 004) might make solvability of triaxial equations
   with rational magnitudes undecidable, if ℚ can be interpreted existentially in (T_ℚ, ⊕, ⊗).
8. **Sporadic groups: where they touch the system (2026-12-08).** Scripts in `notes/sporadic/`.
   - E8 from triaxial signs (verified): in ℤ[ω], the units ≡ 1 mod √−3 are exactly 1, ω, ω² = +1, −1, |1. The
     lattice {x ∈ ℤ[ω]⁴ : x mod √−3 ∈ tetracode} has 240 minimal vectors with E8's inner products (1, 56, 126,
     56, 1): 24 are √−3 times a unit, and 216 = 8 tetracode words × 3³ choices of triaxial sign. Fusion with −1
     in every coordinate (multiplying by ω) is a symmetry of E8 with no fixed vector.
   - Ternary Golay code (verified [12,6,6], self-dual): 729 words of 12 signs, closed under fusing words place
     by place and under the mirror. Its symmetries are 2.M12 (permute places, mirror some places). The same
     recipe with the Golay code gives the complex Leech lattice, with symmetry 6.Suz (Conway–Sloane ch. 7;
     cited, not checked), and the Monster has a maximal subgroup 3^(1+12).2Suz.2.
   - Moonshine via 3: j^(1/3) = Θ_E8 / η⁸ = q^(−1/3)(1 + 248q + 4124q² + …), and 248 = dim of the E8 Lie algebra.
   - Key point: all of this runs through the *signs* (ℤ₃ = F₃) and the *planar* ring ℤ[ω], never through
     combination. Codes and lattices need an associative addition, and Mirabelle's theorem rules that out on
     the tripod. Possible: a planar.typ section "E8 from triaxial signs", and a Lean check of the 240 count.
9. **`planar.typ` is now its own paper (2026-12-08)**, "Triaxial numbers in the plane", A4 at 11pt, with an abstract, numbered theorems and a bibliography (`triaxial.bib`). Contents:
   - ℤ[ω] in triaxial language. The signs are the units that are 1 mod √−3. Primes are ramified, split or inert. The table of split primes is computed when the document compiles.
   - The cubic residue "colour" of a remainder (`plecSign`), with cubic reciprocity.
   - The hexagonal lattice, with r(n) = 6Σχ(d). The document refuses to compile if the count by brute force disagrees with the formula.
   - Symmetries: the plane keeps only {id, mirror}, while the hedgehog keeps all of (ℤ/N)ˣ.
   - **New: E6 from the nine signs.** The ideal (1−ζ₉)² of ℤ[ζ₉], with the form Tr/9, is the root lattice E6 (checked by `notes/sporadic/zeta9.py`: determinant 3 and 72 roots). (1−ζ₉) gives E6*, and ℤ[ζ₉] gives 3·A2.
   - E8 from the tetracode, with a full proof.
   - The ternary Golay code as 729 hands of signs. Its weights and self-duality are computed and asserted at compile time.
   - Leech, Suz and the Monster (cited, not verified).
   - j^{1/3} computed at compile time: 1 + 248q + 4124q² + 34752q³ + 213126q⁴.
   - The old Euler, 2^|1 and nonagon sketch, kept at the end, with all its `#lean` citations.
   - Five open questions: Lean for E8, Leech from signs, combination on codes, higher levels (ℤ[ζ₂₇]), and colours with reciprocity.
   - The site still calls /planar "not maintained", which should be revisited once Leon has read the paper.
10. **Primes on the tower (§8.5 of triaxial.typ, 2026-12-08)**:
   - **Figures:** primes < 3000 on the 27-ray hedgehog (only the newest rays carry primes, and 3 sits at the centre), and the "Frobenius tree" of symmetries mod 3, 9, 27 with the smallest prime naming each one.
   - **Prime races** (`figures/primes/race.png`, from `tools/prime_figures.py`, to 10⁸): Chebyshev's bias says the primes prefer to name symmetries that mirror the tripod.
   - **Prop. Ramification:** a^p is a symmetry iff p ∤ N; 3 is the ramified prime.
   - **Doubling = Frob₂:** it generates every level, since 2 is a primitive root mod 3ⁿ.
   - **Ideas:**
     - Lean `orderOf 2 = 2·3^(n−1)` in (ZMod 3ⁿ)ˣ.
     - Up to 10⁸, class 1 mod 27 (split completely) is the lowest count of all 18. Is this a second-order bias (prime squares)?
     - Is there a hedgehog statement *proved* via Chebotarev? **First answer (§9, Prop. "The roots on N rays have every symmetry"):**
       - Factoring mod primes (Dedekind) proves that the magnitudes of x^N = x ⊕ +1 have Galois group S_n for 4 ≤ N ≤ 12. So for 5 ≤ N ≤ 12 no root has a radical formula, except 1/ρ. Signs are abelian; magnitudes are fully symmetric.
       - Chebotarev: x^N = x + 1 has a root mod p for a share → 1 − 1/e of primes (checked).
       - For even N, the other-ray root is minus a conjugate of the + root.
       - Script: `notes/primes/galois_sn.py`.
       - Open: prove S_n for x^N + x − 1 for all N (Osada covers x^N − x − 1).
11. **Investigate Anthropic's short paper on the invariant subspace problem** (Leon, 2026-12-08). Not read yet, and its claim is not verified here. Read it and see whether anything carries over. First guess: little does directly, because the problem needs infinite-dimensional linear operators. Combination has no linear structure, and the planar side is finite-dimensional. The closer analogue is invariant subspaces of the tower's symmetries: Beurling's theorem in analysis, and modules over the Iwasawa algebra ℤ₃[[T]] in arithmetic.
12. **OEIS sweep (2026-12-08)**, with all results in the papers. Script: `notes/oeis/bracketings.py`, which reproduces the Appendix B table and extends it to n = 11.
   - **Not in OEIS**, so candidates for submission after publishing:
     - the three bracketing sequences, also checked after dividing by 3;
     - the other-ray roots of k^N = 1 − k for N = 6–10;
     - e^(−2π/(3√3)) = 0.29843605919;
     - smallest prime ≡ 1 mod 3ⁿ: 7, 19, 109, 163, 487, 1459, 17497, 39367, 39367, 472393 (this may exist under another indexing).
   - **Found:**
     - Flat sum of n unit numbers = 0 is A224711, a run-off ballot count: a sign is a voter who votes for the other two. It agrees for n ≤ 14. We could add a comment to A224711.
     - The + roots for N = 6–10 are A230159–A230163.
     - j^{1/3} is A007245 = T_3C. The centraliser of a 3C element is 3 × Th, and Th < E8(F₃). This is in planar.typ, with an open question asking for a direct link to the tetracode E8.
     - A002467 (permutations with a fixed point) and A004016 (the A2 theta series) are now cited.
13. **E8 gradings and k-nacci (2026-12-08):**
   - **planar.typ §7.3.** σ(a + bω) = b mod 3 extends the signs additively. The fused sign grades E8 as sl9 + 84 + 84. The tetracode word-sum grades it as (E6 + A2) + 81 + 81. Script: `notes/sporadic/e8_gradings.py`.
   - **triaxial.typ §9.5.** The k-nacci equation x^k = [x^(k−1), …, +1] has an other-ray root on ray s exactly when ord(s) | k, given by m^k(2 + m + … + m^(M−1)) = 1. Corollary: the N-nacci and x^N = x ⊕ +1 share their other-ray roots (tribonacci and plastic share κ). Script: `notes/nacci/nacci_roots.py`.
   - **Done (same day):** the 9 weights of sl9 are the tetracode words, u_w = θ⁻¹(ω^w1, …, ω^w4), planar Prop. 7.4 (`notes/sporadic/sl9_weights.py`). Figures added: residues mod θ, the tetracode as hands, the gradings on the tripod, and k-nacci magnitudes.
   - **Ideas:**
     - Done: the word grading is the residue of coordinate 2; the A2 = differences of signs in place 2; g1 = (3 signs) ⊗ 27 (planar Prop. 7.5).
     - Leppy's 'largest minus the rest' rule reviewed: triaxial remark in §3 (flat sum is the midpoint of Leppy's rule and the small-pair-first bracketing; undefined for half of random triples). Script notes/leppy/top_against_rest.py.
     - **Thompson (planar §8.4, Prop. 8.1).**
       - Over F3 the gradings collapse, because ω ≡ 1 mod θ.
       - The triaxial rotation (ω in every coordinate) does survive. Lifted to the Z-form of the Lie algebra and taken mod 3, its Jordan type is 3^80 2^4.
       - Th's 248-dimensional F3 module (ATLAS) has an order-3 element of the same type.
       - Scripts: `notes/thompson/rotation_lift.py`, `notes/thompson/jordan3.py`. The ATLAS matrices are not in the repo; download ThG1-f3r248B0.m1/.m2.
       - **Open:** is it conjugate in E8(3)? Lawther's tables of unipotent Jordan types might settle this. Which Th class is it?
     - The 84 = Λ³(9).
     - Lean versions of Prop. 9.6.
     - The k = 6, 9, 12 constants are not in the OEIS.
14. **Vectors and the fold (2026-12-10).**
    - triaxial §5 "Numbers as vectors", Prop. vectors: ι(σ, m) = m e_σ in R³ with an orthonormal basis.
      - The metric is the ℓ¹ distance.
      - The flat sum is F(Σ ι x_i), where F(t) = (top coordinate's axis, t1 − t2).
      - Fusion is a cyclic permutation times a scalar.
      - F is invariant under adding the diagonal (1, 1, 1).
    - With two signs, F is linear, so addition is associative. With three, R³/diag is the plane and F is the fold onto the tripod.
    - Figures:
      - the fold, in both papers;
      - Leppy vs the flat sum vs the Case 2 bracketing, on one ray;
      - the square and hexagonal lattices (planar Prop. 5.1: lattices closed under ω are hexagonal).
    - **Idea:** is the fold the nearest-point projection for some metric? It is not the Euclidean one. Its level sets are chevrons parallel to the sector walls.
15. Separation and the constant theorem (Dec 10): new §4.1 "Working with separation" (Prop. rules, three worked equations incl. Choco's x³ ⊕ +1 = 0); new §9.5 "Changing the constant" (Thm: solutions of x^k = x ⊕ c are r_k·c and κ_k·u for k-th roots u ≠ c; checked by notes/eta/cube_equations.py). Proofs converted to numbered steps.
    - **Open:** extend the theorem to non-unit constants (scaling by |c|^(1/(k-1))?) and to flat sums x^k = [x^(k-1), …, c].
    - Elisia's cone (bib elisia) cited in the nine-signs remark; a fuller comparison could go in planar related work.
16. Roots and equations pass (Dec 10): §6.2 Roots with root table (only the prime 3 obstructs; n = 3^v w); Prop. roots in the tower (3^v roots); §9.5 rebuilt on the one-step lemma: three kinds of step (outward, through 0, inward), Lemma on the magnitude equations (threshold a* = 2/(3√3) for cubes), Cor. for unit constants; figures fig-constant (with key), fig-constant-two (magnitude 2: η solves x³ = x ⊕ −2), fig-inward; new §12 "Equations over T: what is known" with open problems. All prose proofs now numbered steps.
    - **Idea (Leon):** give the primes a more central role. Thread: power maps by primes ≠ 3 are symmetries, 3 is the only obstruction to roots, sign conditions of every solved equation are linear congruences. Possible restructure: a short chapter "Primes" joining §6.2, §8.5 and §12.
    - Lib: arrow-seg, nine-steps, key-* helpers in triaxial-lib.typ.
17. Flat sums and the tower picture (Dec 11): flat separation theorem (§4.2, ray-pool in general, notes/flat/flat_separation.py); zeros of flat polynomials ≤ 2n − 1 per ray (Descartes); exactly ≤ 4 in degree 2 (Prop. zeros in degree two); 2n attained for n ≤ 7 and never exceeded (60-digit checks); the per-ray 'zeros ≤ changes of ray' lemma is FALSE (6 zeros vs 5 changes, degree 7) — a proof of 2n must count rays together. Earlier counts used a counter with an absolute tie tolerance (fixed Dec 11) — **open: is 2n the maximum?**; nine-ray root table in §6.2; Figure 9 (tools/tower_729.py): 729 signs, chords for x^2, x^3, x^7, x^-2, x^-1. The x^-2 lines are tangent to a deltoid circumscribing the circle of signs (touching at +1, −1, |1), each cut in a segment of length 4: Kakeya's needle. Idea: Kakeya sets over Z/3^n — does the tower say anything?
19. Layout, κ and the first supplement (Dec 11, late):
   - **Repo layout.** The papers live in `paper/` (sources, bib, `lib/` style, `figures/`, `cert/` with the Lean
     certificate and map); only the latest `triaxial.pdf` sits at the top. `python tools/build.py docs` builds all.
     In the VS Code preview, open `paper/triaxial.typ`.
   - **Split started.** `paper/lib/triaxial-paper.typ` holds the page style and environments
     (`#show: paper.with(title: ...)`). `paper/constants.typ`, *Constants of the tripod*, took the arithmetic of the
     N-ray roots, the closed forms (Otoor's expressions) and the table of constants. Next: S1 tower (most cross-refs);
     decide whether k-nacci (§9.6) is core. Plan: `notes/split-plan.md`.
   - **Nested radicals (new, in constants.typ).** sqrt(+1 (+) x) reaches phi from every start (proof); with -1: fixed
     point |1/phi and a 2-cycle -a <-> |b, a^3 + 2a - 1 = 0 (proof); kappa = cbrt(1 - cbrt(1 - ...)) via cube roots
     on the ray of - (proof). Open: prove that random starts reach only these (seen in notes/constants/nested_radicals.py),
     and describe the k = 2 mod 3 cycles in general.
   - **κ for Otoor.** Her CAS expression is sqrt(rho^2 - 1/3) = |rho - z|/sqrt 3 ≈ 1.1923, not kappa and not
     |z| = 1/sqrt(rho); the cross term has the wrong sign. Wolfram Alpha: use "real root of x^3 + x - 1".
   - **Pending ideas from Michael Penn's video** ("what if there was a third sign?", 2026-12-10): cite it; his
     cancellation argument forcing fusion as motivation; his +4, −3, |2 example (three bracketings, flat sum +1) in
     the flat-sum section; remark that 1 + g + ... + g^(N-1) is Φ_N only for prime N (his four-sign zero divisors).
   - **Bivec's star S(G, R≥0) write-up**: worth a remark on general sign groups (S_3, circle) and functoriality,
     credited to Bivec. Errors reported to Leon: fusion recursion needs (x ⊗ y) ⊕ ρ_k(x); A3/A4 quantifiers.
18. Later: npm/Python package, a Discord bot, an OEIS submission (after publishing; check each constant first), the printable card sheet
   and then Printify (in memory).
