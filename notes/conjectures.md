# Conjectures near T — checklist (Dec 11, 2026)

Status legend: **proved** (refereed or formally verified), **claimed** (preprint, unreviewed), **open**, **disproved**.
"OAI nnn" = result family nnn of the OpenAI `openai/math` release (6 Oct 2026, 722 manuscripts, machine-produced,
mostly unreviewed); local atlas in `../math/openai-math-atlas` (open `index.html#fnnn`).

## External conjectures that touch the paper

| conjecture | where it touches T | status |
|---|---|---|
| Kakeya over Z/NZ and Z_p (Hickman–Wright) | the signs of the tower are Z/3^n; Fig. 9 deltoid | **proved**: Arsovski (J. AMS 2024, p-adic), Dhar–Dvir (square-free N), Dhar (general N, Adv. Combin. 2024) |
| Kakeya in R^3 (set) | Fig. 9, Kakeya's needle | **claimed** Wang–Zahl (Feb 2025), widely studied |
| Kakeya maximal in R^3; Hausdorff Kakeya in R^4 | same | **claimed** OAI 074, no Lean |
| Artin's primitive root conjecture (infinitude) | §8.5: the symmetry named by 2; 2 is a primitive root mod every 3^n (proved) | **claimed** OAI 029 for every base ≠ −1, non-square, no Lean; classically open (GRH: Hooley) |
| Weber's class number problem for p = 3 | the tower of signs = 3-part of the cyclotomic tower Q(ζ_{3^n}); class number of the real layers = 1? | **open**; no prime factor < 10^4 (Morisawa 2009, Fukuda–Komatsu) |
| Lehmer's conjecture | plastic number ρ = smallest Pisot number (Siegel, proved) | **open**; Bernoulli convolutions at Pisot/Salem parameters: OAI 153 (claimed) |
| abc | loosely: radicals, n = 3^v w | **unverified** claims: Mochizuki (disputed), Alpöge (announced 7 Dec 2026, proof not released) |
| Kushnirenko's fewnomial conjecture | the 2n question for flat polynomials | **disproved** (Haas 2002): natural Descartes-type bounds can fail |
| Patterson's first moment for cubic Gauss sums | Eisenstein primes; cubic residue symbols take values in the three cube roots of unity, i.e. in the three signs | **claimed + Lean-formalised** OAI 023 |
| Circulant Hadamard / Barker sequences | ±1 sequences; a three-sign analogue (sequences of signs in Z_3 with small aperiodic correlations) is natural | **claimed + Lean** OAI 179 |

## Conjectures about T itself (candidates for a paper section)

1. **Zeros of flat polynomials** (now Conjecture 13.1). On N rays at most (N − 1)n nonzero zeros, attained.
   N = 2: real polynomials (true). n = 1: exactly N − 1 (true). Tripod: proved n ≤ 2; attained n ≤ 7.
   N = 4 (n ≤ 3), 5 (n = 2, 3), 6 (n = 2): attained, never exceeded. Ray-by-ray proof fails (remark in §12.4).
2. **Primes control solvability.** PROVED for flat equations (Prop. sign conditions are congruences, §12.2):
   the ray of s carries the same magnitude equation as s' when their congruence patterns agree. Open: which
   patterns admit solutions (Question 13.1).
3. **Separation in two unknowns.** [b_1, …, b_n, x, y] = a has a solution set that is a finite union of
   points, segments and 2-cells, described by ray totals (extending Thm. flat-se).
4. **Number of solutions of x^k = x ⊕ c.** PROVED (Cor. number of solutions, §9.5): exact count, at most
   gcd(k, N) + 2 gcd(k − 1, N); sharp (18 rays, k = 3: 7).
5. (to formulate) **Associativity defect.** The proportion of triples on N rays for which brackets matter tends
   to a limit as N → ∞ (computable from the middle-weight criterion).

## Natural constants of T (catalogue to build)

golden φ and 1/φ (k = 2); plastic ρ and κ (k = 3, κ^3 = 1 − κ); k-nacci constants; the inward threshold
a_* = 2/(3√3) for cubes (and m_* = k^(−1/(k−1)), a_* = m_*(1 − 1/k) in general); zeros of the flat exponential
E(|r): r = 2π(2m+1)/(3√3); κ_k (positive root of r^k = 1 − r). Note: the first zero of E(|r) is r = 2π/(3√3) = π·a_*,
so the inward threshold for cubes and the flat exponential share the number 2/(3√3) — coincidence or not?

## Tangents to try

- **Nested radicals.** φ = √(1 + √(1 + ⋯)) and ρ = ∛(1 + ∛(1 + ⋯)) are fixed points of x ↦ (1 + x)^{1/k}. On T,
  iterate x ↦ (c ⊕ x)^{1/k} (roots unique when 3 ∤ k): which root of x^k = x ⊕ c does it reach, from which start?
  Ramanujan-style identities with ⊕?
- **Otoor's κ derivation** is now the remark "deriving κ" in §9.3, with the simplification |z| = 1/√ρ of the
  complex roots of x³ = x + 1 (A = ∛(9 + √69), B = ∛(9 − √69), A³ + B³ = 18, AB = ∛12).
