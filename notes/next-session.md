# Next session

Written 2026-12-08 at the end of a long session. The earlier version of this file (2026-12-04, plane vs arms) is in
git history; it is superseded by the triaxial-first plan.

## State
- `triaxial.typ` was rewritten as a serious paper. Daggers † mark Lean-checked statements and link to the index in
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
6. Later: npm/Python package, a Discord bot, an OEIS submission (after publishing), the printable card sheet
   and then Printify (in memory).
