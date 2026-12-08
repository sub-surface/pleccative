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
4. Later: npm/Python package, a Discord bot, an OEIS submission (after publishing), the printable card sheet
   and then Printify (in memory).
