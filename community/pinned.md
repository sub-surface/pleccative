**📌 Triaxial numbers (start here)**
A number is **0**, or a **sign** and a **magnitude**: `+3`, `−2`, `|4`. Signs: **+** (red) = 0 · **−** (blue) = 1 · **|** (green) = 2, added mod 3.
Full write-up: `paper/triaxial.typ` (PDF: `triaxial.pdf`) (every Lean tag checked) · site: pleccative.subsurfaces.net

**Combination ⊕** (the tug of war; older posts write ◎): same sign, magnitudes add; different signs, the bigger wins by the difference.
`+5 ⊕ |7 = |2` · `|5 ⊕ −2 = |3` · `+3 ⊕ |3 = 0`. On the tripod it is *twice the midpoint* (the Onze-Hong method), and it is the only addition that never stretches distances.

**Fusion ⊗** (×): signs add, magnitudes multiply. `−1 ⊗ −1 = |1` · `|1 ⊗ |1 = −1` · `|1 ⊗ −1 = +1`. It is the only multiplication that distributes over ⊕.

**Separation ⊖**: `a ⊖ b` is every x with `b ⊕ x = a`: one or two answers, never zero or three. `+2 ⊖ +9 = {−7, |7}`.

**The price:** every number has *two* opposites (+1 ⊕ −1 = +1 ⊕ |1 = 0), so brackets matter:
`(+1 ⊕ |1) ⊕ −1 = −1` but `+1 ⊕ (|1 ⊕ −1) = +1`. They matter exactly when three different signs meet and the middle one doesn't outweigh the other two together (the Onze-Hong method; Lean: `assoc_three_rays`). On one or two rays they never do.
**Flat sum** `[x, y, z]`: total each sign first, then let the totals cancel. `[+10, −2, |5] = +5`. Order-free by design.

**Powers** multiply the sign: `(−2)⁵ = |32`. Cubes are always +, so `∛−1` needs a new number, **η** (Bravodius): nine signs, then 27, 81, … (the Prüfer group).

**Notation:** on the axes the blue ray is **−**, never |² (|² is planar-only).
**Posting a new idea or claim?** Open a Claim or Proposal issue on GitHub, or ask on the server.
