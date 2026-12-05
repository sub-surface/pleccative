**📌 Pleccative Canon (start here)**
Rays: **+** (red) · **|** (green) · **−** (blue). One sign per number. Full reference: CANON.md · book: *On Pleccative Numbers* · site: pleccative.subsurfaces.net

**Adding is a tug of war (◎):** same ray adds, different rays: the bigger wins by the difference.
`+5 ◎ |7 = |2` · `|5 ◎ −2 = |3` · `+3 ◎ |3 = 0`
**Flat sum** `[x, y, z]` (= unbracketed x + y + z): total each ray, biggest minus middle. `[+10, −2, |5] = +5`

**Multiplying is turning:** + no turn, | a third, − two thirds. Sizes multiply, turns add.
`−1 × −1 = |1` · `|1 × |1 = −1` · `|1 × −1 = +1`. This table is forced (Lean: `sign_table_forced`).

**The price:** +1 has *two* opposites (|1 and −1), so brackets matter:
`(+1 ◎ −1) ◎ |1 = |1` but `+1 ◎ (−1 ◎ |1) = +1`. With only two rays involved, brackets never matter.
Subtraction gives one or two answers: `+2 − +9 = −7 or |7`.

**The one theorem:** three closed rays + signs that are turns + an honest minus with (−1)² = +1 **cannot coexist**. Every system gives one up. Say which.

**Two systems**
```
the Arms (◎)       tripod ✓  brackets ✗  two opposites   9/10 field laws    what you see
the Plane ℤ[ω]     tripod ✗ (a plane)    +1 + |1 + |²1 = 0   all laws    where you compute
bridge             x ◎ y = snap(x + y): add in the Plane, subtract the middle total
```
In the Plane the blue direction is written |² (the honest −1 = |1 + |²1 is half a turn, between them). On the Arms it's always −.

**Dimension:** the Arms are 1-D (a ray and a size; every pair of rays is a straight line). They need 2-D to draw.

**Primes:** Arms primes are the ordinary primes. In the Plane, 7 = (3+|1)(3+|²1) splits; up to 10⁸, Plane primes lean to the red arm.

**Posting a new system or claim?** Use the template in CANON.md §12, or a Claim/Proposal issue on GitHub.
