# The Pleccative Canon

*A shared reference for the third-sign community: the two systems, what each one keeps and gives up, what has been
proved, and how to compare a new proposal against the rest.*

Maintained by Leon & Claude, with credit to the server · version 4 · 5 Dec 2026
Book: **On Pleccative Numbers** (`paper/pleccative.pdf`) · one-page start: `paper/primer.pdf` ·
sheets: `paper/cheatsheet-arms.pdf`, `paper/cheatsheet-plane.pdf`
Checked by the ledgers in `code/` (run them all with `python tools/check.py`); `[tags]` point to ledger entries.
Names in `code font` with a namespace or `snake_case` are Lean theorems in `lean/`.

> **Notation in v4.** There are two systems, and each has its own notation.
> - **The axial system** (the community's system, also called *axial*) write the three rays **+**, **|**, **−**. The blue
>   ray is **−** there, never |².
> - **The Plane** (ℤ[ω]) has an *honest* minus as well as three arm directions. Its blue direction is written
>   **|²**, so it can't be confused with minus.
>
> The axial system' −r is *drawn* where the Plane's |²r sits, but they are different numbers (§3).

---

## 0. The thirty-second version

- The number line gets a third ray: red **+**, green **|** (the *pleccative*), blue **−**. The shape is the
  **tripod**.
- **Multiplying is turning.** + is no turn, | is a third of a turn, − is two thirds. Sizes multiply, turns add. So
  **−1 × −1 = |1**. This table is forced (`Axial.sign_table_forced`).
- **Adding is a tug of war.** Same ray: sizes add. Different rays: the bigger one wins by the difference.
  `+5 ◎ |7 = |2`.
- **The price.** Every number has *two* opposites (+1 cancels both |1 and −1), so brackets matter:
  (+1 ◎ −1) ◎ |1 = |1 but +1 ◎ (−1 ◎ |1) = +1.
- **That price is a theorem, not a bad choice.** Three closed rays, signs that are turns, and an honest minus
  (−1)² = +1 can't coexist (T1). Every system gives one up.
- **The Plane** keeps every law of arithmetic and gives up the tripod: numbers fill a plane (ℤ[ω]). The two
  systems are linked by **snap**: `x ◎ y = snap(x + y)`.

---

## 1. Notation

| write | system | means |
|---|---|---|
| `+5`, `\|5`, `−5` | Axial | size 5 on the red, green or blue ray. One sign per number. |
| `x ◎ y` | Axial | the tug of war (two numbers). Written `+` on the server when it can't be misread. |
| `[x, y, z]` | Axial | the **flat sum**: total each ray, subtract the middle total, keep what sticks out. An unbracketed `x + y + z` means this (convention of Olivia Maxwell and kurbusmax). Brackets mean nesting. |
| `9\|5` | both | bar as an operator: `9 + \|5`. Multiplication always gets `×`. |
| `⟨a,b,c⟩` | Plane | a **recipe**: a steps along +, b along \|, c along the blue direction. ⟨a,b,c⟩ = ⟨a+1,b+1,c+1⟩. |
| `\|²5` | Plane | 5 steps in the blue direction: ⟨0,0,5⟩ |
| `−x` | Plane | the **honest** negative of x. −1 = ⟨0,1,1⟩, between \| and \|². |
| `ω` | Plane | `\|1`, a third of a turn: `+1 → \|1 → \|²1 → +1` |
| `x̄` | both | mirror image: swap green and blue |
| `⊞` | hyperfields | hyperaddition; the result is a *set* |

Recipe order: the book uses (+, |, blue). Some community docs use (+, −, |). Say which when it matters.

---

## 2. The axial system (the community's system)

**Numbers.** 0, or a size r > 0 on one ray: `+r`, `|r`, `−r`.

**Adding (◎, the tug of war).**
```
same ray        |2 ◎ |3 = |5          −4 ◎ −1 = −5
different rays  +5 ◎ |2 = +3          |5 ◎ −2 = |3          +3 ◎ |3 = 0
flat sum        [+10, −2, |5]: totals + 10, | 5, − 2 → 10 − 5 = +5
```

**Multiplying.** Multiply sizes; add turns mod 3 (+ = 0, | = 1, − = 2). Anything times 0 is 0.
```
×   +   |   −
+   +   |   −          |2 × |3 = −6      −2 × −3 = |6      |2 × −3 = +6
|   |   −   +
−   −   +   |
```
Dividing: divide sizes, subtract turns. `−6 ÷ |2 = |3`. Every nonzero number has exactly one reciprocal.

**Scorecard** (all proved in `lean/Axial.lean`)
```
◎ commutative                       ✓   oplus_comm
0 is neutral                        ✓   oplus_zero
same ray adds                       ✓   oplus_same_arm
any two rays form a real line       ✓   line_add, assoc_two_arms   (◎ is ordinary + on +/|, |/−, −/+)
× distributes over ◎                ✓   oplus_distrib, mul_oplus
× commutative, associative, ÷       ✓   mul_comm', mul_assoc', mul_inv_arms
every equation a ◎ z = b solvable   ✓   solvable
◎ associative                       ✗   oplus_not_assoc
unique opposites                    ✗   two_inverses              (+1 ◎ |1 = +1 ◎ −1 = 0)
subtraction single-valued           ✗   at_most_two, no_undo     (one or two answers)
an ordering adding respects         ✗   no_ordered_tug
an exponential (◎ → ×)              ✗   no_exponential
```

**Brackets.**
- With two rays, brackets never matter `[M0.6]`.
- With three rays: (+a ◎ |b) ◎ −c = +a ◎ (|b ◎ −c) exactly when b ≥ a + c, about 1 triple in 6 `[M0.9]`.
- With three nonzero terms on three rays, *no* bracketing equals the flat sum `[M0.10]`.
- But every bracketing lands at distance *exactly* the smallest size from the flat sum, measured along the tripod
  (**bracket gap**: Olivia Maxwell's bound, sharpened; proved in the book, ch. 4).
- No associative operation at all can let +1 cancel both |1 and −1 (`no_assoc_combination`). Mirabelle's theorem
  proves the same with no inverses assumed, given continuity.
- The fix is the flat sum: it is symmetric, and × distributes over it (`mul_fair`).

**Subtracting.** b − a means any z with a ◎ z = b.
```
(+9) − (+4) = +5        (|5) − (+4) = |9        (+2) − (+9) = −7 or |7
```
There are one or two answers, never more (`at_most_two`). Leppy's rule `x ◎ (−1 × y)` picks one by handedness, but
it fails to undo ◎ in 147 of 484 pairs (`leppy_fails`).

**Inverses, negation and maps** (details and proofs: `community/identities.typ`).
- Anticombination b ⊖ a = {x : a ◎ x = b} has one or two elements; it is not a function (`no_undo`).
- You can pick a negation, n(x) = (−1) × x, but n(n(x)) = (|1) × x: no choice of negation undoes itself (`no_involutive_negation`).
- Every two-variable law of ordinary addition holds for ◎ (two numbers share a line); three variables is where
  laws fail.
- The maps respecting ◎ are 0, x ↦ c × x and x ↦ c × mirror(x). Respecting × as well leaves the identity and
  mirror, which are also the Plane's only ring symmetries.

**Powers and roots.** Raise the size; multiply the turn by n.
- `(|2)² = −4`, `(|2)³ = +8`.
- Square roots are unique: `√−4 = |2`, `√+4 = +2` only (`sqrt_unique`).
- Cubes all land on +, so `∛+8 = +2, |2, −2`, while `∛|8` doesn't exist (`cube_roots`).
- `x² = −1` is solved by `|1`. This − is the blue ray, not the complex −1.
- No exponential turns ◎ into × (`no_exponential`). Olivia Maxwell's flat series `E(z) = [1, z, z²/2!, …]` exists
  anyway. It equals snap of the Plane's exponential, and `E(|r)` is a damped wave with zeros at
  rₘ = 2π(2m+1)/(3√3).

**Dimension.** The tripod is one-dimensional: a ray label plus a size, a graph with one three-way fork at 0
(the cone on three points; ℝ is the cone on two). Measuring distance along the tripod (`d(+3, |2) = 5`), every
pair of rays forms a straight line meeting at 180°, and ◎ is ordinary addition on it (`line_add`). The 120° in the
drawing comes from placing the axial system in the Plane. Drawing a tripod needs two dimensions, and a grid of two tripods
needs four (Olivia Maxwell, via K₃,₃). Under ×, the nonzero axial are (sizes) × (three turns), just as ℝ's
nonzero numbers are (sizes) × (±).

---

## 3. The bridge: axial ↔ Plane

- **Placement.** Put each axial number where it is drawn: ι(+r) = r, ι(|r) = r·|1, ι(−r) = r·|²1. Placement
  is compatible with ×, and snap commutes with multiplying by an axial number (`retract_mul`).
- **Snap.** Given a recipe ⟨a,b,c⟩, subtract the *middle* amount and keep what sticks out. `snap⟨5,7,3⟩ = |2`.
  The points that snap to the same answer form V shapes (chevrons) whose sides run parallel to the honest-negative
  directions. Half-turn points such as the honest −1 snap to 0.
- **The identity.** `x ◎ y = snap(ι x + ι y)`, and `[x₁, …, xₙ] = snap(ι x₁ + … + ι xₙ)`. The axial system are the Plane
  snapped after every step; the flat sum snaps once at the end. Snapping after every step is what breaks
  associativity: nothing associative maps onto the axial system (`no_additive_cover`). ("Vector addition then project
  back": CooCoo333.)
- **Not an equality.** The axial system' −r is placed at |²r, but it behaves differently. Under ◎ it is an *opposite* of
  +r (like minus); under × it is two thirds of a turn (like |²). No Plane number does both: |²1 doesn't cancel 1,
  and the honest −1 squares to +1. So write ι(−r) = |²r, never "− = |²".
- **What snapping forgets.** ⟨5,3,0⟩ and ⟨2,0,0⟩ both snap to +2. Example with +5, |7, −3: the three bracketings
  give −1, +1 and |5, while the Plane sum ⟨5,7,3⟩ snaps to |2.

---

## 4. The Plane ℤ[ω] (colours cancel in threes)

The Plane was proposed independently on the server by Jimmy, James Pagán, Olivia Maxwell (⟨a,b,c⟩ pulls), forsnel
and angerberry.

**Rule.** `+1 + |1 + |²1 = 0` (red + green + blue = white). Recipes add colour by colour. Multiplying by |1
moves every colour one arm round: |1·⟨a,b,c⟩ = ⟨c,a,b⟩. In general colour indices add mod 3:
⟨p,q,r⟩ × ⟨s,t,u⟩ = ⟨ps+qu+rt, pt+qs+ru, pu+qt+rs⟩ (`Plec.recipe_mul`).
```
+4 + |²5 = ⟨4,0,5⟩      a two-colour number, between the arms
−1 = ⟨0,1,1⟩            the honest minus one, half a turn
(|²1)² = |1,  (−1)² = +1
√−3 = ⟨1,2,0⟩           (1 + 2ω)² = −3
(9|5)² = ⟨56,65,0⟩      but 9|5² = 9 + |25: bars bind like minus
```

**Dividing is turning back.** To divide by y, multiply by its mirror image ȳ; y·ȳ = N(y) is an ordinary number. So
`7 ÷ ⟨3,1,0⟩ = ⟨3,0,1⟩`, and `1 ÷ ⟨3,1,0⟩ = ⟨3/7, 0, 1/7⟩` is a fraction. Division with remainder always works
(`div_rem`).

**Facts.**
- It is a ring with unique factorisation, proved in Lean from our own division, and its fractions form a field.
  `[M1.*]`
- Six units: ±1, ±|1, ±|²1. Size is the norm N⟨a,b,c⟩ = a²+b²+c²−ab−bc−ca.
- **Three kinds of prime.** Primes p ≡ 2 (mod 3) stay prime. Primes p ≡ 1 (mod 3) split:
  `7 = ⟨3,1,0⟩·⟨3,0,1⟩`. And 3 is a unit times ⟨2,0,1⟩². `[M1.2]`
- **Euler.** |1 = e^{2πi/3}, and 1 + |1 + |²1 = 0 is "e^{iπ} + 1 = 0 in thirds". (The drawing puts green clockwise
  from red; the mirror image swaps |1 and |²1, so either orientation works.)

---

## 5. The seven wishes and the scoreboard

```
W1  Rays are closed       |2 + |3 = |5, and the same on every ray
W2  One answer            every number has one sign; a sum is one number, not a set
W3  Brackets don't matter (x+y)+z = x+(y+z)
W4  Three rays            every number is 0 or sits on one of three rays
W5  Signs are turns       the sign of a product depends only on the signs, and signs can be undone
W6  Opposites in pairs    every number cancels against one of the same size on another ray
W7  Distributive          x(y+z) = xy + xz

                       W1  W2  W3  W4  W5  W6  W7   gives up
the axial system (◎)           ✓   ✓   ✗   ✓   ✓   ✓²  ✓    brackets (opposites come in twos)
the Plane ℤ[ω]         ✓   ✓   ✓   ✗   ✓   ✗³  ✓    the tripod (numbers fill a plane)
hyperfield             ✗   ✗   ✓   ✓   ✓   ✗¹  ✓    single values; x ⊞ x ∋ 0
six rays               ✓   ✓   ✓   ✗   ✓   ✗⁴  ✓    three rays (it has six)
colours mod p          ✗   ✓   ✓   ✓   ✓   ✗   ✓    closed rays: 1 and −1 are both cubes
thread's sign table    .   .   .   ✓   ✗   .   .    a unit for ×  (no "1" exists)
Common Multiplication  .   .   .   ✓   ✗   .   ✗    associativity of ×

²  but TWO of them: +1 ◎ |1 = 0 and +1 ◎ −1 = 0       ³  colours cancel in threes: +1 + |1 + |²1 = 0
¹  every number is its own opposite                  ⁴  each ray has a separate opposite ray
```

**The ten field laws** (exhaustive check, `code/axioms_check.py`):
```
                        axial (◎)   integers ℤ[ω]   fractions ℚ(ω)
+ brackets              ✗          ✓               ✓
+ order, 0, opposites   ✓ (two)    ✓               ✓
× brackets, order, 1    ✓          ✓               ✓
× inverses              ✓          units only      ✓
distributive            ✓          ✓               ✓
score                   9/10       9/10            10/10 (a field)
```

**The axial system and the Plane, property by property** (the book's Table 5.1 and the site's `/arms` page come from the
same file, `data/scorecard.toml`):

<!-- gen:scorecard -->
<!-- generated from data/ by tools/gen.py; edit the data file -->
| property | the axial system | the Plane | Lean |
|---|---|---|---|
| numbers | 0, or a size on one of three rays | every point of the triangular grid |  |
| dimension | one (a ray and a size); two to draw | two | `line_add` |
| order of two numbers | does not matter; 0 changes nothing | the same | `oplus_comm`, `oplus_zero` |
| same ray | sizes add | sizes add | `oplus_same_arm` |
| two rays | behave exactly like the number line | — | `line_add` |
| different rays meet | tug of war: the bigger size wins by the difference, +5 ◎ \|7 = \|2 | nothing cancels: +5 + \|7 is a new point between the rays | `tug` |
| what cancels | two equal sizes on different rays: +1 ◎ \|1 = 0 | all three together: +1 + \|1 + \|²1 = 0 | `cancel`, `Plec.one_add_ω_add_ω_sq` |
| brackets | matter exactly when all three rays occur | never matter | `oplus_not_assoc`, `assoc_two_arms` |
| opposites | two for each number | exactly one | `two_inverses` |
| negation | choosable, but −(−x) ≠ x for every choice | −(−x) = x | `no_involutive_negation` |
| undoing a sum | always possible; one or two answers | exactly one answer | `solvable`, `at_most_two` |
| remembering | no rule recovers x from x ◎ y and y | subtraction does | `no_undo` |
| order | nothing respecting ◎ compares \|1 and −1 | no order either | `no_ordered_tug` |
| multiplying | sizes multiply, turns add | the same, extended to all points | `sign_table_forced` |
| dividing | one inverse for each nonzero number | needs fractions | `mul_inv_arms`, `inv_unique` |
| spreading | z(x ◎ y) = zx ◎ zy, both sides | z(x + y) = zx + zy | `mul_oplus`, `oplus_mul` |
| symmetries | the identity and mirror | the identity and mirror | `mirror_oplus`, `mirror_mul` |
| square roots | exactly one, always | two, or none in the grid | `sqrt_arms`, `sqrt_unique` |
| cube roots | three for +r, none off the + ray | three, a third of a turn apart | `cube_arms`, `cube_roots` |
| minus | none: −1 × −1 = \|1, and only +1 squares to +1 | the honest −1 is half a turn | `sq_eq_one_arms` |
| powers | no exponential turns ◎ into × | complex powers (book ch. 8) | `no_exponential` |
| primes | the ordinary primes, on any ray | 7 = (3+\|1)(3+\|²1) splits, 5 does not | `Plec.split`, `Plec.inert` |
| in algebra's words | ◎ is commutative but not associative, with 0 as identity; × makes the nonzero numbers a group | a ring: the Eisenstein integers ℤ[ω] |  |
<!-- /gen:scorecard -->

---

## 6. The theorems that settle most arguments

**T1 (No-go).** Suppose the nonzero numbers split into sign classes that are closed under addition (W1) and multiply
like turns (W5), in a system with the usual laws. Then the sign of the honest −1 is exactly a half turn, so the
rays come in opposite pairs and there is an even number of them. **Three signs are impossible**. *Proof:*
(−1)(−1) = 1, so the sign of −1 undoes itself. On a tripod only "no turn" does that, and then 1 + (−1) = 0 would
be positive. (`no_three_signs`, `card_even`.)
*So the axial system's − is not the honest minus*: it is two thirds of a turn, and the price is paid in ◎ instead.

**T2 (The sign table is forced).** If + means "times one" and every sign can be undone, the three signs form a
group of order 3, so they multiply like turns: | × | = −, − × − = |, | × − = + (`sign_table_forced`). A sign that
squares to itself must be + (`no_idempotent_sign`). Insisting on − × − = + makes | absorbing (`bar_absorbing`).
This explains Kali's search, which found three associative tables: one for each choice of which sign plays
"times one". (Table: Leppy, wilkal.)

**T3 (Which sign groups exist).** A group is the sign group of a division ring exactly when it has a central element
of order 2. The smallest field sign group with a third-of-a-turn sign is ℤ/6, which has six rays. ℝ and the surreals
allow only ±.

---

## 7. Other homes

**Hyperfields** (stay on the tripod; sums are sets). Bigger size wins (`+5 ⊞ |3 = {+5}`). Equal sizes on different
rays make the third ray (`+r ⊞ |r = {−r}`). Equal sizes on the same ray give `{0} ∪ {everything smaller}`. In every
hyperfield on three signs each number is its own opposite. The four-element sign hyperfields were classified by
**Baker & Jin (2021)**, and our search reproduces it `[H1–H3]`.

**Colours mod p.** Mod a prime p ≡ 1 (mod 3), "is it a cube?" colours every nonzero remainder with three signs
that multiply like turns: Gauss's cubic residue symbol. How the colours add is fixed by one Plane prime (a Jacobi
sum). From p = 19 on, Weil's bound makes every colour a possible sum. `[P1, P2]`

**Six rays** (an honest field). In ℝ((t)) take the sign of `a·tᵏ` to be a half turn if a < 0, plus k thirds of a
turn. `[G3]`

---

## 8. One equation, four answers

The thread's equation is **(4 − x) |5 = |6**.
```
reading                                          solution
Plane, honest minus                              x = 14/5: no Plane integer        [M1.1]
Plane, community − placed at |²                  x = ⟨4,0,5⟩ (two colours)
axial, −x = (−1) × x, then flat sum               x = −5 (unique)                  [M0.11]
hyperfield                                       x = −6                           [H5]
```
Each answer is correct for its own rules.

---

## 9. Comparing numbers

- **On the axes:** compare sizes (−2 is smaller than |5), or compare within one ray. No ordering that adding respects can
  compare |1 and −1 (`no_ordered_tug`).
- **In the Plane:** the score in a direction is your amount of that colour minus half of each other colour. The
  three scores add to 0. No order treats all three arms alike (`no_turn_invariant_order`). −1 = (|1)² + (|²1)² is
  a sum of squares, so no "positive" respects both + and × (`no_ring_order`). There is no positive half either
  (`no_positive_half`). What survives is size: every nonempty set has an element of least norm (`least_norm`).

---

## 10. Primes and the colour race

- **axial primes** are the ordinary primes, on any ray.
- **Plane primes:** sort them up to 10⁸ by their nearest arm. Red has 1,921,658, green 1,919,688, blue 1,919,688,
  and red leads at every checkpoint. The causes are the primes on the arms plus central zeros of Hecke L-functions
  at m ≡ 5, 9, 11 (mod 12) `[P5, P6]`. Whether red stays ahead forever depends on a pleccative Riemann hypothesis.

---

## 11. FAQ

**"Why isn't −1 × −1 = +1?"** Because − is two thirds of a turn, and two of those make four thirds, which is one
third. If you want (−1)² = +1, you need the honest minus, which is a half turn and lives in the Plane (T1).

**"Is the axial system's − the same as |²?"** No. It is *drawn* there (ι(−r) = |²r), but it cancels + under ◎, which |²
doesn't do in the Plane. |² is Plane notation only.

**"Is ◎ associative?"** With two rays, yes. With three, only when the middle term outweighs the other two
(about 1 time in 6). Use the flat sum `[x, y, z]` when order shouldn't matter.

**"What dimension are the axial system?"** One (§2). They need a sheet of paper to draw, but there's nothing between the
rays.

**"Isn't it just ℤ[ω]?"** The Plane is ℤ[ω]. The axial system are ℤ[ω] snapped to the tripod: snapping is not linear and
forgets information, so the axial system are a shadow of the Plane, not a copy (§3).

**"Which system is right?"** Neither is privileged. Use the axial system for what the drawing shows, and the Plane for
algebra and number theory. Say which one you're working in.

---

## 12. Proposing a new system: the template

```
NAME:
ELEMENTS:          (tripod only? plane? sets? more rays?)
ADDITION RULE:     (give +4 ◎ −5, +4 ◎ |5, and (+1 ◎ −1) ◎ |1 vs +1 ◎ (−1 ◎ |1))
MULTIPLICATION:    (sign table for + | −; what is (−1)²? is there an honest minus?)
SCORECARD:         W1 _  W2 _  W3 _  W4 _  W5 _  W6 _  W7 _   and the ten field laws: _/10
GIVES UP:          (one line)
THE TEST EQUATION: (4 − x)|5 = |6  →  x = ?
CHECKS:            does it contradict T1, T2 or T3? If it seems to, which hypothesis does it drop?
```
Or open a *Proposal* issue on GitHub, which asks the same questions.

**Sanity checks before posting:**
1. Is there an element 1 with 1·x = x for all x?
2. Is × associative? Test `(−1 × −1) × |1` against `−1 × (−1 × |1)`.
3. Is + associative? Test with all three rays, not just two.
4. Does `x(y + z) = xy + xz` hold for one mixed example?

---

## 13. Glossary: community ↔ book

<!-- gen:glossary -->
<!-- generated from data/ by tools/gen.py; edit the data file -->
| community term | book term |
|---|---|
| axial system, the tug of war, add360 | the axial system, ◎ |
| ray totals, `[x, y, z]`, "all at once" | flat sum (earlier: "fair total") |
| pleccative, \| | the third sign; a third of a turn |
| negative, − (the drawing's blue ray) | the axial system's −; placed at \|² in the Plane |
| colour vector, triples, ⟨a,b,c⟩ pulls | a recipe; the Plane number a + bω + cω² |
| "vector addition then project back" | snap |
| Ring Multiplication, Rotational multiplication, Triplication | turns; × on the axes |
| Common Multiplication | the unital non-associative table |
| "x = 5, 3" multivalued answers | hyperfields; anticombination's two answers |
| anticombination, ⊖ | b ⊖ a = {x : a ◎ x = b} (one or two answers) |
<!-- /gen:glossary -->

---

*Corrections and new systems are welcome: open an issue (Claim or Proposal) or a thread on the server. When a
claim gets checked, it earns a tag in `code/verify.py`.*
